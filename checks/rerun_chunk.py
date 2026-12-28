#!/usr/bin/env python3
"""Rerun chunks of the Cabtaxi(11) search on any Linux machine and compare with the ledger.

usage:  python3 checks/rerun_chunk.py IDX [IDX ...]          (run from the root of the package)
        python3 checks/rerun_chunk.py --quick                 (three chunks that take seconds)
        python3 checks/rerun_chunk.py --rs17 --quick          (the same with the changed program rerun/rs17.c)

For each chunk the script runs the same command the search ran,
    rs14 job N out.bin K norms.bin Alo Ahi Dlo Dhi 22
and compares the number of records, the fingerprint and the SHA-256 of the output file with the line of
results/m11/chunks_m11.csv for that chunk.  The output of a chunk is a list of 24-byte records (n low 64 bits,
n high 64 bits, s1, s2: two ways of n with sums s1 > s2) in the order the program finds them.  The fingerprint
does not depend on that order, so it is the test that counts.  In every rerun so far the files were also the
same byte for byte, and the script says which of the two it saw.  With --rs17 the chunk is run by rerun/rs17.c,
which builds its lattices another way: the records must be the same, their order in the file need not be.

Needs: gcc, about 1 GB of disk for the table of norms (built once, a few minutes on one core), Python 3.
Work files go to ./work_rerun.
"""
import csv
import hashlib
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "search")
RUN = os.path.join(SRC, "m11")
LEDGER = os.path.join(ROOT, "results", "m11", "chunks_m11.csv")
WORK = os.path.join(os.getcwd(), "work_rerun")
SRC_SHA = {
    "rs14.c": "b0866a4b8b05f573b5370a57747f42a67e2f59196e36d187c90fda359c95fc0a",
    "mkbitmap.c": "53b02b64eb5506a2a5800dc163557c4f08f3b0206749edf2633a1a2862bb630d",
    "fp.c": "85504bff072eb3a951733e2960cb832659882605fc0444611e56d46cfc33416f",
    "rs17.c": "4b9732560e7ad403120a62be41f9d82093ba63e88645eff206fa42db5a8c79eb",
}
QUICK = [4531, 531, 941]


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 22)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def tool(name):
    out = os.path.join(WORK, name)
    if not os.path.exists(out):
        s = os.path.join(ROOT, "rerun", "rs17.c") if name == "rs17" else os.path.join(SRC, name + ".c")
        if sha(s) != SRC_SHA[name + ".c"]:
            sys.exit("source %s.c does not match its published checksum" % name)
        flags = ["-O3", "-march=native"] if name in ("rs14", "rs17") else ["-O3"]
        subprocess.run(["gcc"] + flags + ["-o", out, s, "-lm"], check=True)
    return out


def main():
    args = sys.argv[1:]
    prog = "rs17" if "--rs17" in args else "rs14"
    args = [a for a in args if a != "--rs17"]
    if not args:
        sys.exit(__doc__)
    idxs = QUICK if args == ["--quick"] else [int(a) for a in args]
    os.makedirs(WORK, exist_ok=True)
    cfg = json.load(open(os.path.join(RUN, "config.json")))
    if sha(os.path.join(RUN, "plan.json")) != open(os.path.join(RUN, "plan.sha256")).read().strip():
        sys.exit("plan.json does not match plan.sha256")
    jobs = json.load(open(os.path.join(RUN, "plan.json")))["jobs"]
    ledger = {int(r["idx"]): r for r in csv.DictReader(open(LEDGER))}
    rs14, mkb, fp = tool(prog), tool("mkbitmap"), tool("fp")
    print("search program: %s.c" % prog)
    bm = os.path.join(WORK, "norms.bin")
    if not os.path.exists(bm):
        bmax = int(cfg["K"]) + int(cfg["Dmax"]) + 16
        print("building the table of norms up to %d (once) ..." % bmax, flush=True)
        t0 = time.time()
        subprocess.run([mkb, str(bmax), bm + ".tmp"], check=True)
        os.replace(bm + ".tmp", bm)
        print("  done in %.0f s" % (time.time() - t0), flush=True)
    if sha(bm) != cfg["bitmap_sha256"]:
        sys.exit("the table of norms does not match the checksum in config.json")
    print("table of norms: checksum matches config.json")
    bad = 0
    for i in idxs:
        job = jobs[i]
        row = ledger[i]
        assert [int(row[k]) for k in ("Alo", "Ahi", "Dlo", "Dhi")] == list(job)
        out = os.path.join(WORK, "c_%06d.bin" % i)
        t0 = time.time()
        p = subprocess.run([rs14, "job", cfg["N"], out, str(cfg["K"]), bm] + [str(v) for v in job] + ["22"],
                           capture_output=True, text=True)
        if p.returncode != 0:
            sys.exit("scanner failed on chunk %d: %s" % (i, p.stderr[-300:]))
        secs = time.time() - t0
        nrec = os.path.getsize(out) // 24
        digest = sha(out)
        v = subprocess.run([fp, out], capture_output=True, text=True, check=True).stdout.split()
        got = (nrec, digest, int(v[1]), int(v[3]), int(v[5]), int(v[7]))
        want = (int(row["unique_records"]), row["sha256"], int(row["fp_n"]), int(row["fp_s1"]), int(row["fp_s2"]),
                int(row["fp_x"]))
        same_records = (got[0],) + got[2:] == (want[0],) + want[2:]      # count and order-free fingerprint
        same_bytes = got[1] == want[1]
        ok = same_records
        bad += not ok
        verdict = ("IDENTICAL file" if same_bytes else "SAME RECORDS in another order") if ok else "DIFFERENT"
        print("chunk %5d  rows A %s..%s, d %s..%s  records %d  %.1f s  %s" %
              (i, job[0], job[1], job[2], job[3], nrec, secs, verdict))
        if not ok:
            print("   got ", got)
            print("   want", want)
        os.remove(out)
    print("result: %d of %d chunks match the ledger" % (len(idxs) - bad, len(idxs)))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
