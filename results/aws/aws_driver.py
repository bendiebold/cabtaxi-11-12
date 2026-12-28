#!/usr/bin/env python3
"""aws_driver.py : rerun the whole Cabtaxi(11) row scan with rs14 and fingerprint every record.

  python3 aws_driver.py plan                    write ~/cab/jobs.json: own partition of all rows A*d <= K, d <= Dmax
  python3 aws_driver.py test                    rerun Modal chunks 2000, 9000, 12000 and compare fingerprints
  python3 aws_driver.py run HALF NHALF WORKERS  run jobs i with i % NHALF == HALF; resumable (results_HALF_of_NHALF.jsonl)
  python3 aws_driver.py total [files...]        add up results and compare with the Modal run

Each pair of ways is written once, from its own smallest row, so the record set (and its order-free fingerprint,
raw_pairs and record count) does not depend on how the rows are split into jobs. Two servers: run half 0 on one and
half 1 on the other (same jobs.json, checked by its sha256), then `total` over both result files.
"""
import os, sys, json, math, subprocess, time, hashlib
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor, as_completed

N = "261858398098545372249216"
K = 6162136409
DMAX = 101556759
RAW_TOTAL = 117111997439
MODAL = {"records": 28908865599, "s1": 17970892862347484816, "s2": 5387199463838281392, "x": 12803991171877715900}
HOME = os.path.expanduser("~/cab")
BIN, FP, BM = HOME + "/src/rs14", HOME + "/src/fp", HOME + "/norms.bin"
TARGET = 150.0                      # rough seconds per job, only for balance
M64 = (1 << 64) - 1
A1 = 2_000_000                      # per-A planning up to here, blocks of equal K//A above


def cost(A, d1, d2):
    if d2 < d1:
        return 0.0
    return 7e-5 * (d2 - d1 + 1) + (2e4 / A) * math.log((d2 + 0.5) / (d1 - 0.5))


def raw_rows(a1, a2, d1, d2):
    t, A = 0, a1
    while A <= a2:
        q = K // A
        A3 = min(a2, K // q)
        t += (A3 - A + 1) * max(0, min(q, DMAX, d2) - d1 + 1)
        A = A3 + 1
    return t


def plan():
    jobs = []
    gs, gc = None, 0.0
    def close(upto):
        nonlocal gs, gc
        if gs is not None:
            jobs.append([gs, upto, 1, DMAX, gc]); gs, gc = None, 0.0
    for A in range(1, A1 + 1):
        dmax = min(K // A, DMAX)
        c = cost(A, 1, dmax)
        if c > TARGET:
            close(A - 1)
            d = 1
            while d <= dmax:                       # grow by doubling, then bisect down to the target
                hi, step = d, 1
                while hi < dmax and cost(A, d, min(dmax, hi + step)) <= TARGET:
                    hi = min(dmax, hi + step); step *= 2
                while step > 1:
                    step //= 2
                    if hi + step <= dmax and cost(A, d, hi + step) <= TARGET:
                        hi += step
                jobs.append([A, A, d, hi, cost(A, d, hi)]); d = hi + 1
        else:
            if gs is None:
                gs = A
            gc += c
            if gc >= TARGET:
                close(A)
    A = A1 + 1
    while A <= K:
        q = K // A
        A3 = K // q
        rows = min(q, DMAX)
        per = cost(A, 1, rows)
        n = A3 - A + 1
        while n > 0:
            if gs is None:
                gs = A
            take = max(1, min(n, int((TARGET - gc) / per) + 1))
            gc += take * per; A += take; n -= take
            if gc >= TARGET:
                close(A - 1)
        A = A3 + 1
    close(K)
    jobs.sort(key=lambda j: -j[4])
    out = {"N": N, "K": K, "Dmax": DMAX, "jobs": [j[:4] for j in jobs], "est": [round(j[4], 1) for j in jobs]}
    s = json.dumps(out, separators=(",", ":"))
    open(HOME + "/jobs.json", "w").write(s)
    tot = sum(raw_rows(*j) for j in out["jobs"])
    # exact coverage: jobs must not overlap; check by sorting (A ranges, then d ranges inside single-A jobs)
    seg = sorted(out["jobs"])
    ok = True
    for a, b in zip(seg, seg[1:]):
        if a[0] == a[1] == b[0] == b[1]:
            ok &= (b[2] == a[3] + 1)
        else:
            ok &= (b[0] == a[1] + 1) and (a[0] != a[1] or a[3] >= min(K // a[0], DMAX)) and (b[2] == 1)
    print("jobs", len(out["jobs"]), "est core-hours", round(sum(out["est"]) / 3600, 1), "raw rows", tot,
          "equal" if tot == RAW_TOTAL else "DIFFER", "contiguous", ok, "first", seg[0][:3], "last", seg[-1],
          "sha256", hashlib.sha256(s.encode()).hexdigest(), flush=True)


def fingerprint(path):
    r = subprocess.run([FP, path], capture_output=True, text=True, check=True).stdout.split()
    return {"records": int(r[1]), "s1": int(r[3]), "s2": int(r[5]), "x": int(r[7])}


def dedupe(path):
    import numpy as np
    a = np.fromfile(path, dtype=np.dtype([("lo", "<u8"), ("hi", "<u8"), ("s", "<u8")]))
    a.sort(order=["hi", "lo", "s"])
    keep = np.ones(len(a), bool)
    if len(a) > 1:
        keep[1:] = (a["lo"][1:] != a["lo"][:-1]) | (a["hi"][1:] != a["hi"][:-1]) | (a["s"][1:] != a["s"][:-1])
    u = a[keep]
    u.tofile(path)
    return len(a) - len(u)


def one(i, job, tmp):
    out = "%s/j_%06d.bin" % (tmp, i)
    t0 = time.time()
    p = subprocess.run([BIN, "job", N, out, str(K), BM] + [str(v) for v in job] + ["22"], capture_output=True, text=True)
    wall = time.time() - t0
    if p.returncode != 0:
        try: os.remove(out)
        except OSError: pass
        return {"i": i, "job": job, "rc": p.returncode, "err": p.stderr[-300:]}
    v = p.stdout.split()
    c = {v[k]: v[k + 1] for k in range(0, len(v) - 1, 2)}
    f_raw = fingerprint(out)
    removed, f = 0, f_raw
    if int(c["cache_flushes"]) > 0:
        removed = dedupe(out)
        f = fingerprint(out) if removed else f_raw
    os.remove(out)
    return {"i": i, "job": job, "rc": 0, "wall": round(wall, 1), "raw_pairs": int(c["raw_pairs"]),
            "unique": int(c["unique_records"]), "flushes": int(c["cache_flushes"]), "removed": removed,
            "fp_raw": f_raw, "fp": f, "host": os.uname().nodename, "t": round(time.time(), 1)}


def run(half, nhalf, workers, idx=None):
    P = json.load(open(HOME + "/jobs.json"))
    tmp = HOME + "/tmp"; os.makedirs(tmp, exist_ok=True)
    res = HOME + "/results_%d_of_%d.jsonl" % (half, nhalf)
    done = set()
    if os.path.exists(res):
        for ln in open(res):
            try:
                r = json.loads(ln)
                if r.get("rc") == 0: done.add(r["i"])
            except Exception:
                pass
    todo = [i for i in range(len(P["jobs"])) if i % nhalf == half and i not in done]
    print(time.strftime("%H:%M:%S"), "todo", len(todo), "done", len(done), "workers", workers, flush=True)
    t0 = time.time()
    with open(res, "a") as fo, ProcessPoolExecutor(workers) as ex:
        futs = [ex.submit(one, i, P["jobs"][i], tmp) for i in todo]
        for k, fu in enumerate(as_completed(futs)):
            r = fu.result()
            fo.write(json.dumps(r) + "\n"); fo.flush()
            if r.get("rc") != 0:
                print("FAILED", json.dumps(r), flush=True)
            if k % 1000 == 0:
                print(time.strftime("%H:%M:%S"), k + 1, "of", len(todo), "elapsed_h", round((time.time() - t0) / 3600, 2), flush=True)
    print(time.strftime("%H:%M:%S"), "finished", flush=True)


def test():
    cases = {2000: ([171, 171, 100, 177], {"records": 5852946, "s1": 4655284597908923334, "s2": 2274801347610985631, "x": 16229168646964130594}),
             9000: ([1233008, 1233760, 1, DMAX], {"records": 926, "s1": 8589718534847677024, "s2": 1412714372560854772, "x": 14910309571420662476}),
             12000: ([7705495, 7710206, 1, DMAX], {"records": 1, "s1": 3141352487943218592, "s2": 10276904763888015378, "x": 3141352487943218592})}
    tmp = HOME + "/tmp"; os.makedirs(tmp, exist_ok=True)
    with ThreadPoolExecutor(3) as ex:
        futs = {ex.submit(one, 900000 + k, job, tmp): (k, m) for k, (job, m) in cases.items()}
        for fu in as_completed(futs):
            k, m = futs[fu]; r = fu.result()
            print(k, "wall", r.get("wall"), "flushes", r.get("flushes"), "removed", r.get("removed"),
                  "raw==modal", r.get("fp_raw") == m, "dedup==modal", r.get("fp") == m, r.get("fp_raw"), flush=True)


def total(files):
    seen, fail = {}, 0
    for fn in files:
        for ln in open(fn):
            r = json.loads(ln)
            if r.get("rc") != 0: fail += 1; continue
            seen[r["i"]] = r
    P = json.load(open(HOME + "/jobs.json"))
    out = {"jobs": len(P["jobs"]), "closed": len(seen), "failed_lines": fail, "raw_total": RAW_TOTAL, "modal": MODAL}
    for key in ("fp_raw", "fp"):
        n = s1 = s2 = x = 0
        for r in seen.values():
            f = r[key]; n += f["records"]; s1 = (s1 + f["s1"]) & M64; s2 = (s2 + f["s2"]) & M64; x ^= f["x"]
        out[key] = {"records": n, "s1": s1, "s2": s2, "x": x, "equal": {"records": n, "s1": s1, "s2": s2, "x": x} == MODAL}
    out["raw_pairs"] = sum(r["raw_pairs"] for r in seen.values())
    out["removed"] = sum(r["removed"] for r in seen.values())
    out["core_hours"] = round(sum(r["wall"] for r in seen.values()) / 3600, 1)
    out["complete"] = len(seen) == len(P["jobs"]) and out["raw_pairs"] == RAW_TOTAL
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "plan": plan()
    elif cmd == "test": test()
    elif cmd == "run": run(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif cmd == "total": total(sys.argv[2:] or [HOME + "/results_0_of_1.jsonl"])
