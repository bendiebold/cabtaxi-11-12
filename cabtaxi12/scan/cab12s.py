"""cab12.py : Modal driver for the row scan of the Cabtaxi(12) search.

The table of rows is cut into jobs by plan12.py (plan12.bin: five 64-bit integers per job: Alo, Ahi, dlo, dhi, parts).
  job(i, -1)      a whole job: rs18 over the rectangle, records kept on the volume, one status file.
  job(i, p)       part p of a split row (parts > 1): rs18 with RS_PART=p/parts, records sorted, kept under parts/.
  merge(i)        a split row once all its parts are there: the parts merged, repeats removed, records and status as a whole job.
  scan(k)         totals of the status files of jobs k*1000 .. k*1000+999, and which are missing.
  setup()         builds the tools and the shared table of norms, checks every checksum.
Volume cab12 (version 2), mounted at /v.  Sources in /v/src, everything a run writes under /v/RUN:
  src/            rs18.c fp.c mkbitmap2.c rsort.c rmerge.c, the plan (PLAN), low.bin (table of norms, bits 0 .. 2^31 - 1)
  rec/KKK/        NNNNNN.bin (whole jobs), NNNNNN.FFF.bin (merged split rows)          24-byte pair records, sorted by (n, s1, s2), no repeats
  st/KKK/         NNNNNN.json                                                           one per finished job
  parts/NNNNNN/   pPPPP.bin, pPPPP.json                                                 parts of split rows
  fail/           notes of failed attempts
Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12s")
image = modal.Image.from_id("im-cmWEX9pRPUdR289PxZV6gt")
vol = modal.Volume.from_name("cab12")
V = "/v"
VOLS = {V: vol}
RUN = "s12"                          # folder of this run on the volume
PLAN = "plan12_v3.bin"                        # file name of the plan in /v/src
SRCDIR = V + "/src3"
RR = V + "/" + RUN

N12 = "1796086752557922708257372544"
K12 = 289433581691
DMAX12 = 1929578421
LOWBITS = 1 << 31
SHA = {
    "rs18.c": "1f45590859209611ff8d5c7ffdebaa362639040a2a1e58698fdd2637e1d4ff99",
    "fp.c": "85504bff072eb3a951733e2960cb832659882605fc0444611e56d46cfc33416f",
    "mkbitmap2.c": "e4cd1fff3fcd5104460858ec60d37c1935d46d4afcd07f359496c2aa855b8b6a",
    "rsort.c": "054549b6c3942e6ade1bd8ad6e7947f2623a331e8b5b959ff0e688306a621d85",
    "rmerge.c": "4018479523d33cc506d9a4c5aa3e54fae1e6aa7a3cf87b82b5bb9b94e90c645e",
    PLAN: "6bbfac2b4755fd5543c864f29e025ae4811ab076dfc41b12b4da41bef843857e",
    "low.bin": "f3b03d661f12b4284ce6894ecf82e14cfe0b8f867459903acf928d77ac1f2eeb",
}
FLAGS = {"rs18": ["-O3", "-march=native"], "fp": ["-O3"], "mkbitmap2": ["-O3"], "rsort": ["-O2"], "rmerge": ["-O2"]}
MERGE_PER_FILE = 1 << 28                 # records per file of a merged split row (6.4 GB)
COUNTERS_SAME = ("raw_pairs", "rows", "live_rows", "systems", "lattices_E", "lattices_C", "empty")     # equal in every part of a row
COUNTERS_ADD = ("points", "quadruples", "candidate_records", "noncanonical_skipped", "sum_pass", "screened_in", "emit_small", "emit_big",
                "prim_new", "prim_repeats", "prim_flushes", "cache_flushes")


def _sha(path):
    import hashlib
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 22)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def _tools(bindir):
    """Build the five programs from the sources on the volume, once per container; every source is checked first."""
    import os, subprocess
    os.makedirs(bindir, exist_ok=True)
    for name, flags in FLAGS.items():
        out = os.path.join(bindir, name)
        if os.path.exists(out):
            continue
        src = os.path.join(SRCDIR, name + ".c")
        if _sha(src) != SHA[name + ".c"]:
            raise RuntimeError("source %s.c has the wrong checksum" % name)
        r = subprocess.run(["gcc"] + flags + ["-o", out + ".tmp%d" % os.getpid(), src, "-lm"], capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError("compile of %s failed: %s" % (name, r.stderr[-400:]))
        os.replace(out + ".tmp%d" % os.getpid(), out)
    mark = os.path.join(bindir, "plan_ok")
    if not os.path.exists(mark):
        if _sha(os.path.join(SRCDIR, PLAN)) != SHA[PLAN]:
            raise RuntimeError("the plan has the wrong checksum")
        open(mark, "w").write("ok")


def _plan_row(i):
    import struct, os
    p = os.path.join(SRCDIR, PLAN)
    n = os.path.getsize(p) // 40
    if not (0 <= i < n):
        raise RuntimeError("no job %d in the plan" % i)
    with open(p, "rb") as f:
        f.seek(40 * i)
        return list(struct.unpack("<5q", f.read(40)))


def _njobs():
    import os
    return os.path.getsize(os.path.join(SRCDIR, PLAN)) // 40


def _paths(root, i, p):
    k = i // 1000
    if p < 0:
        return {"st": "%s/st/%03d/%06d.json" % (root, k, i), "rec": "%s/rec/%03d/%06d.bin" % (root, k, i)}
    return {"st": "%s/parts/%06d/p%04d.json" % (root, i, p), "rec": "%s/parts/%06d/p%04d.bin" % (root, i, p)}


def _write_json(path, obj):
    import json, os
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp%d" % os.getpid()
    with open(tmp, "w") as f:
        json.dump(obj, f)
    os.replace(tmp, path)


def _put(src, dst):
    """Copy a local file to the volume under a temporary name, then rename."""
    import os, shutil
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    tmp = dst + ".tmp%d" % os.getpid()
    shutil.copyfile(src, tmp)
    os.replace(tmp, dst)


def _cpu():
    try:
        for ln in open("/proc/cpuinfo"):
            if ln.startswith("model name"):
                return ln.split(":", 1)[1].strip()
    except Exception:
        pass
    return ""


def run_job(root, bindir, tmpdir, i, p, reload=None, commit=None):
    """One whole job (p = -1) or one part of a split row.  Returns [i, p, records] or [i, p, -1] when it was already done."""
    import subprocess, os, time
    _tools(bindir)
    Alo, Ahi, dlo, dhi, parts = _plan_row(i)
    if (parts > 1) != (p >= 0) or p >= parts:
        raise RuntimeError("job %d has %d parts; part %d asked" % (i, parts, p))
    path = _paths(root, i, p)
    if reload:
        try:
            reload()
        except Exception:
            pass
    if os.path.exists(path["st"]):
        return [i, p, -1]
    env = dict(os.environ, RS_STAT="1", RS_PMAXBITS="24")
    dm = min(K12 // Alo, DMAX12, dhi)                     # the largest d any row of the job can have
    top = Ahi + dm                                        # the largest number whose norm bit the job reads
    win = None
    t0 = time.time()
    if top < LOWBITS:
        bm = os.path.join(SRCDIR, "low.bin")
    else:
        lo = Alo & ~7
        win = os.path.join(tmpdir, "win_%d_%d.bin" % (i, p))
        r = subprocess.run([os.path.join(bindir, "mkbitmap2"), str(lo), str(top), win], capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError("mkbitmap2 rc %d: %s" % (r.returncode, r.stderr[-300:]))
        bm = win
        env["RS_BMOFF"] = str(lo)
    t_bm = time.time() - t0
    if p >= 0:
        env["RS_PART"] = "%d/%d" % (p, parts)
    out = os.path.join(tmpdir, "o_%d_%d.bin" % (i, p))
    r0 = os.times()
    t1 = time.time()
    pr = subprocess.run([os.path.join(bindir, "rs18"), "job", N12, out, str(K12), bm, str(Alo), str(Ahi), str(dlo), str(dhi), "22"],
                        capture_output=True, text=True, env=env)
    r1 = os.times()
    if pr.returncode:
        raise RuntimeError("rs18 rc %d: %s" % (pr.returncode, pr.stderr[-300:]))
    v = pr.stdout.strip().splitlines()[-1].split()
    c = dict(zip(v[0::2], v[1::2]))
    pruned = int(pr.stderr.split("pruned_lattices")[1].split()[0]) if "pruned_lattices" in pr.stderr else 0
    nrec = os.path.getsize(out) // 24
    res = {"i": i, "p": p, "job": [Alo, Ahi, dlo, dhi], "parts": parts, "counters": c, "pruned": pruned,
           "user_s": round(r1.children_user - r0.children_user, 2), "scan_wall_s": round(time.time() - t1, 2), "bitmap_s": round(t_bm, 2),
           "window": win is not None, "cpu": _cpu()}
    if nrec != int(c["unique_records"]):
        raise RuntimeError("record counts disagree: file %d, scanner %s" % (nrec, c["unique_records"]))
    # every kept file is sorted by (n, s1, s2) with repeats removed, so its fingerprint depends on the set of records only
    srt = out + ".sorted"
    q = subprocess.run([os.path.join(bindir, "rsort"), out, srt], capture_output=True, text=True)
    if q.returncode:
        raise RuntimeError("rsort rc %d: %s" % (q.returncode, q.stderr[-300:]))
    w = q.stdout.split()
    res["records_written"] = int(w[1])
    res["records"] = int(w[3])
    os.remove(out)
    if p < 0:
        q = subprocess.run([os.path.join(bindir, "fp"), srt], capture_output=True, text=True, check=True).stdout.split()
        res["fp"] = {"n": int(q[1]), "s1": int(q[3]), "s2": int(q[5]), "x": int(q[7])}
        if res["fp"]["n"] != res["records"]:
            raise RuntimeError("record counts disagree: sorted file %d, fp %d" % (res["records"], res["fp"]["n"]))
        res["files"] = 1 if res["records"] else 0
    if res["records"]:
        _put(srt, path["rec"])
    os.remove(srt)
    if win:
        os.remove(win)
    res["wall_s"] = round(time.time() - t0, 2)
    res["t_end"] = round(time.time(), 1)
    _write_json(path["st"], res)
    if commit:
        commit()
    return [i, p, res["records"]]


def run_merge(root, bindir, i, reload=None, commit=None):
    """A split row: merge its sorted parts, drop repeats, keep the records and write the row's status."""
    import subprocess, os, json, time, glob
    _tools(bindir)
    Alo, Ahi, dlo, dhi, parts = _plan_row(i)
    if parts < 2:
        raise RuntimeError("job %d is not a split row" % i)
    path = _paths(root, i, -1)
    if reload:
        try:
            reload()
        except Exception:
            pass
    if os.path.exists(path["st"]):
        return [i, -1]
    S = []
    for p in range(parts):
        sp = _paths(root, i, p)["st"]
        if not os.path.exists(sp):
            raise RuntimeError("part %d of job %d is not there yet" % (p, i))
        S.append(json.load(open(sp)))
    for k in COUNTERS_SAME:
        if len({s["counters"].get(k) for s in S}) != 1:
            raise RuntimeError("parts of job %d disagree on %s" % (i, k))
    files = [_paths(root, i, p)["rec"] for p in range(parts) if S[p]["records"]]
    t0 = time.time()
    k = i // 1000
    os.makedirs("%s/rec/%03d" % (root, k), exist_ok=True)
    tmp = "%s/rec/%03d/tmp%06d" % (root, k, i)
    for f in glob.glob(tmp + ".*.bin"):
        os.remove(f)
    fp = {"n": 0, "s1": 0, "s2": 0, "x": 0}
    nin = nf = 0
    if files:
        r0 = os.times()
        q = subprocess.run([os.path.join(bindir, "rmerge"), tmp, str(MERGE_PER_FILE)] + files, capture_output=True, text=True)
        r1 = os.times()
        if q.returncode:
            raise RuntimeError("rmerge rc %d: %s" % (q.returncode, q.stderr[-300:]))
        w = q.stdout.split()
        nin, nf = int(w[1]), int(w[5])
        fp = {"n": int(w[3]), "s1": int(w[7]), "s2": int(w[9]), "x": int(w[11])}
        merge_user = r1.children_user - r0.children_user
        for j in range(nf):
            os.replace("%s.%03d.bin" % (tmp, j), "%s/rec/%03d/%06d.%03d.bin" % (root, k, i, j))
    else:
        merge_user = 0.0
    if nin != sum(s["records"] for s in S):
        raise RuntimeError("merge of job %d read %d records, the parts hold %d" % (i, nin, sum(s["records"] for s in S)))
    c = {kk: S[0]["counters"].get(kk) for kk in COUNTERS_SAME}
    for kk in COUNTERS_ADD:
        c[kk] = str(sum(int(s["counters"].get(kk, 0)) for s in S))
    c["unique_records"] = str(fp["n"])
    res = {"i": i, "p": -1, "job": [Alo, Ahi, dlo, dhi], "parts": parts, "counters": c, "pruned": S[0]["pruned"], "fp": fp, "records": fp["n"], "files": nf,
           "part_records": nin, "user_s": round(sum(s["user_s"] for s in S), 2), "merge_user_s": round(merge_user, 2),
           "part_user_s_max": max(s["user_s"] for s in S), "wall_s": round(time.time() - t0, 2), "window": False, "cpu": _cpu(), "t_end": round(time.time(), 1)}
    _write_json(path["st"], res)
    if commit:
        commit()
    return [i, fp["n"]]


def run_scan(root, k):
    """Totals over the status files of jobs k*1000 .. k*1000+999."""
    import os, json
    n = _njobs()
    lo, hi = 1000 * k, min(n, 1000 * k + 1000)
    M = (1 << 64) - 1
    out = {"k": k, "jobs": max(0, hi - lo), "done": 0, "records": 0, "user_s": 0.0, "raw_pairs": 0, "points": 0, "live_rows": 0,
           "fp": {"n": 0, "s1": 0, "s2": 0, "x": 0}, "missing": [], "bad": 0, "max_user_s": 0.0, "t_last": 0.0}
    for i in range(lo, hi):
        st = _paths(root, i, -1)["st"]
        if not os.path.exists(st):
            if len(out["missing"]) < 1000:
                out["missing"].append(i)
            continue
        try:
            r = json.load(open(st))
            if r["i"] != i or r["job"] != _plan_row(i)[:4]:
                out["bad"] += 1
                continue
            f = r["fp"]
            out["done"] += 1
            out["records"] += r["records"]
            out["user_s"] += r["user_s"] + r.get("merge_user_s", 0.0)
            out["max_user_s"] = max(out["max_user_s"], r.get("part_user_s_max", r["user_s"]))
            out["raw_pairs"] += int(r["counters"]["raw_pairs"])
            out["points"] += int(r["counters"]["points"])
            out["live_rows"] += int(r["counters"]["live_rows"])
            out["fp"]["n"] += f["n"]
            out["fp"]["s1"] = (out["fp"]["s1"] + f["s1"]) & M
            out["fp"]["s2"] = (out["fp"]["s2"] + f["s2"]) & M
            out["fp"]["x"] ^= f["x"]
            out["t_last"] = max(out["t_last"], r.get("t_end", 0.0))
        except Exception:
            out["bad"] += 1
    out["user_s"] = round(out["user_s"], 1)
    return out


def _fail_note(root, i, p, err, commit=None):
    import time, os
    try:
        _write_json("%s/fail/%06d_%d_%d.json" % (root, i, p, int(time.time())), {"i": i, "p": p, "error": str(err)[-600:], "t": time.time()})
        if commit:
            commit()
    except Exception:
        pass


def _job(spec):
    i, p = int(spec[0]), int(spec[1])
    try:
        return run_job(RR, "/tmp/bin", "/tmp", i, p, reload=vol.reload, commit=vol.commit)
    except Exception as e:
        _fail_note(RR, i, p, e, commit=vol.commit)
        raise


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=1024, timeout=43200, retries=2, max_containers=3000, scaledown_window=10, restrict_modal_access=True)
def job(spec):
    """spec = [job index, part]; part = -1 for a whole job."""
    return _job(spec)


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=4096, timeout=86400, retries=1, max_containers=50, scaledown_window=10, nonpreemptible=True, restrict_modal_access=True)
def job_np(spec):
    """The same on a container that is not preempted, for a job that keeps being restarted."""
    return _job(spec)


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=86400, retries=1, max_containers=100, scaledown_window=10, nonpreemptible=True, restrict_modal_access=True)
def merge(i):
    i = int(i)
    try:
        return run_merge(RR, "/tmp/bin", i, reload=vol.reload, commit=vol.commit)
    except Exception as e:
        _fail_note(RR, i, -2, e, commit=vol.commit)
        raise


LEDGER_COLS = ("idx", "Alo", "Ahi", "Dlo", "Dhi", "parts", "raw_pairs", "rows", "live_rows", "systems", "lattices_E", "lattices_C", "empty", "pruned",
               "points", "quadruples", "records", "files", "fp_n", "fp_s1", "fp_s2", "fp_x", "user_s", "t_end")


def run_ledger(root, k):
    """One line per finished job of jobs k*1000 .. k*1000+999, as text."""
    import os, json
    n = _njobs()
    lines = []
    for i in range(1000 * k, min(n, 1000 * k + 1000)):
        st = _paths(root, i, -1)["st"]
        if not os.path.exists(st):
            continue
        r = json.load(open(st))
        c = r["counters"]
        f = r["fp"]
        v = [i] + r["job"] + [r["parts"]] + [c[x] for x in ("raw_pairs", "rows", "live_rows", "systems", "lattices_E", "lattices_C", "empty")] + [r["pruned"], c["points"], c["quadruples"],
             r["records"], r["files"], f["n"], f["s1"], f["s2"], f["x"], r["user_s"] + r.get("merge_user_s", 0.0), r.get("t_end", 0)]
        lines.append(",".join(str(x) for x in v))
    return lines


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=3600, max_containers=100, scaledown_window=10, restrict_modal_access=True)
def scan(k):
    """Totals of one thousand jobs; also kept on the volume (sum/scan/KKK.json) with the ledger lines (sum/ledger/KKK.csv)."""
    import os
    try:
        vol.reload()
    except Exception:
        pass
    k = int(k)
    out = run_scan(RR, k)
    _write_json("%s/sum/scan/%03d.json" % (RR, k), out)
    os.makedirs(RR + "/sum/ledger", exist_ok=True)
    with open("%s/sum/ledger/%03d.csv.tmp" % (RR, k), "w") as f:
        f.write("\n".join(run_ledger(RR, k)) + "\n")
    os.replace("%s/sum/ledger/%03d.csv.tmp" % (RR, k), "%s/sum/ledger/%03d.csv" % (RR, k))
    vol.commit()
    return {"k": k, "done": out["done"], "jobs": out["jobs"], "records": out["records"], "bad": out["bad"]}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=3600, restrict_modal_access=True)
def combine():
    """Add up the scan files into sum/total.json."""
    import os, json, time
    try:
        vol.reload()
    except Exception:
        pass
    n = _njobs()
    M = (1 << 64) - 1
    tot = {"jobs": n, "done": 0, "records": 0, "user_s": 0.0, "raw_pairs": 0, "points": 0, "live_rows": 0, "bad": 0, "fp": {"n": 0, "s1": 0, "s2": 0, "x": 0},
           "max_user_s": 0.0, "t_last": 0.0, "scans": 0, "missing_first": []}
    for k in range((n + 999) // 1000):
        p = "%s/sum/scan/%03d.json" % (RR, k)
        if not os.path.exists(p):
            continue
        r = json.load(open(p))
        tot["scans"] += 1
        for x in ("done", "records", "raw_pairs", "points", "live_rows", "bad"):
            tot[x] += r[x]
        tot["user_s"] += r["user_s"]
        tot["max_user_s"] = max(tot["max_user_s"], r["max_user_s"])
        tot["t_last"] = max(tot["t_last"], r["t_last"])
        f = r["fp"]
        tot["fp"]["n"] += f["n"]
        tot["fp"]["s1"] = (tot["fp"]["s1"] + f["s1"]) & M
        tot["fp"]["s2"] = (tot["fp"]["s2"] + f["s2"]) & M
        tot["fp"]["x"] ^= f["x"]
        if len(tot["missing_first"]) < 200:
            tot["missing_first"] += r["missing"][:200 - len(tot["missing_first"])]
    tot["user_hours"] = round(tot["user_s"] / 3600, 1)
    tot["time"] = time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())
    tot["run"] = RUN
    tot["plan"] = PLAN
    _write_json(RR + "/sum/total.json", tot)
    vol.commit()
    return {x: tot[x] for x in ("jobs", "done", "records", "raw_pairs", "user_hours", "bad", "scans", "time")}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=3600, restrict_modal_access=True)
def parts_done(i):
    """Which parts of a split row are there."""
    import os
    try:
        vol.reload()
    except Exception:
        pass
    i = int(i)
    parts = _plan_row(i)[4]
    have = [p for p in range(parts) if os.path.exists(_paths(RR, i, p)["st"])]
    return {"i": i, "parts": parts, "done": len(have), "missing": [p for p in range(parts) if p not in set(have)][:50],
            "merged": os.path.exists(_paths(RR, i, -1)["st"])}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=3600, restrict_modal_access=True)
def peek(specs):
    """Short status of a list of [job, part] (part = -1: the job itself): None where there is none yet."""
    import os, json
    try:
        vol.reload()
    except Exception:
        pass
    out = []
    for i, p in specs:
        st = _paths(RR, int(i), int(p))["st"]
        if not os.path.exists(st):
            out.append(None)
            continue
        r = json.load(open(st))
        c = r["counters"]
        out.append([r["i"], r["p"], r["user_s"], r["records"], int(c["points"]), r["wall_s"], r.get("bitmap_s"), r.get("window"), r.get("records_written", r.get("part_records")),
                    int(c["live_rows"]), int(c["lattices_E"]) + int(c["lattices_C"]), r.get("merge_user_s"), int(c.get("prim_flushes", 0)), r.get("fp", {}).get("s1")])
    fails = sorted(os.listdir(RR + "/fail"))[-20:] if os.path.isdir(RR + "/fail") else []
    return {"st": out, "fails": fails}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=3600, restrict_modal_access=True)
def progress():
    """How many status files there are (whole jobs and merged rows), how many parts, how many failure notes.  No file is opened."""
    import os, time
    try:
        vol.reload()
    except Exception:
        pass
    n = _njobs()
    done = 0
    nd = 0
    for k in range((n + 999) // 1000):
        d = "%s/st/%03d" % (RR, k)
        if os.path.isdir(d):
            c = sum(1 for f in os.listdir(d) if f.endswith(".json"))
            done += c
            nd += 1
    parts = rows = 0
    pd = RR + "/parts"
    if os.path.isdir(pd):
        for d in os.listdir(pd):
            rows += 1
            parts += sum(1 for f in os.listdir(os.path.join(pd, d)) if f.endswith(".json"))
    fails = sorted(os.listdir(RR + "/fail")) if os.path.isdir(RR + "/fail") else []
    return {"run": RUN, "jobs": n, "done": done, "dirs": nd, "split_rows_started": rows, "parts_done": parts, "fail_notes": len(fails), "last_fails": fails[-5:],
            "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())}


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def setup():
    """Build the tools, make the shared table of norms if it is not there, check every checksum."""
    import os, subprocess
    try:
        vol.reload()
    except Exception:
        pass
    _tools("/tmp/bin")
    low = SRCDIR + "/low.bin"
    made = False
    if not os.path.exists(low):
        r = subprocess.run(["/tmp/bin/mkbitmap2", "0", str(LOWBITS - 1), "/tmp/low.bin"], capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError("mkbitmap2 failed: %s" % r.stderr[-300:])
        _put("/tmp/low.bin", low)
        made = True
        vol.commit()
    ok = _sha(low) == SHA["low.bin"]
    gcc = subprocess.run(["gcc", "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    return {"low_made": made, "low_ok": ok, "low_bytes": os.path.getsize(low), "jobs": _njobs(), "run": RUN, "plan": PLAN, "gcc": gcc, "cpu": _cpu()}
