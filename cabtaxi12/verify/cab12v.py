"""cab12v.py : checks of what the Cabtaxi(12) run stored on volume cab12 (app cab12v).

Why: a file on the volume can be visible before its data is saved (a status file was found filled with zero bytes after its
container was stopped).  So nothing is taken as done because a file exists.  Every stored file is checked against numbers
taken before it was stored, or computed a second time.

  check_part([i, p])   part p of split row i computed again; the record stream is fingerprinted through a pipe and nothing is kept.
                       Its counters must equal the stored status of the part.  (p = -1: a whole job; its fingerprint must equal the status.)
  check_row(i)         a merged split row: every stored part is read once (strictly increasing, no zero record, count as its status) and
                       merged again without writing; the merged count and fingerprint must equal the row's status; the stored merged
                       files must have that fingerprint and size.  Keeps the fingerprint of each stored part.
  audit(k)             whole jobs k*1000 .. k*1000+999: status parses and names the job of the plan; the record file has the size and
                       the fingerprint of the status.
  verdict()            adds everything up: for every part, recomputed fingerprint = fingerprint of the stored part.
Results are small files under /v/s12/chk/.  Nothing of the run itself is changed.
Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12v")
image = modal.Image.from_id("im-cmWEX9pRPUdR289PxZV6gt")
vol = modal.Volume.from_name("cab12")
V = "/v"
VOLS = {V: vol}
RUN = "s12"
PLAN = "plan12_v3.bin"
SRCDIR = V + "/src3"
TOOLDIR = V + "/tools"
RR = V + "/" + RUN
CHK = RR + "/chk"

N12 = "1796086752557922708257372544"
K12 = 289433581691
DMAX12 = 1929578421
LOWBITS = 1 << 31
SHA = {
    "rs18.c": "1f45590859209611ff8d5c7ffdebaa362639040a2a1e58698fdd2637e1d4ff99",
    "fp.c": "85504bff072eb3a951733e2960cb832659882605fc0444611e56d46cfc33416f",
    "mkbitmap2.c": "e4cd1fff3fcd5104460858ec60d37c1935d46d4afcd07f359496c2aa855b8b6a",
    "fpipe.c": "09db55c1d73facb97b0e26410575461d5d2a5fc0b8a83056a917511c381eb111",
    "rmergev.c": "5ba43ff1240c6fdbb8f092f78bf0533b8329c1bdda66c1fb0e16e66c57580fd6",
    PLAN: "6bbfac2b4755fd5543c864f29e025ae4811ab076dfc41b12b4da41bef843857e",
}
WHERE = {"rs18.c": SRCDIR, "fp.c": SRCDIR, "mkbitmap2.c": SRCDIR, "fpipe.c": TOOLDIR, "rmergev.c": TOOLDIR}
FLAGS = {"rs18": ["-O3", "-march=native"], "fp": ["-O3"], "mkbitmap2": ["-O3"], "fpipe": ["-O3"], "rmergev": ["-O2"]}
KEEP = ("rows", "live_rows", "systems", "lattices_E", "lattices_C", "empty", "points", "quadruples", "candidate_records", "unique_records",
        "screened_in", "emit_small", "emit_big", "cache_flushes", "noncanonical_skipped", "raw_pairs", "prim_new", "prim_repeats", "prim_flushes", "sum_pass")
M64 = (1 << 64) - 1
BIN = "/tmp/vbin"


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


def _tools():
    import os, subprocess
    os.makedirs(BIN, exist_ok=True)
    for name, flags in FLAGS.items():
        out = os.path.join(BIN, name)
        if os.path.exists(out):
            continue
        src = os.path.join(WHERE[name + ".c"], name + ".c")
        if _sha(src) != SHA[name + ".c"]:
            raise RuntimeError("source %s.c has the wrong checksum" % name)
        r = subprocess.run(["gcc"] + flags + ["-o", out + ".tmp%d" % os.getpid(), src, "-lm"], capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError("compile of %s failed: %s" % (name, r.stderr[-400:]))
        os.replace(out + ".tmp%d" % os.getpid(), out)
    mark = os.path.join(BIN, "plan_ok")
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


def _plan():
    import struct, os
    b = open(os.path.join(SRCDIR, PLAN), "rb").read()
    return [struct.unpack_from("<5q", b, 40 * i) for i in range(len(b) // 40)]


def _paths(i, p):
    k = i // 1000
    if p < 0:
        return {"st": "%s/st/%03d/%06d.json" % (RR, k, i), "rec": "%s/rec/%03d/%06d.bin" % (RR, k, i)}
    return {"st": "%s/parts/%06d/p%04d.json" % (RR, i, p), "rec": "%s/parts/%06d/p%04d.bin" % (RR, i, p)}


def _load(path):
    """The JSON in a file, or None when there is no file or it does not parse (a file can be visible before its data)."""
    import json
    try:
        with open(path, "rb") as f:
            return json.loads(f.read())
    except Exception:
        return None


def _save(path, obj):
    """Write a small file so that it is never visible without its data: data to disk first, then the name."""
    import json, os, uuid
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = "%s.tmp%s" % (path, uuid.uuid4().hex[:10])
    with open(tmp, "w") as f:
        json.dump(obj, f)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def _cpu():
    try:
        for ln in open("/proc/cpuinfo"):
            if ln.startswith("model name"):
                return ln.split(":", 1)[1].strip()
    except Exception:
        pass
    return ""


def _reload():
    try:
        vol.reload()
    except Exception:
        pass


def _recompute(i, p):
    """Run rs18 as the driver does for job i (part p, or -1) and fingerprint its record stream.  Nothing is written to disk."""
    import subprocess, os, time
    Alo, Ahi, dlo, dhi, parts = _plan_row(i)
    if (parts > 1) != (p >= 0) or p >= parts:
        raise RuntimeError("job %d has %d parts; part %d asked" % (i, parts, p))
    env = dict(os.environ, RS_STAT="1", RS_PMAXBITS="24")
    dm = min(K12 // Alo, DMAX12, dhi)
    top = Ahi + dm
    win = None
    if top < LOWBITS:
        bm = os.path.join(SRCDIR, "low.bin")
    else:
        lo = Alo & ~7
        win = "/tmp/vwin_%d_%d.bin" % (i, p)
        r = subprocess.run([os.path.join(BIN, "mkbitmap2"), str(lo), str(top), win], capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError("mkbitmap2 rc %d: %s" % (r.returncode, r.stderr[-300:]))
        bm = win
        env["RS_BMOFF"] = str(lo)
    if p >= 0:
        env["RS_PART"] = "%d/%d" % (p, parts)
    rd, wr = os.pipe()
    pf = subprocess.Popen([os.path.join(BIN, "fpipe")], stdin=rd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    os.close(rd)
    link = "/tmp/vo_%d_%d.bin" % (i, p)                  # rs18 writes binary records only to a name ending in .bin
    if os.path.lexists(link):
        os.remove(link)
    os.symlink("/dev/fd/%d" % wr, link)
    r0 = os.times()
    t0 = time.time()
    pr = subprocess.Popen([os.path.join(BIN, "rs18"), "job", N12, link, str(K12), bm, str(Alo), str(Ahi), str(dlo), str(dhi), "22"],
                          pass_fds=(wr,), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    os.close(wr)
    out, err = pr.communicate()
    fo, fe = pf.communicate()
    r1 = os.times()
    os.remove(link)
    if win:
        os.remove(win)
    if pr.returncode:
        raise RuntimeError("rs18 rc %d: %s" % (pr.returncode, err[-300:]))
    if pf.returncode:
        raise RuntimeError("fpipe rc %d: %s" % (pf.returncode, fe[-300:]))
    v = out.strip().splitlines()[-1].split()
    c = dict(zip(v[0::2], v[1::2]))
    w = fo.split()
    f = dict(zip(w[0::2], (int(x) for x in w[1::2])))
    pruned = int(err.split("pruned_lattices")[1].split()[0]) if "pruned_lattices" in err else 0
    return {"counters": {k: c.get(k) for k in KEEP}, "pruned": pruned, "fp": {"n": f["records"], "s1": f["sum1"], "s2": f["sum2"], "x": f["xor"]},
            "zero": f["zero"], "user_s": round(r1.children_user - r0.children_user, 2), "wall_s": round(time.time() - t0, 2), "window": win is not None}


def _chk_path(i, p):
    if p < 0:
        return "%s/job/%03d/%06d.json" % (CHK, i // 1000, i)
    return "%s/part/%06d/p%04d.json" % (CHK, i, p)


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=1024, timeout=43200, retries=2, max_containers=400, scaledown_window=10, restrict_modal_access=True)
def check_part(spec):
    """spec = [job, part] (part = -1: a whole job).  Computes it again and compares with the stored status."""
    import os, time
    i, p = int(spec[0]), int(spec[1])
    _reload()
    cp = _chk_path(i, p)
    old = _load(cp)
    if old is not None and old.get("i") == i and old.get("p") == p and "fp" in old:
        if old.get("status_seen"):
            return [i, p, "already", old.get("ok")]
        res = old                                         # computed before, when there was no status yet: only compare now
    else:
        _tools()
        res = _recompute(i, p)
        _reload()
    st = _load(_paths(i, p)["st"])
    out = {"i": i, "p": p, "job": _plan_row(i)[:4], "fp": res["fp"], "zero": res["zero"], "pruned": res["pruned"], "counters": res["counters"],
           "user_s": res["user_s"], "wall_s": res["wall_s"], "cpu": res.get("cpu") or _cpu(), "t_end": res.get("t_end") or round(time.time(), 1),
           "status_seen": st is not None, "diff": []}
    if st is None:
        out["ok"] = None                                  # nothing stored (yet) to compare with; the numbers are kept
    else:
        d = out["diff"]
        if st.get("i") != i or st.get("p") != p or st.get("job") != out["job"]:
            d.append("status names another job")
        sc = st.get("counters", {})
        for k in KEEP:
            if str(sc.get(k)) != str(res["counters"].get(k)):
                d.append("%s: stored %s, now %s" % (k, sc.get(k), res["counters"].get(k)))
        if st.get("pruned") != res["pruned"]:
            d.append("pruned: stored %s, now %s" % (st.get("pruned"), res["pruned"]))
        if st.get("records") != res["fp"]["n"]:
            d.append("records: stored %s, stream %s" % (st.get("records"), res["fp"]["n"]))
        if res["zero"]:
            d.append("%d zero records in the stream" % res["zero"])
        if p < 0:
            f = st.get("fp", {})
            if [f.get("n"), f.get("s1"), f.get("s2"), f.get("x")] != [res["fp"]["n"], res["fp"]["s1"], res["fp"]["s2"], res["fp"]["x"]]:
                d.append("fingerprint differs from the status")
        out["ok"] = not d
        out["stored_user_s"] = st.get("user_s")
    _save(cp, out)
    vol.commit()
    return [i, p, "done", out["ok"]]


def _fp_file(path):
    import subprocess, os
    q = subprocess.run([os.path.join(BIN, "fp"), path], capture_output=True, text=True)
    if q.returncode:
        raise RuntimeError("fp rc %d on %s: %s" % (q.returncode, path, q.stderr[-200:]))
    w = q.stdout.split()
    return {"n": int(w[1]), "s1": int(w[3]), "s2": int(w[5]), "x": int(w[7])}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=86400, retries=2, max_containers=100, scaledown_window=10, restrict_modal_access=True)
def check_row(i, force=False):
    """A merged split row: the stored parts merged again without writing, and the stored merged files read once."""
    import os, time, subprocess
    i = int(i)
    _reload()
    cp = "%s/row/%06d.json" % (CHK, i)
    old = _load(cp)
    if old is not None and old.get("i") == i and old.get("ok") and not force:
        return [i, "already", True]
    _tools()
    Alo, Ahi, dlo, dhi, parts = _plan_row(i)
    if parts < 2:
        raise RuntimeError("job %d is not a split row" % i)
    st = _load(_paths(i, -1)["st"])
    if st is None:
        return [i, "not merged or status unreadable", None]
    why = []
    S = []
    for p in range(parts):
        s = _load(_paths(i, p)["st"])
        if s is None or s.get("i") != i or s.get("p") != p:
            why.append("status of part %d unreadable" % p)
        S.append(s)
    if why:
        _save(cp, {"i": i, "ok": False, "why": why, "t_end": round(time.time(), 1)})
        vol.commit()
        return [i, "done", False]
    t0 = time.time()
    files, idx = [], []
    for p in range(parts):
        if S[p]["records"]:
            f = _paths(i, p)["rec"]
            if os.path.getsize(f) != 24 * S[p]["records"]:
                why.append("part %d: file has %d bytes, status says %d records" % (p, os.path.getsize(f), S[p]["records"]))
            files.append(f)
            idx.append(p)
    pfp = {}
    merged = None
    if files and not why:
        q = subprocess.run([os.path.join(BIN, "rmergev")] + files, capture_output=True, text=True)
        if q.returncode:
            why.append("rmergev rc %d: %s" % (q.returncode, q.stderr[-200:].strip()))
        else:
            L = q.stdout.strip().splitlines()
            w = L[0].split()
            merged = {"records_in": int(w[1]), "n": int(w[3]), "s1": int(w[5]), "s2": int(w[7]), "x": int(w[9])}
            for ln in L[1:]:
                v = ln.split()
                p = idx[int(v[1])]
                pfp[p] = [int(v[3]), int(v[5]), int(v[7]), int(v[9])]
                if pfp[p][0] != S[p]["records"]:
                    why.append("part %d: %d records read, status says %d" % (p, pfp[p][0], S[p]["records"]))
    elif not files:
        merged = {"records_in": 0, "n": 0, "s1": 0, "s2": 0, "x": 0}
    t_parts = time.time() - t0
    sf = st.get("fp", {})
    if merged is not None:
        if [merged["n"], merged["s1"], merged["s2"], merged["x"]] != [sf.get("n"), sf.get("s1"), sf.get("s2"), sf.get("x")]:
            why.append("merging the stored parts again gives %s, the row's status has %s" % ([merged["n"], merged["s1"], merged["s2"], merged["x"]], [sf.get("n"), sf.get("s1"), sf.get("s2"), sf.get("x")]))
        if merged["records_in"] != st.get("part_records"):
            why.append("parts hold %d records, the row's status says %s" % (merged["records_in"], st.get("part_records")))
    # the stored merged files
    t1 = time.time()
    tot = {"n": 0, "s1": 0, "s2": 0, "x": 0}
    size = 0
    k = i // 1000
    for j in range(st.get("files", 0)):
        f = "%s/rec/%03d/%06d.%03d.bin" % (RR, k, i, j)
        if not os.path.exists(f):
            why.append("merged file %d is missing" % j)
            continue
        size += os.path.getsize(f)
        try:
            g = _fp_file(f)
        except Exception as e:
            why.append(repr(e)[:200])
            continue
        tot["n"] += g["n"]
        tot["s1"] = (tot["s1"] + g["s1"]) & M64
        tot["s2"] = (tot["s2"] + g["s2"]) & M64
        tot["x"] ^= g["x"]
    if [tot["n"], tot["s1"], tot["s2"], tot["x"]] != [sf.get("n"), sf.get("s1"), sf.get("s2"), sf.get("x")]:
        why.append("the stored merged files have fingerprint %s, the status has %s" % ([tot["n"], tot["s1"], tot["s2"], tot["x"]], [sf.get("n"), sf.get("s1"), sf.get("s2"), sf.get("x")]))
    if size != 24 * st.get("records", -1):
        why.append("the stored merged files have %d bytes, the status says %s records" % (size, st.get("records")))
    out = {"i": i, "job": [Alo, Ahi, dlo, dhi], "parts": parts, "ok": not why, "why": why, "merged": merged, "stored": tot, "status_fp": sf,
           "part_fp": [[p] + pfp[p] for p in sorted(pfp)], "empty_parts": [p for p in range(parts) if not S[p]["records"]],
           "parts_s": round(t_parts, 1), "merged_s": round(time.time() - t1, 1), "bytes_read": size + sum(24 * S[p]["records"] for p in idx),
           "cpu": _cpu(), "t_end": round(time.time(), 1)}
    _save(cp, out)
    vol.commit()
    return [i, "done", out["ok"]]


def _audit_one(args):
    """[i, verdict] for one whole job: 'ok', 'none' (no status), 'torn' (status does not parse), or the fault."""
    import os, time
    i, row = args
    path = _paths(i, -1)
    if not os.path.exists(path["st"]):
        return [i, "none"]
    st = _load(path["st"])
    if st is None:
        try:
            age = time.time() - os.stat(path["st"]).st_mtime
        except OSError:
            age = 0
        return [i, "torn" if age > 900 else "young"]
    if st.get("i") != i or st.get("p") != -1 or st.get("job") != list(row[:4]):
        return [i, "status names another job"]
    n = st.get("records", -1)
    f = st.get("fp", {})
    if n == 0:
        return [i, "ok" if [f.get("n"), f.get("s1"), f.get("s2"), f.get("x")] == [0, 0, 0, 0] else "empty job with a fingerprint"]
    try:
        size = os.path.getsize(path["rec"])
    except OSError:
        return [i, "record file missing"]
    if size != 24 * n:
        return [i, "record file has %d bytes, status says %d records" % (size, n)]
    try:
        g = _fp_file(path["rec"])
    except Exception as e:
        return [i, repr(e)[:150]]
    if [g["n"], g["s1"], g["s2"], g["x"]] != [f.get("n"), f.get("s1"), f.get("s2"), f.get("x")]:
        return [i, "fingerprint of the stored file differs from the status"]
    return [i, "ok"]


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=2048, timeout=14400, retries=1, max_containers=120, scaledown_window=10, restrict_modal_access=True)
def audit(k):
    """Whole jobs of one thousand.  Keeps chk/st/KKK.json; jobs found good before are not read again."""
    import os, time
    from concurrent.futures import ThreadPoolExecutor
    k = int(k)
    _reload()
    _tools()
    rows = _plan()
    lo, hi = 1000 * k, min(len(rows), 1000 * k + 1000)
    cp = "%s/st/%03d.json" % (CHK, k)
    old = _load(cp) or {}
    good = set(old.get("ok", []))
    todo = [(i, rows[i]) for i in range(lo, hi) if rows[i][4] < 2 and i not in good]
    t0 = time.time()
    with ThreadPoolExecutor(6) as ex:
        R = list(ex.map(_audit_one, todo))
    good |= {i for i, v in R if v == "ok"}
    bad = [[i, v] for i, v in R if v not in ("ok", "none", "young", "torn")]
    torn = [i for i, v in R if v == "torn"]
    out = {"k": k, "whole_jobs": sum(1 for i in range(lo, hi) if rows[i][4] < 2), "ok": sorted(good), "bad": bad, "torn": torn,
           "none": sum(1 for i, v in R if v == "none"), "young": sum(1 for i, v in R if v == "young"),
           "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), "seconds": round(time.time() - t0, 1)}
    _save(cp, out)
    vol.commit()
    return {"k": k, "whole_jobs": out["whole_jobs"], "ok": len(good), "bad": bad[:20], "nbad": len(bad), "torn": torn[:20], "ntorn": len(torn),
            "none": out["none"], "young": out["young"], "new": sum(1 for i, v in R if v == "ok"), "seconds": out["seconds"]}


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def verdict():
    """Everything the checks have written, added up."""
    import os, time
    from concurrent.futures import ThreadPoolExecutor
    _reload()
    rows = _plan()
    split = [i for i, r in enumerate(rows) if r[4] > 1]
    with ThreadPoolExecutor(64) as ex:
        ROW = dict(zip(split, ex.map(lambda i: _load("%s/row/%06d.json" % (CHK, i)), split)))
        specs = [(i, p) for i in split for p in range(rows[i][4])]
        PART = dict(zip(specs, ex.map(lambda s: _load(_chk_path(s[0], s[1])), specs)))
        ks = list(range((len(rows) + 999) // 1000))
        AUD = dict(zip(ks, ex.map(lambda k: _load("%s/st/%03d.json" % (CHK, k)), ks)))
    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), "split_rows": len(split), "parts": len(specs)}
    out["rows_checked"] = sum(1 for v in ROW.values() if v)
    out["rows_ok"] = sum(1 for v in ROW.values() if v and v.get("ok"))
    out["rows_bad"] = [[i, v.get("why", [])[:2]] for i, v in ROW.items() if v and not v.get("ok")][:30]
    out["parts_recomputed"] = sum(1 for v in PART.values() if v)
    out["parts_counters_ok"] = sum(1 for v in PART.values() if v and v.get("ok"))
    out["parts_counters_bad"] = [[s[0], s[1], v.get("diff", [])[:2]] for s, v in PART.items() if v and v.get("ok") is False][:30]
    out["parts_no_status"] = sum(1 for v in PART.values() if v and v.get("ok") is None)
    same = diff = 0
    bad = []
    for i in split:
        r = ROW[i]
        if not r:
            continue
        stored = {x[0]: x[1:] for x in r.get("part_fp", [])}
        for p in range(rows[i][4]):
            v = PART[(i, p)]
            if not v:
                continue
            f = v["fp"]
            mine = [f["n"], f["s1"], f["s2"], f["x"]]
            if p in stored:
                if stored[p] == mine:
                    same += 1
                else:
                    diff += 1
                    bad.append([i, p])
            elif p in r.get("empty_parts", []):
                if mine == [0, 0, 0, 0]:
                    same += 1
                else:
                    diff += 1
                    bad.append([i, p])
    out["parts_fp_same"] = same
    out["parts_fp_differ"] = diff
    out["parts_fp_bad"] = bad[:50]
    a = [v for v in AUD.values() if v]
    out["audit_thousands"] = len(a)
    out["audit_whole_jobs"] = sum(v["whole_jobs"] for v in a)
    out["audit_ok"] = sum(len(v["ok"]) for v in a)
    out["audit_bad"] = [x for v in a for x in v["bad"]][:50]
    out["audit_nbad"] = sum(len(v["bad"]) for v in a)
    out["audit_torn"] = [x for v in a for x in v["torn"]][:100]
    out["audit_ntorn"] = sum(len(v["torn"]) for v in a)
    _save(CHK + "/verdict.json", out)
    vol.commit()
    return out
