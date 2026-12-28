"""cab12g.py : statistics of every pair record (app cab12g).  Made AFTER the count; it reads the count's range files and the
count's markers and writes only its own small results under <tag>/pst.

  stats([tag, j])     one range of the count: every record (n, s1, s2) in the range's files is read once by the C program pairstat,
                      which rebuilds both ways exactly and counts pairs by size of n, primitivity, sign class, height and own row
                      (see pairstat.c).  Checks: every file has the fingerprint its stage A marker gives for this range, and the
                      records read are the records the first count read for the range (number and fingerprint).
                      Result <tag>/pst/JJJJ.json.
  total_stats(tag)    adds the ranges up -> <tag>/pst/total.json; the number of records must be the first count's total.

Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12g")
image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy==2.1.3")      # the image of cab12c2 / cab12d / cab12e, already built
vol = modal.Volume.from_name("cab12")
V = "/v"
VOLS = {V: vol}
TOOLDIR = V + "/tools"
BIN_SHA = "6c2c59ff8268a029d882f8aac2cb8f5d0ec8926c5f9b12d714a2ae61deb472bf"          # the static binary pairstat (gcc -O3 -static, from pairstat.c with the checksum below)
SRC_SHA = "3eb251503f5c9e337cf824f43776fb167faecd7d059e064d3002e152a9606b27"
EDGES_SHA = "afa23b4139a083f0f05b8a70e9d7a67dfbf3c1ada0a80c6d7bbaa63e99190b9c"
X0 = {"s12": 99040086475670925155950366, "m11r": 17148312372963787071384}
M64 = (1 << 64) - 1
OUT = "pst"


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


def _dir(tag):
    if tag.startswith("m11r:"):
        t, base, run = tag[5:], V + "/m11r/", "m11r"
    else:
        t, base, run = tag, V + "/s12/", "s12"
    if not t or not all(ch.isalnum() or ch == "_" for ch in t):
        raise RuntimeError("bad tag %r" % tag)
    return base + t, run


def _load(path):
    import json
    try:
        with open(path, "rb") as f:
            return json.loads(f.read())
    except Exception:
        return None


def _save(path, obj):
    import json, os, uuid
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = "%s.tmp%s" % (path, uuid.uuid4().hex[:10])
    with open(tmp, "w") as f:
        json.dump(obj, f)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def _reload():
    try:
        vol.reload()
    except Exception:
        pass


def _tools():
    """The checked binary and bin edges on local disk."""
    import os, shutil
    d = "/tmp/pstbin"
    b, e = d + "/pairstat", d + "/edges.txt"
    if not os.path.exists(b) or not os.path.exists(e):
        os.makedirs(d, exist_ok=True)
        shutil.copyfile(TOOLDIR + "/bin/pairstat", b + ".tmp")
        shutil.copyfile(TOOLDIR + "/edges.txt", e + ".tmp")
        if _sha(b + ".tmp") != BIN_SHA or _sha(e + ".tmp") != EDGES_SHA:
            raise RuntimeError("pairstat or edges.txt on the volume has the wrong checksum")
        os.chmod(b + ".tmp", 0o755)
        os.replace(b + ".tmp", b)
        os.replace(e + ".tmp", e)
    return b, e


def parse(text):
    """pairstat's output -> a dictionary of small lists."""
    R = {"inputs": {}, "A": [], "P": [], "H": [], "R": [], "RH": [], "PH": [], "TH": [], "PW": [], "records": None}
    for ln in text.splitlines():
        w = ln.split()
        if not w:
            continue
        if w[0] == "input":
            R["inputs"][int(w[1])] = [int(w[3]), int(w[5]), int(w[7]), int(w[9])]
        elif w[0] == "records":
            R["records"] = int(w[1])
        elif w[0] in ("A", "P", "H", "RH", "PH", "TH"):
            R[w[0]].append([int(v) for v in w[1:]])
        elif w[0] == "R":
            R["R"].append([int(v) for v in w[1:]])
        elif w[0] == "PW":
            R["PW"].append([int(w[1]), int(w[2])])
        elif w[0] == "max_rho":
            R["max_rho"] = [w[1], w[3], int(w[5]), int(w[7])]
        elif w[0] == "max_product":
            R["max_product"] = [w[1], w[3], int(w[5]), int(w[7])]
    return R


def _stats(spec):
    import os, subprocess, time
    from concurrent.futures import ThreadPoolExecutor
    tag, j = spec[0], int(spec[1])
    force = len(spec) > 2 and bool(spec[2])
    _reload()
    d, run = _dir(tag)
    out = "%s/%s/%04d.json" % (d, OUT, j)
    csha = _sha(d + "/cuts.bin")
    old = _load(out)
    if old is not None and old.get("j") == j and old.get("cuts_sha256") == csha and old.get("src_sha256") == SRC_SHA and not force:
        return [j, "already", old["records"]]
    first = _load("%s/b/%04d.json" % (d, j))
    if first is None or first.get("j") != j or first.get("cuts_sha256") != csha or first.get("partial"):
        return [j, "first count missing"]
    units = _load(d + "/units.json")["units"]
    nu = len(units)
    with ThreadPoolExecutor(64) as ex:
        MK = list(ex.map(lambda u: _load("%s/a/u%05d.json" % (d, u)), range(nu)))
    expect = {}
    for u in range(nu):
        m = MK[u]
        if m is None or m.get("files") != units[u] or m.get("cuts_sha256") != csha:
            return [j, "not ready", u]
        if str(j) in m["out"]:
            expect[u] = m["out"][str(j)]
    us = sorted(expect)
    bdir = "%s/bkt/%04d" % (d, j)
    for u in us:
        if os.path.getsize("%s/u%05d.bin" % (bdir, u)) != 24 * expect[u][0]:
            raise RuntimeError("range %d: file of unit %d has the wrong size" % (j, u))
    b, e = _tools()
    lst = "/tmp/pst_%s_%04d.list" % (tag.replace(":", "_"), j)
    open(lst, "w").write("".join("%s/u%05d.bin\n" % (bdir, u) for u in us))
    t0 = time.time()
    q = subprocess.run([b, e, str(X0[run]), lst], capture_output=True, text=True)
    if q.returncode:
        raise RuntimeError("pairstat rc %d on range %d: %s" % (q.returncode, j, q.stderr[-300:]))
    R = parse(q.stdout)
    fin = [0, 0, 0, 0]
    for k, u in enumerate(us):
        if R["inputs"].get(k) != expect[u]:
            raise RuntimeError("range %d: file of unit %d has fingerprint %s, its marker says %s" % (j, u, R["inputs"].get(k), expect[u]))
        fin[0] += expect[u][0]
        fin[1] = (fin[1] + expect[u][1]) & M64
        fin[2] = (fin[2] + expect[u][2]) & M64
        fin[3] ^= expect[u][3]
    if R["records"] != fin[0] or fin != first.get("fp_in") or R["records"] != first.get("records_in"):
        raise RuntimeError("range %d: the records read are not the records the first count read" % j)
    if sum(v[2] for v in R["A"]) != R["records"] or sum(v[1] for v in R["PW"]) != R["records"]:
        raise RuntimeError("range %d: the counts do not add up to the records" % j)
    res = {"j": j, "cuts_sha256": csha, "src_sha256": SRC_SHA, "edges_sha256": EDGES_SHA, "x0": str(X0[run]), "units": len(us), "records": R["records"], "fp": fin,
           "A": R["A"], "P": R["P"], "H": R["H"], "R": R["R"], "RH": R["RH"], "PH": R["PH"], "TH": R["TH"], "PW": R["PW"],
           "max_rho": R.get("max_rho"), "max_product": R.get("max_product"), "stat_s": round(time.time() - t0, 1), "t_end": round(time.time(), 1)}
    _save(out, res)
    vol.commit()
    return [j, "done", R["records"], round(time.time() - t0, 1)]


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=14400, retries=3, max_containers=600, scaledown_window=10, restrict_modal_access=True)
def stats(spec):
    return _stats(spec)


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=8192, timeout=3600, restrict_modal_access=True)
def total_stats(tag):
    """Adds up the range results; the number of records and the fingerprint must be those of the first count's total."""
    from concurrent.futures import ThreadPoolExecutor
    _reload()
    d, run = _dir(tag)
    csha = _sha(d + "/cuts.bin")
    nb = os_path_getsize(d + "/cuts.bin") // 16 + 1
    with ThreadPoolExecutor(64) as ex:
        MK = list(ex.map(lambda j: _load("%s/%s/%04d.json" % (d, OUT, j)), range(nb)))
    missing = [j for j in range(nb) if MK[j] is None or MK[j].get("cuts_sha256") != csha or MK[j].get("j") != j or MK[j].get("src_sha256") != SRC_SHA]
    acc = {k: {} for k in ("A", "P", "H", "R", "RH", "PH", "TH", "PW")}
    recs = 0
    fp = [0, 0, 0, 0]
    best_rho, best_prod = None, None
    per_range = []
    for j in range(nb):
        m = MK[j]
        if j in missing:
            continue
        recs += m["records"]
        fp[0] += m["fp"][0]
        fp[1] = (fp[1] + m["fp"][1]) & M64
        fp[2] = (fp[2] + m["fp"][2]) & M64
        fp[3] ^= m["fp"][3]
        for k in acc:
            for row in m[k]:
                key = tuple(row[:-1])
                acc[k][key] = acc[k].get(key, 0) + row[-1]
        if m.get("max_rho") and (best_rho is None or float(m["max_rho"][0]) > float(best_rho[0])):
            best_rho = m["max_rho"]
        if m.get("max_product") and (best_prod is None or int(m["max_product"][0]) > int(best_prod[0])):
            best_prod = m["max_product"]
        per_range.append([j, m["records"], sum(v[2] for v in m["P"]), m["max_rho"][0] if m.get("max_rho") else None])
    T = _load(d + "/total.json")
    same = None
    if isinstance(T, dict) and isinstance(T.get("stage_b"), dict):
        same = bool(T["stage_b"].get("records_in") == recs and T["stage_b"].get("fp_in") == fp)
    res = {"tag": tag, "ranges": nb, "ranges_done": nb - len(missing), "missing": missing[:50], "records": recs, "fp": fp, "records_equal_count_total": same,
           "src_sha256": SRC_SHA, "edges_sha256": EDGES_SHA, "x0": str(X0[run]), "max_rho": best_rho, "max_product": best_prod}
    for k in acc:
        res[k] = [list(key) + [v] for key, v in sorted(acc[k].items())]
    res["per_range"] = per_range
    _save("%s/%s/total.json" % (d, OUT), res)
    vol.commit()
    return {k: res[k] for k in ("tag", "ranges", "ranges_done", "missing", "records", "fp", "records_equal_count_total", "max_rho", "max_product")} | {
        "pairs": sum(v[-1] for v in res["A"]), "primitive_pairs": sum(v[-1] for v in res["P"]), "PW": res["PW"]}


def os_path_getsize(p):
    import os
    return os.path.getsize(p)
