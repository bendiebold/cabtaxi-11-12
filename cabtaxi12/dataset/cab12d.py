"""cab12d.py : the list of every counted number with four or more ways (app cab12d).  Made AFTER the count, from the count's own
range files; it changes nothing of the count.

  dataset([tag, j])   one range: the range's files are copied to local disk and merged and counted once more by the checked static
                      kcount, this time writing every candidate with 4 or more ways (the count itself lists 9 or more).  Checks:
                        - every file read has the fingerprint of its stage A marker;
                        - everything kcount prints (records, fingerprint, numbers, candidates, every histogram, both digests)
                          equals the first count's file b/JJJJ.json;
                        - the lines with 9 or more ways are, line for line, the first count's list;
                        - the number of lines with k ways equals the histogram for every k >= 4;
                        - every listed way is checked by itself in Python: x^3 + y^3 = n with whole numbers;
                        - the numbers are strictly increasing and lie in the range.
                      Output <tag>/ds4/JJJJ.txt.gz, one line a number, sorted by n:
                          n ways g tau seen pairs x1 y1 x2 y2 ...
                      n = x^3 + y^3 for every listed pair (x >= y, y may be negative or zero), all ways are listed;
                      g is the greatest common divisor of all the x and y: g > 1 means n is the number n / g^3 scaled by the cube
                      g^3, with the same number of ways; tau is the cover number of the pair records of n (the least number of
                      ways that meet every recorded pair), seen the number of ways the search saw, pairs the number of pair
                      records of n.
                      Marker <tag>/ds4/JJJJ.json with the counts and the checksums of the file.
  verify([tag, j])    reads a stored file back and compares its checksums and its counts with the marker.
  total_ds(tag)       adds up the markers and compares the sums with the totals of the count.

A candidate is a number whose cover number is at least 2 in the records.  Below X0 (every pair of ways lies on a searched row) a
number with four or more ways always is one; above X0 the list holds what the search saw.
Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12d")
image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy==2.1.3")      # the image of cab12c2, already built
vol = modal.Volume.from_name("cab12")
V = "/v"
VOLS = {V: vol}
TOOLDIR = V + "/tools"
FIRST_SHA = "1c982c469c6e936c584742b24c47038dc5967a0808c71272d11449e387750291"          # cab12c.py: its helpers and its list of source checksums
THR, WMIN = 2, 4
OUT = "ds4"
_M = []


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


def _first_module():
    """cab12c.py from the volume (checked), loaded as a plain module, with the static kcount (checked against its source checksum)."""
    import os, shutil, sys, types
    if _M:
        return _M[0]
    src = TOOLDIR + "/cab12c.py"
    if _sha(src) != FIRST_SHA:
        raise RuntimeError("cab12c.py has the wrong checksum")

    class _F:
        def __getattr__(self, k):
            return _F()

        def __call__(self, *a, **k):
            if len(a) == 1 and callable(a[0]) and not k:
                return a[0]
            return _F()

    stub = types.ModuleType("cab12c_modal_standin")
    stub.App = lambda *a, **k: _F()
    stub.Image = _F()
    stub.Volume = _F()
    sys.modules["cab12c_modal_standin"] = stub
    text = open(src).read()
    if text.count("\nimport modal\n") != 1:
        raise RuntimeError("cab12c.py does not import modal the expected way")
    text = text.replace("\nimport modal\n", "\nimport cab12c_modal_standin as modal\n")
    m = types.ModuleType("cab12c_first")
    m.__file__ = src
    exec(compile(text, src, "exec"), m.__dict__)
    bdir = "/tmp/cbin4"
    b = bdir + "/kcount"
    if not os.path.exists(b):
        os.makedirs(bdir, exist_ok=True)
        shutil.copyfile(TOOLDIR + "/bin/kcount", b + ".tmp")
        words = open(TOOLDIR + "/bin/kcount.sha256").read().split()     # "<sha of the binary>  kcount  <sha of its source>  kcount.c"
        if len(words) < 4 or words[2] != m.SHA["kcount.c"]:
            raise RuntimeError("the kcount binary was not built from the source cab12c.py names")
        if _sha(b + ".tmp") != words[0]:
            raise RuntimeError("the kcount binary has the wrong checksum")
        os.chmod(b + ".tmp", 0o755)
        os.replace(b + ".tmp", b)
    m.vol = vol
    m.BIN = bdir
    m._tools = lambda: None
    _M.append(m)
    return m


def process_top(path_in, path_out_gz, lo, hi):
    """kcount's list "n ways tau seen pairs s t s t ..." -> the file "n ways g tau seen pairs x y x y ...", every way checked.
    Returns (lines, by_ways, primitive_by_ways, lines with 9 or more ways as kcount wrote them, sha256 of the text, bytes of the text)."""
    import gzip, hashlib
    from math import gcd
    by, prim, nine = {}, {}, []
    lines = 0
    nbytes = 0
    last = -1
    h = hashlib.sha256()
    with open(path_in) as f, gzip.open(path_out_gz, "wb", compresslevel=6) as g:
        for ln in f:
            w = ln.split()
            n, k = int(w[0]), int(w[1])
            if k < WMIN or len(w) != 5 + 2 * k:
                raise RuntimeError("a line of the wrong shape: %s" % ln[:80])
            if n <= last or n < lo or (hi is not None and n >= hi):
                raise RuntimeError("a number out of order or out of the range: %d" % n)
            last = n
            gg = 0
            xy = []
            seen_s = set()
            for i in range(k):
                s, t = int(w[5 + 2 * i]), int(w[6 + 2 * i])
                if s < 1 or t < 0 or (s + t) & 1 or s in seen_s:
                    raise RuntimeError("a way of the wrong shape for %d" % n)
                seen_s.add(s)
                x, y = (s + t) >> 1, (s - t) >> 1
                if x * x * x + y * y * y != n:
                    raise RuntimeError("a listed way is not a way of %d" % n)
                gg = gcd(gg, x, y)
                xy.append("%d %d" % (x, y))
            if gg < 1 or n % (gg ** 3):
                raise RuntimeError("the common divisor of %d is wrong" % n)
            b = ("%d %d %d %s %s %s %s\n" % (n, k, gg, w[2], w[3], w[4], " ".join(xy))).encode()
            g.write(b)
            h.update(b)
            nbytes += len(b)
            lines += 1
            by[k] = by.get(k, 0) + 1
            if gg == 1:
                prim[k] = prim.get(k, 0) + 1
            if k >= 9:
                nine.append(ln.rstrip("\n"))
    return lines, by, prim, nine, h.hexdigest(), nbytes


def _dataset(spec):
    import os, subprocess, time, shutil
    from concurrent.futures import ThreadPoolExecutor
    tag, j = spec[0], int(spec[1])
    variant = str(spec[2]) if len(spec) > 2 else ""
    force = len(spec) > 3 and bool(spec[3])
    if not all(ch.isalnum() for ch in variant):
        raise RuntimeError("bad folder name")
    M = _first_module()
    M._reload()
    d = M._ctx(tag)[2]
    odir = "%s/%s%s" % (d, OUT, variant)
    out = "%s/%04d.json" % (odir, j)
    cuts, csha = M._cuts(tag)
    old = M._load(out)
    if old is not None and old.get("j") == j and old.get("cuts_sha256") == csha and not force:
        return [j, "already", old["lines"]]
    first = M._load("%s/b%s/%04d.json" % (d, variant, j))
    if first is None or first.get("j") != j or first.get("cuts_sha256") != csha or first.get("partial"):
        return [j, "first count missing"]
    units = M._unitfile(tag)["units"]
    nu = len(units)
    with ThreadPoolExecutor(64) as ex:
        MK = list(ex.map(lambda u: M._load("%s/a/u%05d.json" % (d, u)), range(nu)))
    expect = {}
    for u in range(nu):
        m = MK[u]
        if m is None or m.get("files") != units[u] or m.get("cuts_sha256") != csha:
            return [j, "not ready", u]
        if str(j) in m["out"]:
            expect[u] = m["out"][str(j)]
    bdir = "%s/bkt/%04d" % (d, j)
    us = sorted(expect)
    lo = cuts[j - 1] if j > 0 else 0
    hi = cuts[j] if j < len(cuts) else None
    loc = "/tmp/d_%s_%04d" % (tag.replace(":", "_"), j)
    shutil.rmtree(loc, ignore_errors=True)
    os.makedirs(loc)
    try:
        t0 = time.time()

        def fetch(u):
            src = "%s/u%05d.bin" % (bdir, u)
            if os.path.getsize(src) != 24 * expect[u][0]:
                raise RuntimeError("range %d: file of unit %d has the wrong size" % (j, u))
            M._get(src, "%s/u%05d.bin" % (loc, u))

        with ThreadPoolExecutor(16) as ex:
            list(ex.map(fetch, us))
        t_copy = time.time() - t0
        lst = loc + "/list"
        open(lst, "w").write("".join("%s/u%05d.bin\n" % (loc, u) for u in us))
        t1 = time.time()
        q = subprocess.run([os.path.join(M.BIN, "kcount"), str(THR), str(WMIN), loc + "/k", lst], capture_output=True, text=True)
        if q.returncode:
            raise RuntimeError("kcount rc %d on range %d: %s" % (q.returncode, j, q.stderr[-300:]))
        t_count = time.time() - t1
        R = M._parse_kcount(q.stdout)
        fin = [0, 0, 0, 0]
        for k, u in enumerate(us):
            if R["inputs"].get(k) != expect[u]:
                raise RuntimeError("range %d: file of unit %d has fingerprint %s, its marker says %s" % (j, u, R["inputs"].get(k), expect[u]))
            M._add(fin, expect[u])
        if R["records_in"] != fin[0] or fin != first.get("fp_in"):
            raise RuntimeError("range %d: the files read are not the files the first count read" % j)
        soft = ("rho64_calls", "rho96_calls", "primes_above_2_64")
        diff = sorted(k for k, v in R.items() if k not in ("inputs",) + soft and first.get(k) != v)
        if diff:
            raise RuntimeError("range %d: this pass differs from the first count in %s" % (j, diff))
        if first.get("thr") != THR:
            raise RuntimeError("range %d: the first count's file is not as expected" % j)
        t2 = time.time()
        gz = loc + "/out.txt.gz"
        lines, by, prim, nine, tsha, tbytes = process_top(loc + "/k.top.txt", gz, lo, hi)
        if nine != first.get("top"):
            raise RuntimeError("range %d: the lines with 9 or more ways are not the first count's list" % j)
        hw = {}
        for key in ("ways_tau2", "ways_tau3"):
            for k, v in R["hist"].get(key, {}).items():
                if int(k) >= WMIN:
                    hw[int(k)] = hw.get(int(k), 0) + v
        if hw != by:
            raise RuntimeError("range %d: lines by number of ways %s, the histogram says %s" % (j, by, hw))
        gsha = _sha(gz)
        gbytes = os.path.getsize(gz)
        os.makedirs(odir, exist_ok=True)
        M._put_sync(gz, "%s/%04d.txt.gz" % (odir, j))
        vol.commit()
        res = {"j": j, "range": [str(lo), str(hi) if hi is not None else None], "thr": THR, "wmin": WMIN, "cuts_sha256": csha, "kcount_sha256": M.SHA["kcount.c"],
               "units": len(us), "records_in": R["records_in"], "candidates": R["candidates"], "unresolved": R["unresolved"], "lines": lines,
               "by_ways": {str(k): v for k, v in sorted(by.items())}, "primitive_by_ways": {str(k): v for k, v in sorted(prim.items())},
               "nine_or_more": len(nine), "text_sha256": tsha, "text_bytes": tbytes, "gz_sha256": gsha, "gz_bytes": gbytes,
               "soft_differences": sorted(k for k in soft if first.get(k) != R.get(k)),
               "copy_s": round(t_copy, 1), "count_s": round(t_count, 1), "write_s": round(time.time() - t2, 1), "t_end": round(time.time(), 1)}
        M._save(out, res)
        vol.commit()
        return [j, "done", lines, res["by_ways"], round(time.time() - t0, 1)]
    finally:
        shutil.rmtree(loc, ignore_errors=True)


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=14400, retries=3, max_containers=800, scaledown_window=10, restrict_modal_access=True)
def dataset(spec):
    return _dataset(spec)


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=3600, retries=2, max_containers=200, scaledown_window=10, restrict_modal_access=True)
def verify(spec):
    """Reads a stored file back: checksum of the file, checksum and size of its text, lines by number of ways, against the marker."""
    import gzip, hashlib
    tag, j = spec[0], int(spec[1])
    variant = str(spec[2]) if len(spec) > 2 else ""
    if not all(ch.isalnum() for ch in variant):
        raise RuntimeError("bad folder name")
    M = _first_module()
    M._reload()
    odir = "%s/%s%s" % (M._ctx(tag)[2], OUT, variant)
    mk = M._load("%s/%04d.json" % (odir, j))
    if mk is None:
        return [j, "no marker"]
    path = "%s/%04d.txt.gz" % (odir, j)
    try:
        if _sha(path) != mk["gz_sha256"]:
            return [j, "FILE CHECKSUM DIFFERS"]
        h = hashlib.sha256()
        nb = 0
        by = {}
        last = -1
        with gzip.open(path, "rb") as f:
            for ln in f:
                h.update(ln)
                nb += len(ln)
                w = ln.split(None, 2)
                n, k = int(w[0]), int(w[1])
                if n <= last:
                    return [j, "NOT INCREASING"]
                last = n
                by[str(k)] = by.get(str(k), 0) + 1
    except Exception as e:
        return [j, "UNREADABLE", repr(e)[:200]]
    if h.hexdigest() != mk["text_sha256"] or nb != mk["text_bytes"] or by != mk["by_ways"]:
        return [j, "TEXT DIFFERS"]
    return [j, "ok", mk["lines"]]


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def total_ds(tag, variant=""):
    """Adds up the markers of all ranges; compares the lines by number of ways with the totals of the count (total<variant>.json)."""
    import time
    from concurrent.futures import ThreadPoolExecutor
    if not all(ch.isalnum() for ch in variant):
        raise RuntimeError("bad folder name")
    M = _first_module()
    M._reload()
    d = M._ctx(tag)[2]
    odir = "%s/%s%s" % (d, OUT, variant)
    cuts, csha = M._cuts(tag)
    nb = len(cuts) + 1
    with ThreadPoolExecutor(64) as ex:
        MK = list(ex.map(lambda j: M._load("%s/%04d.json" % (odir, j)), range(nb)))
    missing = [j for j in range(nb) if MK[j] is None or MK[j].get("cuts_sha256") != csha or MK[j].get("j") != j]
    by, prim = {}, {}
    lines = gz = text = recs = cand = unres = 0
    files = []
    for j in range(nb):
        m = MK[j]
        if j in missing:
            continue
        lines += m["lines"]
        gz += m["gz_bytes"]
        text += m["text_bytes"]
        recs += m["records_in"]
        cand += m["candidates"]
        unres += m["unresolved"]
        for k, v in m["by_ways"].items():
            by[k] = by.get(k, 0) + v
        for k, v in m["primitive_by_ways"].items():
            prim[k] = prim.get(k, 0) + v
        files.append([j, m["lines"], m["gz_bytes"], m["gz_sha256"], m["text_sha256"], m["range"][0]])
    T = M._load("%s/total%s.json" % (d, variant))
    same = None
    count_hist = None
    if T is not None:
        hb = (T.get("stage_b") or {}).get("hist") or {}
        count_hist = {}
        for key in ("ways_tau2", "ways_tau3"):
            for k, v in (hb.get(key) or {}).items():
                if int(k) >= WMIN:
                    count_hist[k] = count_hist.get(k, 0) + v
        same = (not missing) and count_hist == by and bool(T.get("complete"))
    key = lambda kv: int(kv[0])
    res = {"tag": tag, "variant": variant, "ranges": nb, "ranges_done": nb - len(missing), "missing": missing[:50], "wmin": WMIN, "lines": lines,
           "by_ways": dict(sorted(by.items(), key=key)), "primitive_by_ways": dict(sorted(prim.items(), key=key)),
           "records_in": recs, "candidates": cand, "unresolved_not_listed": unres, "gz_bytes": gz, "text_bytes": text,
           "count_total_present": T is not None, "count_by_ways": dict(sorted(count_hist.items(), key=key)) if count_hist is not None else None,
           "equals_count": same, "cuts_sha256": csha, "kcount_sha256": M.SHA["kcount.c"], "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())}
    M._save("%s/index.json" % odir, dict(res, files=files))
    vol.commit()
    return res
