"""cab12h.py : every number with two or more ways, written out (app cab12h).  Made AFTER the count, from the count's own range
files; it changes nothing of the count.

  list2([tag, j])     one range: the range's files are copied to local disk and merged by klist, which is the count's way counter
                      (kcount.c) with one change: it writes a line for every number, not only for candidates.  Checks:
                        - every file read has the fingerprint of its stage A marker;
                        - everything klist prints that kcount prints (records, fingerprint, numbers, candidates, every histogram,
                          both digests) equals the first count's file b/JJJJ.json;
                        - one line a number: the lines are as many as the numbers of the range;
                        - the lines of the candidates with four or more ways are, byte for byte, the list the dataset pass wrote
                          (ds4/JJJJ.txt.gz), whose every way was checked in Python;
                        - klist itself checks that every written way gives its number.
                      Output <tag>/ds2/JJJJ.txt.gz, sorted by n:    n ways g tau seen pairs x1 y1 x2 y2 ...
                      For a candidate (tau >= 2) ways is exact.  For any other number the ways are the ones the search saw:
                      all of them below X0, possibly not all above.
                      Marker <tag>/ds2/JJJJ.json with the counts and the checksums.
  verify2([tag, j])   reads a stored file back: checksum of the file, checksum and line count of its text.
  total2(tag)         adds up the markers -> <tag>/ds2/index.json.

Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12h")
image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy==2.1.3")      # the image of cab12c2 / cab12d, already built
vol = modal.Volume.from_name("cab12")
V = "/v"
VOLS = {V: vol}
TOOLDIR = V + "/tools"
FIRST_SHA = "1c982c469c6e936c584742b24c47038dc5967a0808c71272d11449e387750291"          # cab12c.py: its helpers
KLIST_SRC_SHA = "4a70bab9fe8714c38cac98b51592f155ea8bccde21cedddb9ea7fab2b07e8755"       # klist.c
KLIST_BIN_SHA = "cfa93b3eaeb91bc03564cae2cb853ff423d5abe84734819d59745c9fcfdddd9a"       # klist, gcc 13.3 -O2 -static
THR = 2
OUT = "ds2"
BLOCK = 64 << 20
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
    """cab12c.py from the volume (checked), loaded as a plain module; and the static klist (checked)."""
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
    bdir = "/tmp/hbin"
    b = bdir + "/klist"
    if not os.path.exists(b):
        os.makedirs(bdir, exist_ok=True)
        shutil.copyfile(TOOLDIR + "/bin/klist", b + ".tmp")
        if _sha(b + ".tmp") != KLIST_BIN_SHA or _sha(TOOLDIR + "/klist.c") != KLIST_SRC_SHA:
            raise RuntimeError("klist or its source has the wrong checksum")
        os.chmod(b + ".tmp", 0o755)
        os.replace(b + ".tmp", b)
    m.vol = vol
    m.KLIST = b
    m._tools = lambda: None
    _M.append(m)
    return m


def _pump(fifo, dst, workers=3):
    """Read klist's lines from the pipe, pack them as gzip members (blocks cut at line ends, packed in parallel, kept in order)
    and write them to dst.  Returns (lines, text bytes, sha256 of the text, gz bytes, sha256 of the gz file)."""
    import hashlib, os, zlib
    from concurrent.futures import ThreadPoolExecutor
    from collections import deque

    def pack(block):
        c = zlib.compressobj(6, zlib.DEFLATED, 31)
        return c.compress(block) + c.flush()

    ht, hg = hashlib.sha256(), hashlib.sha256()
    lines = tbytes = gbytes = 0
    pend = deque()
    with open(fifo, "rb", buffering=1 << 20) as f, open(dst, "wb", buffering=0) as g, ThreadPoolExecutor(workers) as ex:
        rest = b""
        while True:
            buf = f.read(BLOCK)                       # a buffered read: comes back short only at the end
            data = rest + buf
            if buf:
                cut = data.rfind(b"\n") + 1
                block, rest = data[:cut], data[cut:]
            else:
                if data and not data.endswith(b"\n"):
                    raise RuntimeError("the list does not end with a line end")
                block, rest = data, b""
            if block:
                ht.update(block)
                lines += block.count(b"\n")
                tbytes += len(block)
                pend.append(ex.submit(pack, block))
            while pend and (len(pend) > workers + 1 or not buf):
                z = pend.popleft().result()
                hg.update(z)
                g.write(z)
                gbytes += len(z)
            if not buf:
                break
        g.flush()
        os.fsync(g.fileno())
    return lines, tbytes, ht.hexdigest(), gbytes, hg.hexdigest()


def _list2(spec):
    import os, subprocess, time, shutil, uuid, threading
    from concurrent.futures import ThreadPoolExecutor
    tag, j = spec[0], int(spec[1])
    force = len(spec) > 2 and bool(spec[2])
    M = _first_module()
    M._reload()
    d = M._ctx(tag)[2]
    odir = "%s/%s" % (d, OUT)
    out = "%s/%04d.json" % (odir, j)
    cuts, csha = M._cuts(tag)
    old = M._load(out)
    if old is not None and old.get("j") == j and old.get("cuts_sha256") == csha and old.get("klist_sha256") == KLIST_SRC_SHA and not force:
        return [j, "already", old["lines"]]
    first = M._load("%s/b/%04d.json" % (d, j))
    if first is None or first.get("j") != j or first.get("cuts_sha256") != csha or first.get("partial") or first.get("thr") != THR:
        return [j, "first count missing"]
    four = M._load("%s/ds4/%04d.json" % (d, j))
    if four is None or four.get("j") != j or four.get("cuts_sha256") != csha:
        return [j, "the list of four or more ways is missing"]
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
    loc = "/tmp/h_%s_%04d" % (tag.replace(":", "_"), j)
    shutil.rmtree(loc, ignore_errors=True)
    os.makedirs(loc)
    os.makedirs(odir, exist_ok=True)
    tmp = "%s/%04d.txt.gz.tmp%s" % (odir, j, uuid.uuid4().hex[:10])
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
        fifo = loc + "/k.top.txt"
        os.mkfifo(fifo)
        t1 = time.time()
        p = subprocess.Popen([M.KLIST, str(THR), loc + "/k", lst], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        box = {}

        def drain():
            box["out"], box["err"] = p.communicate()
            try:                                      # if klist ended without ever opening the pipe, let the reader go
                fd = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
                os.close(fd)
            except OSError:
                pass

        th = threading.Thread(target=drain)
        th.start()
        try:
            lines, tbytes, tsha, gbytes, gsha = _pump(fifo, tmp)
        finally:
            th.join()
        if p.returncode:
            raise RuntimeError("klist rc %d on range %d: %s" % (p.returncode, j, (box.get("err") or "")[-300:]))
        t_list = time.time() - t1
        text = box["out"]
        lbw = {}
        keep = []
        for ln in text.splitlines():
            if ln.startswith("lines_by_ways"):
                lbw = {int(kv.split(":")[0]): int(kv.split(":")[1]) for kv in ln.split()[1:]}
            else:
                keep.append(ln)
        R = M._parse_kcount("\n".join(keep))
        fin = [0, 0, 0, 0]
        for k, u in enumerate(us):
            if R["inputs"].get(k) != expect[u]:
                raise RuntimeError("range %d: file of unit %d has fingerprint %s, its marker says %s" % (j, u, R["inputs"].get(k), expect[u]))
            M._add(fin, expect[u])
        if R["records_in"] != fin[0] or fin != first.get("fp_in"):
            raise RuntimeError("range %d: the files read are not the files the first count read" % j)
        soft = ("rho64_calls", "rho96_calls", "primes_above_2_64", "lines", "lines_w4", "other_numbers_with_4_or_more_seen_ways")
        diff = sorted(k for k, v in R.items() if k not in ("inputs",) + soft and first.get(k) != v)
        if diff:
            raise RuntimeError("range %d: this pass differs from the first count in %s" % (j, diff))
        if R.get("lines") != lines or lines != R["numbers"] - R.get("unresolved", 0) or sum(lbw.values()) != lines:
            raise RuntimeError("range %d: %s lines written, %s lines counted by klist, %s numbers" % (j, lines, R.get("lines"), R["numbers"]))
        w4 = loc + "/k.w4.txt"
        if _sha(w4) != four["text_sha256"] or os.path.getsize(w4) != four["text_bytes"]:
            raise RuntimeError("range %d: the lines with four or more ways are not the dataset pass's list" % j)
        other4 = R.get("other_numbers_with_4_or_more_seen_ways", 0)
        if R.get("lines_w4") != four["lines"] or sum(v for k, v in lbw.items() if k >= 4) != four["lines"] + other4:
            raise RuntimeError("range %d: the count of lines with four or more ways does not fit the dataset pass's list" % j)
        t2 = time.time()
        os.replace(tmp, "%s/%04d.txt.gz" % (odir, j))
        vol.commit()
        res = {"j": j, "range": four.get("range"), "thr": THR, "cuts_sha256": csha, "klist_sha256": KLIST_SRC_SHA, "units": len(us),
               "records_in": R["records_in"], "numbers": R["numbers"], "candidates": R["candidates"], "unresolved": R["unresolved"], "lines": lines,
               "by_ways": {str(k): v for k, v in sorted(lbw.items())}, "text_sha256": tsha, "text_bytes": tbytes, "gz_sha256": gsha, "gz_bytes": gbytes,
               "four_or_more_equal_dataset_pass": True, "other_numbers_with_4_or_more_seen_ways": other4, "copy_s": round(t_copy, 1), "list_s": round(t_list, 1), "t_end": round(time.time(), 1)}
        M._save(out, res)
        vol.commit()
        return [j, "done", lines, gbytes, round(time.time() - t0, 1)]
    finally:
        shutil.rmtree(loc, ignore_errors=True)
        try:
            os.remove(tmp)
        except OSError:
            pass


@app.function(image=image, volumes=VOLS, cpu=4.0, memory=8192, timeout=28800, retries=2, max_containers=120, scaledown_window=10, restrict_modal_access=True)
def list2(spec):
    return _list2(spec)


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=14400, retries=2, max_containers=120, scaledown_window=10, restrict_modal_access=True)
def verify2(spec):
    """Reads a stored file back from the volume: checksum of the file; checksum, size and line count of its text."""
    import hashlib, zlib
    tag, j = spec[0], int(spec[1])
    M = _first_module()
    M._reload()
    d = M._ctx(tag)[2]
    mk = M._load("%s/%s/%04d.json" % (d, OUT, j))
    if mk is None or mk.get("j") != j:
        return [j, "no marker"]
    hg, ht = hashlib.sha256(), hashlib.sha256()
    lines = tbytes = 0
    dec = zlib.decompressobj(31)
    last = b""
    with open("%s/%s/%04d.txt.gz" % (d, OUT, j), "rb", buffering=0) as f:
        while True:
            b = f.read(16 << 20)
            if not b:
                break
            hg.update(b)
            while b:
                t = dec.decompress(b)
                if t:
                    ht.update(t)
                    lines += t.count(b"\n")
                    tbytes += len(t)
                    last = t[-1:]
                b = dec.unused_data
                if dec.eof:
                    dec = zlib.decompressobj(31)
                elif b:
                    raise RuntimeError("unexpected data")
                else:
                    break
    if hg.hexdigest() != mk["gz_sha256"]:
        return [j, "FILE CHECKSUM DIFFERS"]
    if ht.hexdigest() != mk["text_sha256"] or tbytes != mk["text_bytes"] or lines != mk["lines"] or last != b"\n":
        return [j, "TEXT DIFFERS"]
    return [j, "ok", lines]


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def total2(tag):
    """Adds up the markers of all ranges; the lines must be the numbers of the count."""
    import time
    from concurrent.futures import ThreadPoolExecutor
    M = _first_module()
    M._reload()
    d = M._ctx(tag)[2]
    cuts, csha = M._cuts(tag)
    nb = len(cuts) + 1
    with ThreadPoolExecutor(64) as ex:
        MK = list(ex.map(lambda j: M._load("%s/%s/%04d.json" % (d, OUT, j)), range(nb)))
    missing = [j for j in range(nb) if MK[j] is None or MK[j].get("cuts_sha256") != csha or MK[j].get("j") != j]
    by = {}
    lines = gz = text = recs = nums = other4 = 0
    files = []
    for j in range(nb):
        m = MK[j]
        if j in missing:
            continue
        lines += m["lines"]; gz += m["gz_bytes"]; text += m["text_bytes"]; recs += m["records_in"]; nums += m["numbers"]; other4 += m.get("other_numbers_with_4_or_more_seen_ways", 0)
        for k, v in m["by_ways"].items():
            by[k] = by.get(k, 0) + v
        files.append([j, m["lines"], m["gz_bytes"], m["gz_sha256"], m["text_sha256"], (m.get("range") or [None])[0]])
    T = M._load("%s/total.json" % d)
    tn = ((T or {}).get("stage_b") or {}).get("numbers")
    res = {"tag": tag, "ranges": nb, "ranges_done": nb - len(missing), "missing": missing[:50], "lines": lines, "numbers": nums, "records_in": recs,
           "by_ways": dict(sorted(by.items(), key=lambda kv: int(kv[0]))), "gz_bytes": gz, "text_bytes": text, "count_numbers": tn, "other_numbers_with_4_or_more_seen_ways": other4,
           "equals_count": (not missing) and tn == lines == nums, "klist_sha256": KLIST_SRC_SHA, "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())}
    M._save("%s/%s/index.json" % (d, OUT), dict(res, files=files))
    vol.commit()
    return res
