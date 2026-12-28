"""cab12c2.py : the second count of the Cabtaxi(12) search (app cab12c2), with separate code.

  recount([tag, j])   one range: the same bucket files the first count read are regrouped with numpy (kregroup.py), every record
                      is checked exactly, cover numbers are found another way, and the ways of every candidate are counted by
                      waysc12.c with its own factoring.  The result is compared with the first count's file b/JJJJ.json:
                      records, fingerprint, numbers, candidates, every histogram, the digests over (n, ways), and the numbers
                      with nine or more ways with all their ways.  Kept in b2/JJJJ.json with the list of differences.
  total2(tag)         adds up the ranges.
  count_both([tag, j]) both counts of one range in one container, one after the other, from ONE local copy of the range's files
                      (the volume's total read rate is the limit of the whole count, so the files are read once, not twice).
                      The first count is the code of cab12c.py itself (its _stage_b, loaded from the checked file), run with the
                      static kcount; the second is recount's code.  Each still compares the fingerprint of every file it read
                      with the marker of stage A, by its own code.
The image has numpy and no compiler: waysc12 and kcount are the static binaries that cab12c.build_static() made from the checked
sources.
Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12c2")
image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy==2.1.3")
vol = modal.Volume.from_name("cab12")
V = "/v"
VOLS = {V: vol}
RR = V + "/s12"
TOOLDIR = V + "/tools"
SHA = {"kregroup.py": "a1f3b5eff9209767bc0e5817572a0b7722c95fe579302041d7fc7473cee9092b", "waysc12.c": "dc75df77c983ed18bab86ddb49ea173b85915a55a943d733a7a85c5a5c627d8c"}
WAYSC_SHA_FILE = TOOLDIR + "/bin/waysc12.sha256"
FIRST_SHA = "1c982c469c6e936c584742b24c47038dc5967a0808c71272d11449e387750291"          # the checksum of cab12c.py whose _stage_b is the first count in count_both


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


def _ctx(tag):
    if tag.startswith("m11r:"):
        return V + "/m11r/" + tag[5:]
    if ":" in tag or "/" in tag:
        raise RuntimeError("bad tag %r" % tag)
    return RR + "/" + tag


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


def _first_module():
    """cab12c.py from the volume (checked), loaded as a plain module: its Modal decorators are replaced by do-nothing stand-ins, its
    volume object by this app's, and its programs by the static kcount (checked against its own list of source checksums)."""
    import importlib.util, os, shutil, sys, types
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
    # the file's own line "import modal" is read as "import the stand-in"; the real modal of this container is left alone
    text = text.replace("\nimport modal\n", "\nimport cab12c_modal_standin as modal\n")
    m = types.ModuleType("cab12c_first")
    m.__file__ = src
    exec(compile(text, src, "exec"), m.__dict__)
    bdir = "/tmp/cbin2"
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
    return m


def _module():
    import importlib.util, os, shutil, stat
    src = TOOLDIR + "/kregroup.py"
    if _sha(src) != SHA["kregroup.py"]:
        raise RuntimeError("kregroup.py has the wrong checksum")
    spec = importlib.util.spec_from_file_location("kregroup", src)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    b = "/tmp/waysc12"
    if not os.path.exists(b):
        shutil.copyfile(TOOLDIR + "/bin/waysc12", b + ".tmp")
        words = open(WAYSC_SHA_FILE).read().split()        # "<sha of the binary>  waysc12  <sha of its source>  waysc12.c"
        if len(words) < 4 or words[2] != SHA["waysc12.c"]:
            raise RuntimeError("the waysc12 binary was not built from the expected source")
        if _sha(b + ".tmp") != words[0]:
            raise RuntimeError("the waysc12 binary has the wrong checksum")
        os.chmod(b + ".tmp", 0o755)
        os.replace(b + ".tmp", b)
    return m, b


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=12288, timeout=86400, retries=3, max_containers=400, scaledown_window=10, restrict_modal_access=True)
def recount(spec):
    """spec = [tag, range], [tag, range, 1] (1: compare with a first count that was itself partial; tests only) or
    [tag, range, 0 or 1, name] (compare with the first count kept in the folder b<name>; the result goes to b2<name>)."""
    return _recount(spec)


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=8192, timeout=86400, retries=3, max_containers=800, scaledown_window=10, restrict_modal_access=True)
def count_both(spec):
    """Both counts of one range from one local copy of its files; spec as for recount.  Returns [first count's answer, second's]."""
    import shutil
    first = _first_module()
    share = {}
    try:
        r1 = first._stage_b(spec, share)
        if r1[1] not in ("done", "already"):
            return [r1, None]
        r2 = _recount(spec, share if share.get("files") else None)
    finally:
        if share.get("dir"):
            shutil.rmtree(share["dir"], ignore_errors=True)
    return [r1, r2]


def _recount(spec, local=None):
    """The second count of one range.  `local`: the description of a local copy of the range's files left by the first count
    (dir, units, files); without it the files are copied here."""
    import os, time, shutil
    from concurrent.futures import ThreadPoolExecutor
    tag, j = spec[0], int(spec[1])
    partial = len(spec) > 2 and bool(spec[2])
    variant = str(spec[3]) if len(spec) > 3 else ""
    if not all(ch.isalnum() for ch in variant):
        raise RuntimeError("bad folder name")
    try:
        vol.reload()
    except Exception:
        pass
    d = _ctx(tag)
    out = "%s/b2%s/%04d.json" % (d, variant, j)
    first = _load("%s/b%s/%04d.json" % (d, variant, j))
    if first is None or first.get("j") != j or (first.get("partial") and not partial):
        return [j, "first count not there"]
    old = _load(out)
    if old is not None and old.get("j") == j and old.get("first_t_end") == first.get("t_end"):
        return [j, "already", old["same"]]
    K, waysc = _module()
    units = _load(d + "/units.json")["units"]
    with ThreadPoolExecutor(64) as ex:
        MK = list(ex.map(lambda u: _load("%s/a/u%05d.json" % (d, u)), range(len(units))))
    expect = {}
    for u, m in enumerate(MK):
        if m is not None and m.get("files") == units[u] and m.get("cuts_sha256") == first["cuts_sha256"] and str(j) in m["out"]:
            expect[u] = m["out"][str(j)]
    us = sorted(expect)
    t0 = time.time()
    loc = "/tmp/r_%s_%04d" % (tag.replace(":", "_"), j)
    shutil.rmtree(loc, ignore_errors=True)
    os.makedirs(loc)

    def fetch(u):
        with open("%s/bkt/%04d/u%05d.bin" % (d, j, u), "rb", buffering=0) as f, open("%s/u%05d.bin" % (loc, u), "wb", buffering=0) as g:
            while True:
                b = f.read(64 << 20)
                if not b:
                    break
                g.write(b)

    if local is not None:
        if list(local["units"]) != us or len(local["files"]) != len(us):
            raise RuntimeError("range %d: the local copy holds other units than the markers name" % j)
        files = list(local["files"])
        for u, p in zip(us, files):
            if os.path.getsize(p) != 24 * expect[u][0]:
                raise RuntimeError("range %d: the local file of unit %d has the wrong size" % (j, u))
    else:
        with ThreadPoolExecutor(16) as ex:
            list(ex.map(fetch, us))
        files = ["%s/u%05d.bin" % (loc, u) for u in us]
    t_copy = time.time() - t0
    res = K.regroup(files, loc + "/w", waysc, first.get("wmin", 9))
    diff = []
    for u, g in zip(us, res["fp_files"]):
        if g != expect[u]:
            diff.append("file of unit %d has fingerprint %s here, its marker says %s" % (u, g, expect[u]))
    if len(us) != first["units"]:
        diff.append("%d files here, the first count read %d" % (len(us), first["units"]))
    diff += K.compare(res, first)
    shutil.rmtree(loc, ignore_errors=True)
    keep = {k: res[k] for k in ("records_in", "unique_records", "repeats", "numbers", "candidates", "candidates_tau3", "bad_records", "not_complete_candidates",
                                "more_than_12_seen", "fp", "pairs_per_number", "seen_ways_per_number", "ways_all", "ways_tau3", "digest_all", "digest_tau3",
                                "max_seen_ways", "slices")}
    keep.update({"j": j, "same": not diff, "diff": diff[:50], "top": res["top"], "big": res["big"][:1000], "big_count": len(res["big"]), "units": len(us),
                 "kregroup_sha256": SHA["kregroup.py"], "waysc12_c_sha256": SHA["waysc12.c"],
                 "first_t_end": first.get("t_end"), "copy_s": round(t_copy, 1), "seconds": round(time.time() - t0, 1), "t_end": round(time.time(), 1),
                 "shared_local_copy": local is not None})
    _save(out, keep)
    vol.commit()
    return [j, "done", keep["same"], keep["candidates"], keep["seconds"]]


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def total2(tag, variant=""):
    import time, struct
    from concurrent.futures import ThreadPoolExecutor
    try:
        vol.reload()
    except Exception:
        pass
    d = _ctx(tag)
    nb = len(open(d + "/cuts.bin", "rb").read()) // 16 + 1
    with ThreadPoolExecutor(64) as ex:
        B = list(ex.map(lambda j: _load("%s/b2%s/%04d.json" % (d, variant, j)), range(nb)))
    M = (1 << 64) - 1
    out = {"tag": tag, "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), "ranges": nb, "ranges_done": sum(1 for b in B if b),
           "ranges_same": sum(1 for b in B if b and b["same"]), "differences": [[b["j"], b["diff"][:3]] for b in B if b and not b["same"]][:20]}
    T = {}
    H = {}
    fp = [0, 0, 0, 0]
    dig, dig3 = [0, 0, 0], [0, 0, 0]
    top = []
    for b in B:
        if not b:
            continue
        for k in ("records_in", "unique_records", "repeats", "numbers", "candidates", "candidates_tau3", "bad_records", "not_complete_candidates", "more_than_12_seen", "big_count"):
            T[k] = T.get(k, 0) + b[k]
        for name in ("pairs_per_number", "seen_ways_per_number", "ways_all", "ways_tau3"):
            g = H.setdefault(name, {})
            for k, v in b[name].items():
                g[k] = g.get(k, 0) + v
        fp = [fp[0] + b["fp"][0], (fp[1] + b["fp"][1]) & M, (fp[2] + b["fp"][2]) & M, fp[3] ^ b["fp"][3]]
        for D, key in ((dig, "digest_all"), (dig3, "digest_tau3")):
            D[0] = (D[0] + b[key][0]) & M
            D[1] = (D[1] + b[key][1]) & M
            D[2] ^= b[key][2]
        top += b["top"]
    for name in H:
        H[name] = {k: H[name][k] for k in sorted(H[name], key=int)}
    top.sort(key=lambda s: (-int(s.split()[1]), int(s.split()[0])))
    out.update(T)
    out.update({"fp": fp, "digest_all": dig, "digest_tau3": dig3, "hist": H, "max_seen_ways": max([b["max_seen_ways"] for b in B if b] or [0]),
                "with_9_or_more_ways": len(top), "complete": out["ranges_done"] == nb, "all_same": out["ranges_same"] == nb})
    _save(d + "/total2%s.json" % variant, dict(out, top=top[:400]))
    vol.commit()
    return dict(out, top_first=top[:12])
