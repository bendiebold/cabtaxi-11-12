"""cab12e.py : shorter lists cut out of the list of every counted number with four or more ways (app cab12e).
Run AFTER cab12d (dataset, verify, total_ds); it reads only the files cab12d wrote and changes none of them.

  lists5([tag, j])        one range: reads <tag>/ds4/JJJJ.txt.gz (its checksum, its text's checksum and its lines by number of ways
                          must be those of its marker) and writes
                              <tag>/ds5/JJJJ.txt.gz    the lines with 5 or more ways
                              <tag>/ds5p/JJJJ.txt.gz   of those, the lines with g = 1 (not a smaller number scaled by a cube)
                          with a marker <tag>/ds5/JJJJ.json (counts by number of ways, checksums).  The primitive counts must be
                          those cab12d counted.
  join5(tag, which, name) which = "ds5" or "ds5p": the range files in order, one after another, as one file
                          <tag>/lists/<name> (a gzip file of several members: zcat and Python's gzip read it as one text);
                          every range file is checked against its marker first, and the joined file is read back once:
                          lines, lines by number of ways, increasing numbers.  Info in <tag>/lists/<name>.json.

Line format (as in ds4): n ways g tau seen pairs x1 y1 x2 y2 ...
Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12e")
image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy==2.1.3")      # the image of cab12c2 / cab12d, already built
vol = modal.Volume.from_name("cab12")
V = "/v"
VOLS = {V: vol}
SRC = "ds4"
KMIN = 5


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
        t = tag[5:]
        base = V + "/m11r/"
    else:
        t = tag
        base = V + "/s12/"
    if not t or not all(ch.isalnum() or ch == "_" for ch in t):
        raise RuntimeError("bad tag %r" % tag)
    return base + t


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


def _put_sync(src, dst):
    """Copy a file to the volume: data to disk first, then the name."""
    import os, shutil, uuid
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    tmp = "%s.tmp%s" % (dst, uuid.uuid4().hex[:10])
    with open(src, "rb") as f, open(tmp, "wb") as g:
        shutil.copyfileobj(f, g, 1 << 24)
        g.flush()
        os.fsync(g.fileno())
    os.replace(tmp, dst)


def _reload():
    try:
        vol.reload()
    except Exception:
        pass


def filter_file(path_in, out5, out5p, kmin=KMIN):
    """One range file -> the lines with kmin or more ways (out5) and, of those, the primitive ones (out5p).
    Returns counts and checksums; the input's own text checksum and lines by ways are returned for the comparison with its marker."""
    import gzip, hashlib
    h_in, h5, h5p = hashlib.sha256(), hashlib.sha256(), hashlib.sha256()
    by_all, by5, by5p, prim_all = {}, {}, {}, {}
    nb_in = nb5 = nb5p = 0
    last = -1
    with gzip.open(path_in, "rb") as f, gzip.open(out5, "wb", compresslevel=6) as g5, gzip.open(out5p, "wb", compresslevel=6) as g5p:
        for ln in f:
            h_in.update(ln)
            nb_in += len(ln)
            w = ln.split(None, 3)
            n, k, g = int(w[0]), int(w[1]), int(w[2])
            if n <= last or g < 1:
                raise RuntimeError("a line out of order or of the wrong shape: %r" % ln[:60])
            last = n
            ks = str(k)
            by_all[ks] = by_all.get(ks, 0) + 1
            if g == 1:
                prim_all[ks] = prim_all.get(ks, 0) + 1
            if k >= kmin:
                g5.write(ln)
                h5.update(ln)
                nb5 += len(ln)
                by5[ks] = by5.get(ks, 0) + 1
                if g == 1:
                    g5p.write(ln)
                    h5p.update(ln)
                    nb5p += len(ln)
                    by5p[ks] = by5p.get(ks, 0) + 1
    return {"text_sha256_in": h_in.hexdigest(), "text_bytes_in": nb_in, "by_all": by_all, "prim_all": prim_all,
            "by5": by5, "by5p": by5p, "lines5": sum(by5.values()), "lines5p": sum(by5p.values()),
            "text5_sha256": h5.hexdigest(), "text5_bytes": nb5, "text5p_sha256": h5p.hexdigest(), "text5p_bytes": nb5p}


def read_back(path, kmin=KMIN, primitive=False):
    """A joined (or single) list file read once: lines, lines by number of ways, checksum and size of its text; the numbers must
    increase, every line must have kmin or more ways (and g = 1 if primitive)."""
    import gzip, hashlib
    h = hashlib.sha256()
    by = {}
    nb = 0
    last = -1
    first = None
    with gzip.open(path, "rb") as f:
        for ln in f:
            h.update(ln)
            nb += len(ln)
            w = ln.split(None, 3)
            n, k, g = int(w[0]), int(w[1]), int(w[2])
            if n <= last or k < kmin or (primitive and g != 1):
                raise RuntimeError("a line out of order or not of this list: %r" % ln[:60])
            if first is None:
                first = n
            last = n
            by[str(k)] = by.get(str(k), 0) + 1
    return {"lines": sum(by.values()), "by_ways": dict(sorted(by.items(), key=lambda kv: int(kv[0]))), "text_sha256": h.hexdigest(), "text_bytes": nb,
            "first": str(first) if first is not None else None, "last": str(last) if last >= 0 else None}


def _ranges(d):
    import os
    return os.path.getsize(d + "/cuts.bin") // 16 + 1


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=7200, retries=2, max_containers=200, scaledown_window=10, restrict_modal_access=True)
def lists5(spec):
    """spec = [tag, range] or [tag, range, 1] (1: again, even if the marker is there)."""
    import os, shutil, time
    tag, j = spec[0], int(spec[1])
    force = len(spec) > 2 and bool(spec[2])
    _reload()
    d = _dir(tag)
    if not (0 <= j < _ranges(d)):
        raise RuntimeError("no range %d" % j)
    src = "%s/%s/%04d.txt.gz" % (d, SRC, j)
    mk = _load("%s/%s/%04d.json" % (d, SRC, j))
    if mk is None or mk.get("j") != j:
        return [j, "no marker of the 4+ list"]
    out = "%s/ds5/%04d.json" % (d, j)
    old = _load(out)
    if old is not None and old.get("j") == j and old.get("source_gz_sha256") == mk["gz_sha256"] and not force:
        return [j, "already", old["lines5"], old["lines5p"]]
    t0 = time.time()
    loc = "/tmp/e_%s_%d" % (tag.replace(":", "_"), j)
    shutil.rmtree(loc, ignore_errors=True)
    os.makedirs(loc)
    try:
        shutil.copyfile(src, loc + "/in.txt.gz")
        if _sha(loc + "/in.txt.gz") != mk["gz_sha256"]:
            raise RuntimeError("range %d: the 4+ file has another checksum than its marker" % j)
        r = filter_file(loc + "/in.txt.gz", loc + "/5.txt.gz", loc + "/5p.txt.gz")
        if r["text_sha256_in"] != mk["text_sha256"] or r["text_bytes_in"] != mk["text_bytes"] or r["by_all"] != mk["by_ways"]:
            raise RuntimeError("range %d: the text of the 4+ file is not that of its marker" % j)
        if r["prim_all"] != mk["primitive_by_ways"]:
            raise RuntimeError("range %d: primitive lines %s, the marker says %s" % (j, r["prim_all"], mk["primitive_by_ways"]))
        if r["by5"] != {k: v for k, v in mk["by_ways"].items() if int(k) >= KMIN} or r["by5p"] != {k: v for k, v in mk["primitive_by_ways"].items() if int(k) >= KMIN}:
            raise RuntimeError("range %d: the short lists do not have the marker's counts" % j)
        res = {"j": j, "kmin": KMIN, "source_gz_sha256": mk["gz_sha256"], "range": mk.get("range"), "lines5": r["lines5"], "lines5p": r["lines5p"],
               "by5": r["by5"], "by5p": r["by5p"], "text5_sha256": r["text5_sha256"], "text5_bytes": r["text5_bytes"],
               "text5p_sha256": r["text5p_sha256"], "text5p_bytes": r["text5p_bytes"],
               "gz5_sha256": _sha(loc + "/5.txt.gz"), "gz5_bytes": os.path.getsize(loc + "/5.txt.gz"),
               "gz5p_sha256": _sha(loc + "/5p.txt.gz"), "gz5p_bytes": os.path.getsize(loc + "/5p.txt.gz")}
        _put_sync(loc + "/5.txt.gz", "%s/ds5/%04d.txt.gz" % (d, j))
        _put_sync(loc + "/5p.txt.gz", "%s/ds5p/%04d.txt.gz" % (d, j))
        vol.commit()
        res["seconds"] = round(time.time() - t0, 1)
        res["t_end"] = round(time.time(), 1)
        _save(out, res)
        vol.commit()
        return [j, "done", res["lines5"], res["lines5p"], res["seconds"]]
    finally:
        shutil.rmtree(loc, ignore_errors=True)


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=14400, restrict_modal_access=True)
def join5(tag, which, name):
    """which = "ds5" (5 or more ways) or "ds5p" (5 or more ways, primitive).  name = the file name under <tag>/lists/."""
    import hashlib, os, shutil, time
    if which not in ("ds5", "ds5p"):
        raise RuntimeError("which must be ds5 or ds5p")
    if not name.endswith(".txt.gz") or not all(ch.isalnum() or ch in "._-" for ch in name):
        raise RuntimeError("bad file name")
    _reload()
    d = _dir(tag)
    nb = _ranges(d)
    key = "5" if which == "ds5" else "5p"
    MK = [_load("%s/ds5/%04d.json" % (d, j)) for j in range(nb)]
    missing = [j for j in range(nb) if MK[j] is None or MK[j].get("j") != j]
    if missing:
        return {"tag": tag, "which": which, "not_ready": True, "missing": len(missing), "first_missing": missing[:20]}
    t0 = time.time()
    loc = "/tmp/j_%s_%s" % (tag.replace(":", "_"), which)
    shutil.rmtree(loc, ignore_errors=True)
    os.makedirs(loc)
    try:
        h = hashlib.sha256()
        by = {}
        nbytes = 0
        with open(loc + "/" + name, "wb") as g:
            for j in range(nb):
                m = MK[j]
                p = "%s/%s/%04d.txt.gz" % (d, which, j)
                hj = hashlib.sha256()
                with open(p, "rb") as f:
                    while True:
                        b = f.read(1 << 22)
                        if not b:
                            break
                        hj.update(b)
                        h.update(b)
                        g.write(b)
                        nbytes += len(b)
                if hj.hexdigest() != m["gz%s_sha256" % key]:
                    raise RuntimeError("range %d: the %s file has another checksum than its marker" % (j, which))
                for k, v in m["by" + key].items():
                    by[k] = by.get(k, 0) + v
        by = dict(sorted(by.items(), key=lambda kv: int(kv[0])))
        back = read_back(loc + "/" + name, KMIN, which == "ds5p")
        if back["by_ways"] != by:
            raise RuntimeError("the joined file reads back as %s, the markers add up to %s" % (back["by_ways"], by))
        _put_sync(loc + "/" + name, "%s/lists/%s" % (d, name))
        vol.commit()
        res = {"tag": tag, "which": which, "name": name, "kmin": KMIN, "primitive": which == "ds5p", "ranges": nb, "lines": back["lines"], "by_ways": by,
               "gz_bytes": nbytes, "gz_sha256": h.hexdigest(), "text_bytes": back["text_bytes"], "text_sha256": back["text_sha256"],
               "first": back["first"], "last": back["last"], "seconds": round(time.time() - t0, 1), "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())}
        _save("%s/lists/%s.json" % (d, name), res)
        vol.commit()
        return res
    finally:
        shutil.rmtree(loc, ignore_errors=True)
