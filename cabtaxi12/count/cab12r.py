"""cab12r.py : lay out the records of the finished Cabtaxi(11) search like a scan, for a rehearsal of the count (app cab12r).

The Cabtaxi(11) run (volume cabdata, folder m11) kept one file per chunk: a header, then the records grouped by a hash of n.
The count for 12 reads files that are sorted by (n, s1, s2).  prep(u) reads chunks 250u .. 250u+249, sorts each one,
checks that its fingerprint is the one the Cabtaxi(11) run recorded for the chunk, and writes it under /v/m11r in the
layout of the scan (rec/KKK/NNNNNN.bin, st/KKK/NNNNNN.json).  mkplan() writes the list of jobs /v/m11r/plan.bin.
The count driver (cab12c.py) then runs on the tag "m11r:cnt" and must give the published count of 11.
The Cabtaxi(11) files are only read.  Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12r")
image = modal.Image.from_id("im-cmWEX9pRPUdR289PxZV6gt")
vol = modal.Volume.from_name("cab12")
dat = modal.Volume.from_name("cabdata")
VOLS = {"/v": vol, "/d": dat}
SRCDIR = "/v/src3"
RR = "/v/m11r"
NCHUNK = 16279
UNIT = 250
SHA = {"fp.c": "85504bff072eb3a951733e2960cb832659882605fc0444611e56d46cfc33416f",
       "rsort.c": "054549b6c3942e6ade1bd8ad6e7947f2623a331e8b5b959ff0e688306a621d85"}
BIN = "/tmp/rbin"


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
    for name in ("fp", "rsort"):
        out = os.path.join(BIN, name)
        if os.path.exists(out):
            continue
        src = os.path.join(SRCDIR, name + ".c")
        if _sha(src) != SHA[name + ".c"]:
            raise RuntimeError("source %s.c has the wrong checksum" % name)
        r = subprocess.run(["gcc", "-O2", "-o", out + ".tmp%d" % os.getpid(), src], capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError("compile of %s failed: %s" % (name, r.stderr[-400:]))
        os.replace(out + ".tmp%d" % os.getpid(), out)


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


def _put(src, dst):
    import os, shutil, uuid
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    tmp = "%s.tmp%s" % (dst, uuid.uuid4().hex[:10])
    with open(src, "rb") as f, open(tmp, "wb") as g:
        shutil.copyfileobj(f, g, 1 << 22)
        g.flush()
        os.fsync(g.fileno())
    os.replace(tmp, dst)


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=1024, timeout=600, restrict_modal_access=True)
def mkplan():
    """The list of jobs of the rehearsal: job i is chunk i of the Cabtaxi(11) run; its rectangle is a made-up (i+1, i+1, 1, 1)."""
    import struct, os
    b = b"".join(struct.pack("<5q", i + 1, i + 1, 1, 1, 1) for i in range(NCHUNK))
    os.makedirs(RR, exist_ok=True)
    tmp = RR + "/plan.bin.tmp"
    with open(tmp, "wb") as f:
        f.write(b)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, RR + "/plan.bin")
    vol.commit()
    return {"jobs": NCHUNK, "bytes": len(b)}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=4096, timeout=14400, retries=2, max_containers=80, scaledown_window=10, restrict_modal_access=True)
def prep(u):
    u = int(u)
    return _prep(u, u * UNIT, min(NCHUNK, (u + 1) * UNIT))


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=4096, timeout=14400, retries=2, max_containers=80, scaledown_window=10, restrict_modal_access=True)
def prep_range(spec):
    """spec = [lo, hi]: the chunks lo .. hi-1 (to share a heavy unit among several containers; never give two calls the same chunk)."""
    lo, hi = int(spec[0]), min(NCHUNK, int(spec[1]))
    return _prep(-1, lo, hi)


def _prep(u, lo, hi):
    import os, struct, subprocess, time
    try:
        vol.reload()
    except Exception:
        pass
    _tools()
    done = recs = 0
    t0 = time.time()
    for i in range(lo, hi):
        k = i // 1000
        stp = "%s/st/%03d/%06d.json" % (RR, k, i)
        old = _load(stp)
        if old is not None and old.get("i") == i:
            done += 1
            recs += old["records"]
            continue
        man = _load("/d/m11/done/%03d/c_%06d.json" % (k, i))
        if man is None or man.get("rc") != 0 or man.get("idx") != i:
            raise RuntimeError("chunk %d of the Cabtaxi(11) run has no good status" % i)
        src = "/d/m11/shuf/%03d/c_%06d.bin" % (k, i)
        loc = "/tmp/c_%06d.bin" % i
        with open(src, "rb") as f:
            magic, nb, zero, idx, nrec = struct.unpack("<8sIIQQ", f.read(32))
            if magic != b"CABSHUF1" or idx != i or 24 * nrec != man["bytes"]:
                raise RuntimeError("chunk %d: bad header" % i)
            f.seek(32 + 8 * (nb + 1))
            with open(loc, "wb") as g:
                left = 24 * nrec
                while left:
                    b = f.read(min(left, 1 << 22))
                    if not b:
                        raise RuntimeError("chunk %d: short file" % i)
                    g.write(b)
                    left -= len(b)
            if f.read(1):
                raise RuntimeError("chunk %d: longer than its header says" % i)
        srt = loc + ".sorted"
        q = subprocess.run([os.path.join(BIN, "rsort"), loc, srt], capture_output=True, text=True)
        if q.returncode:
            raise RuntimeError("rsort rc %d on chunk %d: %s" % (q.returncode, i, q.stderr[-200:]))
        w = q.stdout.split()
        if int(w[1]) != nrec or int(w[3]) != nrec:
            raise RuntimeError("chunk %d: %s records in, %s out, header says %d" % (i, w[1], w[3], nrec))
        os.remove(loc)
        w = subprocess.run([os.path.join(BIN, "fp"), srt], capture_output=True, text=True, check=True).stdout.split()
        f = {"n": int(w[1]), "s1": int(w[3]), "s2": int(w[5]), "x": int(w[7])}
        mf = man["fp"]
        if [f["n"], f["s1"], f["s2"], f["x"]] != [mf["n"], mf["s1"], mf["s2"], mf["x"]]:
            raise RuntimeError("chunk %d: fingerprint differs from the one the Cabtaxi(11) run recorded" % i)
        if nrec:
            _put(srt, "%s/rec/%03d/%06d.bin" % (RR, k, i))
        os.remove(srt)
        _save(stp, {"i": i, "p": -1, "job": [i + 1, i + 1, 1, 1], "parts": 1, "records": nrec, "fp": f, "files": 1 if nrec else 0, "from": "m11 chunk %d" % i})
        done += 1
        recs += nrec
        if done % 25 == 0:
            vol.commit()
    vol.commit()
    return [u, done, recs, round(time.time() - t0, 1)]
