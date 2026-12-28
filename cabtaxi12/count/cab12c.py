"""cab12c.py : the count that follows the row scan of the Cabtaxi(12) search (app cab12c).

Every record file of the scan is sorted by (n, s1, s2), so the count is done by merging, never by sorting:

  make_cuts(tag, nb)     cut points that divide the numbers n into nb ranges of about equal record count (from a sample)
  plan_units(tag)        the list of all record files and the units: runs of consecutive files holding about 1e9 records
  stage_a([tag, u])      one unit: its record files (whole jobs, and the merged files of split rows) are merged and cut into the
                         ranges: cnt/bkt/JJJJ/uUUUUU.bin.  Every input must have the fingerprint of its status; a marker file
                         keeps the fingerprint of every output.  The input files are copied to the container's own disk
                         first (the volume reads whole files fast and many files in turn slowly); the outputs are written
                         one after another straight to the volume, saved all at once, and only then given their names.
  stage_b([tag, j])      one range: its files from all units are merged, grouped by n, cover numbers found, and the ways of every
                         candidate (cover number >= 2) counted exactly (kcount.c).  Every input must have the fingerprint of its
                         marker.  Result: cnt/b/JJJJ.json.
  total(tag)             adds up the ranges and compares the record count and fingerprint with the scan's own totals.
Everything is kept under /v/s12/<tag>/ (tag "cnt" for the real count; other tags are tests).  The scan's files are only read.
Small files are written with fsync before they get their name, and no file is trusted because it exists.
Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12c")
image = modal.Image.from_id("im-cmWEX9pRPUdR289PxZV6gt")
vol = modal.Volume.from_name("cab12")
V = "/v"
VOLS = {V: vol}
RUN = "s12"
PLAN = "plan12_v3.bin"
SRCDIR = V + "/src3"
TOOLDIR = V + "/tools"
RR = V + "/" + RUN
LOCAL_MAX = 160 << 30                    # a unit with more input than this is read where it is (a single huge job)
# A tag "name" belongs to the scan itself (run folder /v/s12, the plan of the scan).  A tag "m11r:name" belongs to the rehearsal:
# the records of the finished Cabtaxi(11) search laid out like a scan under /v/m11r, with its own list of jobs /v/m11r/plan.bin.
MERGE_PER_FILE = 1 << 28
N12 = 1796086752557922708257372544
SHA = {
    "fp.c": "85504bff072eb3a951733e2960cb832659882605fc0444611e56d46cfc33416f",
    "ksplit.c": "92ba450be4d7be2bcfc307e6f52f9acb80706c8e9781782e3b55110e7bba6bf6",
    "kcount.c": "9121beefd2a59bbb42cf2c2aaa1987b630eb6ec39480e38c8d84c7b8632d17c7",
    "waysc12.c": "dc75df77c983ed18bab86ddb49ea173b85915a55a943d733a7a85c5a5c627d8c",
    PLAN: "6bbfac2b4755fd5543c864f29e025ae4811ab076dfc41b12b4da41bef843857e",
}
WHERE = {"fp.c": SRCDIR, "ksplit.c": TOOLDIR, "kcount.c": TOOLDIR}
FLAGS = {"fp": ["-O3"], "ksplit": ["-O2"], "kcount": ["-O2"]}
M64 = (1 << 64) - 1
BIN = "/tmp/cbin"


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
            raise RuntimeError("the plan of the scan has the wrong checksum")
        open(mark, "w").write("ok")


def _ctx(tag):
    """(run folder, plan file, folder of this tag) for a tag."""
    if tag.startswith("m11r:"):
        rr = V + "/m11r"
        return rr, rr + "/plan.bin", rr + "/" + tag[5:]
    if ":" in tag or "/" in tag:
        raise RuntimeError("bad tag %r" % tag)
    return RR, SRCDIR + "/" + PLAN, RR + "/" + tag


def _plan(tag):
    import struct
    b = open(_ctx(tag)[1], "rb").read()
    return [struct.unpack_from("<5q", b, 40 * i) for i in range(len(b) // 40)]


def _st_path(rr, i):
    return "%s/st/%03d/%06d.json" % (rr, i // 1000, i)


def _rec_files(rr, i, row, st):
    """The record files of a finished job, in order of n."""
    k = i // 1000
    if row[4] < 2:
        return ["%s/rec/%03d/%06d.bin" % (rr, k, i)] if st["records"] else []
    return ["%s/rec/%03d/%06d.%03d.bin" % (rr, k, i, j) for j in range(st.get("files", 0))]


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


def _save_bytes(path, b):
    import os, uuid
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = "%s.tmp%s" % (path, uuid.uuid4().hex[:10])
    with open(tmp, "wb") as f:
        f.write(b)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def _reload():
    try:
        vol.reload()
    except Exception:
        pass


def _status(rr, i, row):
    """The status of job i when it parses and names the job of the plan, else None."""
    st = _load(_st_path(rr, i))
    if st is None or st.get("i") != i or st.get("p") != -1 or st.get("job") != list(row[:4]) or "fp" not in st or "records" not in st:
        return None
    return st


def _cuts(tag):
    """(list of cut points, sha256 of cuts.bin)."""
    import struct
    p = _ctx(tag)[2] + "/cuts.bin"
    b = open(p, "rb").read()
    c = [struct.unpack_from("<QQ", b, 16 * i) for i in range(len(b) // 16)]
    return [lo | (hi << 64) for lo, hi in c], _sha(p)


def _add(a, f):
    a[0] += f[0]
    a[1] = (a[1] + f[1]) & M64
    a[2] = (a[2] + f[2]) & M64
    a[3] ^= f[3]


@app.function(image=image, volumes=VOLS, cpu=4.0, memory=8192, timeout=7200, restrict_modal_access=True)
def make_cuts(tag, nb=1024, njobs=20000, per=64, seed=12):
    """Cut points from a sample.  Every split row that is merged gives 2*per evenly spaced records; `njobs` random whole jobs give
    `per` each (those that are done).  A sampled record of a job with n records stands for n / (its samples) records, and a whole
    job also stands for the whole jobs that were not drawn.  The cut points only balance the ranges: any increasing list is valid."""
    import os, random, struct, time, hashlib
    from concurrent.futures import ThreadPoolExecutor
    _reload()
    rr, _, d = _ctx(tag)
    rows = _plan(tag)
    rng = random.Random(seed)
    split = [i for i, r in enumerate(rows) if r[4] > 1]
    whole = [i for i, r in enumerate(rows) if r[4] < 2]
    ids = sorted(rng.sample(whole, min(njobs, len(whole))))

    def one(arg):
        i, kmax = arg
        st = _status(rr, i, rows[i])
        if st is None or not st["records"]:
            return (i, 0 if st is not None else -1, [])
        n = st["records"]
        files = _rec_files(rr, i, rows[i], st)
        out = []
        kk = min(kmax, n)
        for q in range(kk):
            idx = int((q + 0.5) * n / kk)
            fj, off = (idx // MERGE_PER_FILE, idx % MERGE_PER_FILE) if rows[i][4] > 1 else (0, idx)
            with open(files[fj], "rb") as f:
                f.seek(24 * off)
                lo, hi, s1, s2 = struct.unpack("<QQII", f.read(24))
            out.append((lo | (hi << 64), n / kk))
        return (i, n, out)

    t0 = time.time()
    with ThreadPoolExecutor(64) as ex:
        RW = list(ex.map(one, [(i, per) for i in ids]))
        RS = list(ex.map(one, [(i, 2 * per) for i in split]))
    done_w = sum(1 for r in RW if r[1] >= 0)
    scale = len(whole) / max(1, done_w)
    S = sorted([(n, w * scale) for r in RW for n, w in r[2]] + [x for r in RS for x in r[2]])
    if len(S) < 10 * nb:
        raise RuntimeError("only %d sampled records for %d ranges" % (len(S), nb))
    tot = sum(w for _, w in S)
    cuts, acc, j = [], 0.0, 1
    for n, w in S:
        acc += w
        while j < nb and acc >= tot * j / nb:
            c = n if (not cuts or n > cuts[-1]) else cuts[-1] + 1
            cuts.append(c)
            j += 1
    while len(cuts) < nb - 1:
        cuts.append(cuts[-1] + 1)
    assert len(cuts) == nb - 1 and all(cuts[i] < cuts[i + 1] for i in range(len(cuts) - 1)) and cuts[0] > 0
    b = b"".join(struct.pack("<QQ", c & M64, c >> 64) for c in cuts)
    if os.path.exists(d + "/cuts.bin"):
        raise RuntimeError("cuts.bin is already there for tag %s" % tag)
    _save_bytes(d + "/cuts.bin", b)
    info = {"tag": tag, "nb": nb, "whole_jobs_drawn": len(ids), "of_them_done": done_w, "split_rows": len(split), "of_them_merged": sum(1 for r in RS if r[1] >= 0),
            "sample_records": len(S), "records_stood_for": round(tot), "rows_share": round(sum(w for r in RS for _, w in r[2]) / tot, 4), "seed": seed, "per": per,
            "sha256": hashlib.sha256(b).hexdigest(), "first": str(cuts[0]), "median": str(cuts[len(cuts) // 2]), "last": str(cuts[-1]),
            "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), "seconds": round(time.time() - t0, 1)}
    _save(d + "/cuts.json", dict(info, cuts=[str(c) for c in cuts]))
    for jj in range(nb):
        os.makedirs("%s/bkt/%04d" % (d, jj), exist_ok=True)
    vol.commit()
    return info


def _write_cuts(tag, d, cuts, info):
    """Keeps the cut points (strictly increasing, the first above 0) as cuts.bin and cuts.json and makes the range folders."""
    import os, struct, hashlib
    nb = len(cuts) + 1
    assert all(cuts[i] < cuts[i + 1] for i in range(len(cuts) - 1)) and cuts[0] > 0
    b = b"".join(struct.pack("<QQ", c & M64, c >> 64) for c in cuts)
    if os.path.exists(d + "/cuts.bin"):
        raise RuntimeError("cuts.bin is already there for tag %s" % tag)
    _save_bytes(d + "/cuts.bin", b)
    info = dict(info, tag=tag, nb=nb, sha256=hashlib.sha256(b).hexdigest(), first=str(cuts[0]), median=str(cuts[len(cuts) // 2]), last=str(cuts[-1]))
    _save(d + "/cuts.json", dict(info, cuts=[str(c) for c in cuts]))
    for jj in range(nb):
        os.makedirs("%s/bkt/%04d" % (d, jj), exist_ok=True)
    vol.commit()
    return info


@app.function(image=image, volumes=VOLS, cpu=8.0, memory=8192, timeout=7200, restrict_modal_access=True)
def make_cuts_even(tag, nb=1024, ns=100000, seed=12):
    """Cut points from an even sample of ALL records: the file list of the plan (units.json, so plan_units comes first) is walked
    with a fixed step of total/ns records from a random start, and the record at every stop is read.  The cut points are the
    quantiles of the sampled numbers.  They only balance the ranges: any increasing list is valid.  A sampled record with
    n = 0 (a file whose data never arrived) stops the run."""
    import os, random, struct, time
    from concurrent.futures import ThreadPoolExecutor
    _reload()
    rr, _, d = _ctx(tag)
    if os.path.exists(d + "/cuts.bin"):
        raise RuntimeError("cuts.bin is already there for tag %s" % tag)
    rows = _plan(tag)
    files = _unitfile(tag)["files"]
    stops, total = _stops(files, ns, seed)
    if total < 10 * nb or ns < 10 * nb:
        raise RuntimeError("too few records or samples for %d ranges" % nb)
    t0 = time.time()
    with ThreadPoolExecutor(128) as ex:
        S = sorted(ex.map(lambda x: _read_n(rr, rows, x), stops))
    return _write_cuts(tag, d, _quantile_cuts(S, nb), {"method": "even", "sample_records": len(S), "records": total, "files": len(files), "seed": seed,
                                                        "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), "seconds": round(time.time() - t0, 1)})


def _stops(files, ns, seed):
    """The even walk through the file list: a stop every total/ns records, from a random start.  Returns [(job, file, record)], total."""
    import random
    total = sum(f[2] for f in files)
    step = total / ns
    start = random.Random(seed).random() * step
    stops, cum, k = [], 0, 0
    for job, fno, r in files:
        while start + k * step < cum + r:
            stops.append((job, fno, int(start + k * step - cum)))
            k += 1
        cum += r
    return stops, total


def _read_n(rr, rows, x):
    import struct
    job, fno, off = x
    with open(_file_path(rr, rows, job, fno), "rb", buffering=0) as f:
        f.seek(24 * off)
        b = f.read(24)
    if len(b) != 24:
        raise RuntimeError("job %d file %d: no record at %d" % (job, fno, off))
    lo, hi, s1, s2 = struct.unpack("<QQII", b)
    if lo == 0 and hi == 0:
        raise RuntimeError("job %d file %d: the record at %d has n = 0" % (job, fno, off))
    return lo | (hi << 64)


def _quantile_cuts(S, nb):
    cuts = []
    for j in range(1, nb):
        n = S[len(S) * j // nb]
        cuts.append(n if (not cuts or n > cuts[-1]) else cuts[-1] + 1)
    return cuts


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, retries=2, max_containers=150, scaledown_window=10, restrict_modal_access=True)
def sample_part(spec):
    """spec = [tag, ns, seed, p, parts]: one share of the even sample (make_cuts_even's stops number p, p + parts, p + 2 parts, ...),
    read by this container and kept in <tag>/samp/.  Many containers do the sampling in a minute; finish_cuts puts it together."""
    import os, time
    from concurrent.futures import ThreadPoolExecutor
    tag, ns, seed, p, parts = spec[0], int(spec[1]), int(spec[2]), int(spec[3]), int(spec[4])
    _reload()
    rr, _, d = _ctx(tag)
    out = "%s/samp/s_%d_%d_%d_%05d.json" % (d, ns, seed, parts, p)
    old = _load(out)
    if old is not None and old.get("p") == p:
        return [p, "already", old["count"]]
    rows = _plan(tag)
    stops, total = _stops(_unitfile(tag)["files"], ns, seed)
    mine = stops[p::parts]
    t0 = time.time()
    with ThreadPoolExecutor(32) as ex:
        S = list(ex.map(lambda x: _read_n(rr, rows, x), mine))
    _save(out, {"p": p, "parts": parts, "ns": ns, "seed": seed, "count": len(S), "stops": len(stops), "records": total, "n": [str(x) for x in S],
                "seconds": round(time.time() - t0, 1)})
    vol.commit()
    return [p, "done", len(S), round(time.time() - t0, 1)]


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=1800, restrict_modal_access=True)
def finish_cuts(tag, nb, ns, seed, parts):
    """Puts the shares of sample_part together and writes the cut points; the same cut points as make_cuts_even(tag, nb, ns, seed)."""
    import os, time
    _reload()
    rr, _, d = _ctx(tag)
    if os.path.exists(d + "/cuts.bin"):
        raise RuntimeError("cuts.bin is already there for tag %s" % tag)
    files = _unitfile(tag)["files"]
    stops, total = _stops(files, ns, seed)
    if total < 10 * nb or ns < 10 * nb:
        raise RuntimeError("too few records or samples for %d ranges" % nb)
    S = []
    secs = []
    for p in range(parts):
        q = _load("%s/samp/s_%d_%d_%d_%05d.json" % (d, ns, seed, parts, p))
        if q is None:
            return {"tag": tag, "not_ready": True, "first_missing_share": p}
        if q["count"] != len(stops[p::parts]) or q["stops"] != len(stops) or q["records"] != total or len(q["n"]) != q["count"]:
            raise RuntimeError("share %d of the sample does not fit the plan" % p)
        S += [int(x) for x in q["n"]]
        secs.append(q["seconds"])
    if len(S) != len(stops):
        raise RuntimeError("the shares hold %d samples, the walk has %d stops" % (len(S), len(stops)))
    S.sort()
    return _write_cuts(tag, d, _quantile_cuts(S, nb), {"method": "even, read by %d containers" % parts, "sample_records": len(S), "records": total, "files": len(files),
                                                        "seed": seed, "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), "slowest_share_s": max(secs)})


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=900, restrict_modal_access=True)
def copy_cuts(src_tag, tag):
    """Takes the cut points of another tag of the same run (any increasing list is valid; they only balance the ranges)."""
    import time
    _reload()
    cuts, csha = _cuts(src_tag)
    d = _ctx(tag)[2]
    info = _write_cuts(tag, d, cuts, {"method": "copied from tag %s" % src_tag, "source_sha256": csha, "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())})
    if info["sha256"] != csha:
        raise RuntimeError("the copied cut points have another checksum")
    return info


def _unitfile(tag):
    u = _load(_ctx(tag)[2] + "/units.json")
    if u is None:
        raise RuntimeError("no units.json for tag %s: run plan_units first" % tag)
    return u


def _file_path(rr, rows, job, fno):
    k = job // 1000
    if rows[job][4] < 2:
        return "%s/rec/%03d/%06d.bin" % (rr, k, job)
    return "%s/rec/%03d/%06d.%03d.bin" % (rr, k, job, fno)


@app.function(image=image, volumes=VOLS, cpu=4.0, memory=8192, timeout=7200, restrict_modal_access=True)
def plan_units(tag, target=1000000000, max_files=2000, allow_missing=False):
    """Lists every record file of the run (job by job; a split row has several) with its number of records, and cuts the list into
    units of about `target` records (at most max_files files).  A split row with many records is spread over several units.
    The fingerprint of every job's status is kept beside the list.  A job without a good status stops the plan, unless
    allow_missing is set (tests): then such jobs are listed as missing and left out.
    Kept in <tag>/units.json; an existing one is not replaced."""
    import os, time
    from concurrent.futures import ThreadPoolExecutor
    _reload()
    rr, _, d = _ctx(tag)
    if os.path.exists(d + "/units.json"):
        raise RuntimeError("units.json is already there for tag %s" % tag)
    rows = _plan(tag)
    n = len(rows)

    def one_strict(i):
        st = _status(rr, i, rows[i])
        if st is None:
            return None
        f = st["fp"]
        if st["records"] != f["n"]:
            raise RuntimeError("job %d: status has %d records and a fingerprint of %d" % (i, st["records"], f["n"]))
        sizes = []
        for p in _rec_files(rr, i, rows[i], st):
            z = os.path.getsize(p)
            if z % 24 or z == 0:
                raise RuntimeError("job %d: %s has %d bytes" % (i, p, z))
            sizes.append(z // 24)
        if sum(sizes) != st["records"]:
            raise RuntimeError("job %d: files hold %d records, the status says %d" % (i, sum(sizes), st["records"]))
        return (sizes, [f["n"], f["s1"], f["s2"], f["x"]])

    def one(i):
        if not allow_missing:
            return one_strict(i)
        try:                                              # tests on a run that is still going: a job that is being written counts as missing
            return one_strict(i)
        except (RuntimeError, OSError):
            return None

    with ThreadPoolExecutor(96) as ex:
        R = list(ex.map(one, range(n)))
    missing = [i for i in range(n) if R[i] is None]
    if missing and not allow_missing:
        return {"tag": tag, "not_ready": True, "missing": len(missing), "first_missing": missing[:20]}
    files, fps = [], {}
    tot = [0, 0, 0, 0]
    for i in range(n):
        if R[i] is None or not R[i][0]:
            continue
        for fno, r in enumerate(R[i][0]):
            files.append([i, fno, r])
        fps[str(i)] = R[i][1]
        _add(tot, R[i][1])
    units = []
    lo, rec = 0, 0
    for k, (job, fno, r) in enumerate(files):
        if k > lo and (rec + r > target or k - lo >= max_files):
            units.append([lo, k])
            lo, rec = k, 0
        rec += r
    if files:
        units.append([lo, len(files)])
    assert not files or (units[0][0] == 0 and units[-1][1] == len(files) and all(units[k][1] == units[k + 1][0] for k in range(len(units) - 1)))
    sizes = [sum(f[2] for f in files[a:b]) for a, b in units]
    out = {"tag": tag, "units": len(units), "jobs": n, "done": n - len(missing), "missing": len(missing), "records": tot[0], "fp": tot, "files": len(files),
           "jobs_with_records": len(fps), "target": target, "max_files": max_files, "largest_unit": max(sizes) if sizes else 0,
           "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())}
    _save(d + "/units.json", {"info": out, "units": units, "files": files, "fp": fps, "missing_jobs": missing})
    vol.commit()
    return out


def _get(src, dst):
    """Copy a file from the volume to local disk with large plain reads."""
    with open(src, "rb", buffering=0) as f, open(dst, "wb", buffering=0) as g:
        while True:
            b = f.read(64 << 20)
            if not b:
                break
            g.write(b)


def _put_sync(src, dst):
    """Copy a file to the volume: data to disk first, then the name."""
    import os, shutil, uuid
    tmp = "%s.tmp%s" % (dst, uuid.uuid4().hex[:10])
    with open(src, "rb") as f, open(tmp, "wb") as g:
        shutil.copyfileobj(f, g, 1 << 24)
        g.flush()
        os.fsync(g.fileno())
    os.replace(tmp, dst)


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=900, restrict_modal_access=True)
def build_static():
    """Compile waysc12.c (the second count's own program) and kcount.c (the first count's) as static binaries and keep them on the
    volume, for an image without a compiler.  Each binary's checksum is kept beside it together with the checksum of its source."""
    import os, subprocess
    _reload()
    out = {"gcc": subprocess.run(["gcc", "--version"], capture_output=True, text=True).stdout.splitlines()[0]}
    os.makedirs(TOOLDIR + "/bin", exist_ok=True)
    for name in ("waysc12", "kcount"):
        src = "%s/%s.c" % (TOOLDIR, name)
        if _sha(src) != SHA[name + ".c"]:
            raise RuntimeError("%s.c has the wrong checksum" % name)
        tmp = "/tmp/" + name
        r = subprocess.run(["gcc", "-O2", "-static", "-o", tmp, src, "-lm"], capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError("compile of %s failed: %s" % (name, r.stderr[-400:]))
        _put_sync(tmp, "%s/bin/%s" % (TOOLDIR, name))
        h = _sha(tmp)
        _save_bytes("%s/bin/%s.sha256" % (TOOLDIR, name), ("%s  %s\n%s  %s.c\n" % (h, name, SHA[name + ".c"], name)).encode())
        out[name] = {"sha256": h, "stored_sha256": _sha("%s/bin/%s" % (TOOLDIR, name)), "bytes": os.path.getsize(tmp)}
    vol.commit()
    return out


def _stage_a(tag, u, force=False):
    import os, subprocess, time, shutil, resource
    from concurrent.futures import ThreadPoolExecutor
    _reload()
    rr, _, d = _ctx(tag)
    mark = "%s/a/u%05d.json" % (d, u)
    cuts, csha = _cuts(tag)
    UF = _unitfile(tag)
    units, files, fps = UF["units"], UF["files"], UF["fp"]
    if not (0 <= u < len(units)):
        raise RuntimeError("no unit %d" % u)
    a, b = units[u]
    old = _load(mark)
    if old is not None and old.get("u") == u and old.get("files") == [a, b] and old.get("cuts_sha256") == csha and not force:
        return [u, "already", old["records_out"]]
    _tools()
    rows = _plan(tag)
    t0 = time.time()
    mine = files[a:b]
    inputs = [_file_path(rr, rows, job, fno) for job, fno, r in mine]
    nbytes = 0
    for p, (job, fno, r) in zip(inputs, mine):
        z = os.path.getsize(p)
        if z != 24 * r:
            raise RuntimeError("unit %d: %s has %d bytes, the plan says %d records" % (u, p, z, r))
        nbytes += z
    name = "u%05d" % u
    local = nbytes <= LOCAL_MAX
    loc = "/tmp/a_%s_%d" % (tag.replace(":", "_"), u)
    shutil.rmtree(loc, ignore_errors=True)
    os.makedirs(loc + "/in")
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        resource.setrlimit(resource.RLIMIT_NOFILE, (min(hard, max(soft, 65536)), hard))
    except Exception:
        pass
    if local:
        def fetch(x):
            k, p = x
            _get(p, "%s/in/%05d.bin" % (loc, k))
        with ThreadPoolExecutor(16) as ex:
            list(ex.map(fetch, list(enumerate(inputs))))
        srcs = ["%s/in/%05d.bin" % (loc, k) for k in range(len(inputs))]
        for k, (job, fno, r) in enumerate(mine):
            if os.path.getsize(srcs[k]) != 24 * r:
                raise RuntimeError("unit %d: the copy of %s has the wrong size" % (u, inputs[k]))
    else:
        srcs = inputs
    outdir = d + "/bkt"
    t_copy = time.time() - t0
    # files of an earlier try of this unit that never got their name
    for j in range(len(cuts) + 1):
        p = "%s/%04d/%s.bin.part" % (outdir, j, name)
        if os.path.exists(p):
            os.remove(p)
    lst = loc + "/list"
    open(lst, "w").write("".join(p + "\n" for p in srcs))
    # the outputs are written as NAME.bin.part, saved all at once (commit), and only then given their names
    q = subprocess.run([os.path.join(BIN, "ksplit"), d + "/cuts.bin", outdir, name, lst, "part"], capture_output=True, text=True)
    if q.returncode:
        raise RuntimeError("ksplit rc %d on unit %d: %s" % (q.returncode, u, q.stderr[-300:]))
    t_split = time.time() - t0 - t_copy
    shutil.rmtree(loc, ignore_errors=True)
    got = {}
    outs = {}
    tot = None
    for ln in q.stdout.splitlines():
        w = ln.split()
        if w[0] == "input":
            got[int(w[1])] = [int(w[3]), int(w[5]), int(w[7]), int(w[9])]
        elif w[0] == "out":
            outs[int(w[1])] = [int(w[3]), int(w[5]), int(w[7]), int(w[9])]
        elif w[0] == "records_in":
            tot = {"records_in": int(w[1]), "records_out": int(w[3]), "repeats": int(w[5]), "outputs": int(w[7]), "fp_out": [int(w[3]), int(w[9]), int(w[11]), int(w[13])]}
    if tot is None or len(got) != len(mine):
        raise RuntimeError("ksplit printed no totals for unit %d" % u)
    fin = [0, 0, 0, 0]
    per_job = {}
    rec_in = []
    for k, (job, fno, r) in enumerate(mine):
        g = got[k]
        if g[0] != r:
            raise RuntimeError("unit %d: file %d of job %d holds %d records, the plan says %d" % (u, fno, job, g[0], r))
        _add(fin, g)
        _add(per_job.setdefault(job, [0, 0, 0, 0]), g)
        rec_in.append([job, fno] + g)
    # a job whose files all lie in this unit must have the fingerprint of its status; a split row spread over several units is
    # checked in total(), where the fingerprints of all its files are added up
    first_job, last_job = mine[0][0], mine[-1][0]
    for job, g in per_job.items():
        whole_here = not ((job == first_job and a > 0 and files[a - 1][0] == job) or (job == last_job and b < len(files) and files[b][0] == job))
        if whole_here and g != fps[str(job)]:
            raise RuntimeError("job %d: the files read have fingerprint %s, the status has %s" % (job, g, fps[str(job)]))
    if tot["records_in"] != fin[0]:
        raise RuntimeError("unit %d: %d records read, %d expected" % (u, tot["records_in"], fin[0]))
    chk = [0, 0, 0, 0]
    for j, f in outs.items():
        _add(chk, f)
        if os.path.getsize("%s/%04d/%s.bin.part" % (outdir, j, name)) != 24 * f[0]:
            raise RuntimeError("unit %d: output %d has the wrong size" % (u, j))
    if chk != tot["fp_out"] or len(outs) != tot["outputs"]:
        raise RuntimeError("unit %d: outputs do not add up" % u)
    if tot["repeats"] == 0 and chk != fin:
        raise RuntimeError("unit %d: no repeats, yet the outputs differ from the inputs" % u)
    vol.commit()                                          # every .part file is saved
    t_save = time.time() - t0 - t_copy - t_split
    for j in sorted(outs):
        os.replace("%s/%04d/%s.bin.part" % (outdir, j, name), "%s/%04d/%s.bin" % (outdir, j, name))
    res = {"u": u, "files": [a, b], "inputs": len(inputs), "records_in": tot["records_in"], "records_out": tot["records_out"],
           "repeats": tot["repeats"], "fp_in": fin, "fp_out": chk, "in": rec_in, "out": {str(j): f for j, f in sorted(outs.items())}, "cuts_sha256": csha,
           "local": local, "bytes_in": nbytes, "copy_s": round(t_copy, 1), "split_s": round(t_split, 1), "save_s": round(t_save, 1),
           "seconds": round(time.time() - t0, 1), "t_end": round(time.time(), 1)}
    _save(mark, res)
    vol.commit()
    return [u, "done", tot["records_out"], res["seconds"]]


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=8192, timeout=86400, retries=3, max_containers=120, scaledown_window=10, restrict_modal_access=True)
def stage_a(spec):
    """spec = [tag, unit] or [tag, unit, 1] (1: do it again even if its marker is there)."""
    return _stage_a(spec[0], int(spec[1]), len(spec) > 2 and bool(spec[2]))


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=8192, timeout=86400, retries=2, max_containers=100, scaledown_window=10, nonpreemptible=True, restrict_modal_access=True)
def stage_a_np(spec):
    """The same on a container that is not stopped, for the large units."""
    return _stage_a(spec[0], int(spec[1]), len(spec) > 2 and bool(spec[2]))


def _parse_kcount(text):
    R = {"inputs": {}, "hist": {}}
    for ln in text.splitlines():
        w = ln.split()
        if not w:
            continue
        if w[0] == "input":
            R["inputs"][int(w[1])] = [int(w[3]), int(w[5]), int(w[7]), int(w[9])]
        elif w[0] == "records_in":
            R["records_in"], R["unique_records"], R["repeats"] = int(w[1]), int(w[3]), int(w[5])
            R["fp"] = [int(w[3]), int(w[7]), int(w[9]), int(w[11])]
        elif w[0] in ("digest_all", "digest_tau3"):
            R[w[0]] = [int(w[1]), int(w[2]), int(w[3])]
        elif w[0] in ("pairs_per_number", "seen_ways_per_number", "cover_number", "ways_tau2", "ways_tau3"):
            R["hist"][w[0]] = {kv.split(":")[0]: int(kv.split(":")[1]) for kv in w[1:]}
        else:
            for a, b in zip(w[0::2], w[1::2]):
                R[a] = int(b)
    return R


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=6144, timeout=86400, retries=3, max_containers=400, scaledown_window=10, restrict_modal_access=True)
def stage_b(spec):
    """spec = [tag, range], [tag, range, 1] (1: units without a marker are left out; tests only) or [tag, range, 0 or 1, name]
    (the result goes to the folder b<name> instead of b: to count the same files again beside an earlier result)."""
    return _stage_b(spec)


def _stage_b(spec, share=None):
    """The first count of one range.  With a dictionary `share` the local copy of the range's files is kept after the count and
    described in it (dir, units, files), so that the second count can read the same local files; the caller removes the folder."""
    import os, subprocess, time, shutil
    from concurrent.futures import ThreadPoolExecutor
    tag, j = spec[0], int(spec[1])
    partial = len(spec) > 2 and bool(spec[2])
    variant = str(spec[3]) if len(spec) > 3 else ""
    if not all(ch.isalnum() for ch in variant):
        raise RuntimeError("bad folder name")
    THR, WMIN = 2, 9
    _reload()
    d = _ctx(tag)[2]
    out = "%s/b%s/%04d.json" % (d, variant, j)
    cuts, csha = _cuts(tag)
    old = _load(out)
    if old is not None and old.get("j") == j and old.get("cuts_sha256") == csha and (partial or not old.get("partial")):
        return [j, "already", old["unique_records"]]
    _tools()
    units = _unitfile(tag)["units"]
    nu = len(units)
    with ThreadPoolExecutor(64) as ex:
        MK = list(ex.map(lambda u: _load("%s/a/u%05d.json" % (d, u)), range(nu)))
    MK = [m if m is not None and m.get("files") == units[u] else None for u, m in enumerate(MK)]
    absent = [u for u in range(nu) if MK[u] is None or MK[u].get("cuts_sha256") != csha]
    if absent and not partial:
        return [j, "not ready", absent[:20]]
    expect = {}
    for u in range(nu):
        if MK[u] is not None and MK[u].get("cuts_sha256") == csha and str(j) in MK[u]["out"]:
            expect[u] = MK[u]["out"][str(j)]
    bdir = "%s/bkt/%04d" % (d, j)
    have = {int(f[1:6]) for f in os.listdir(bdir) if len(f) == 10 and f[0] == "u" and f.endswith(".bin") and f[1:6].isdigit()} if os.path.isdir(bdir) else set()
    extra = sorted(have - set(expect))
    if extra and not partial:
        raise RuntimeError("range %d: files of units %s are there but not in their markers" % (j, extra[:10]))
    t0 = time.time()
    loc = "/tmp/b_%s_%04d" % (tag.replace(":", "_"), j)
    shutil.rmtree(loc, ignore_errors=True)
    os.makedirs(loc)
    us = sorted(expect)

    def fetch(u):
        src = "%s/u%05d.bin" % (bdir, u)
        if os.path.getsize(src) != 24 * expect[u][0]:
            raise RuntimeError("range %d: file of unit %d has the wrong size" % (j, u))
        _get(src, "%s/u%05d.bin" % (loc, u))

    with ThreadPoolExecutor(16) as ex:
        list(ex.map(fetch, us))
    t_copy = time.time() - t0
    if share is not None:
        share.update({"dir": loc, "units": list(us), "files": ["%s/u%05d.bin" % (loc, u) for u in us]})
    lst = loc + "/list"
    open(lst, "w").write("".join("%s/u%05d.bin\n" % (loc, u) for u in us))
    t1 = time.time()
    r0 = os.times()
    q = subprocess.run([os.path.join(BIN, "kcount"), str(THR), str(WMIN), loc + "/k", lst], capture_output=True, text=True)
    r1 = os.times()
    if q.returncode:
        raise RuntimeError("kcount rc %d on range %d: %s" % (q.returncode, j, q.stderr[-300:]))
    R = _parse_kcount(q.stdout)
    fin = [0, 0, 0, 0]
    for k, u in enumerate(us):
        if R["inputs"].get(k) != expect[u]:
            raise RuntimeError("range %d: file of unit %d has fingerprint %s, its marker says %s" % (j, u, R["inputs"].get(k), expect[u]))
        _add(fin, expect[u])
    if R["records_in"] != fin[0]:
        raise RuntimeError("range %d: %d records read, markers say %d" % (j, R["records_in"], fin[0]))
    if R["repeats"] == 0 and R["fp"] != fin:
        raise RuntimeError("range %d: no repeats, yet the merged stream differs from the inputs" % j)
    top = open(loc + "/k.top.txt").read().splitlines()
    big = open(loc + "/k.big.txt").read().splitlines()
    if share is None:
        shutil.rmtree(loc, ignore_errors=True)
    else:
        for name in ("k.top.txt", "k.big.txt", "list"):      # the copied files stay for the second count
            os.remove(os.path.join(loc, name))
    lo = cuts[j - 1] if j > 0 else 0
    hi = cuts[j] if j < len(cuts) else None
    res = {"j": j, "range": [str(lo), str(hi) if hi is not None else None], "thr": THR, "wmin": WMIN, "partial": bool(absent), "units": len(us), "cuts_sha256": csha,
           "kcount_sha256": SHA["kcount.c"],
           "fp_in": fin, "top": top, "big": big[:1000], "big_count": len(big), "copy_s": round(t_copy, 1), "count_s": round(time.time() - t1, 1),
           "user_s": round(r1.children_user - r0.children_user, 1), "t_end": round(time.time(), 1)}
    for k, v in R.items():
        if k != "inputs":
            res[k] = v
    _save(out, res)
    vol.commit()
    return [j, "done", res["unique_records"], res["candidates"], res["count_s"]]


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def total(tag, partial=False, variant=""):
    """Adds up the markers of stage A and the results of stage B (folder b<variant>); compares with the scan's own totals
    (sum/total.json) if they are there."""
    import time
    from concurrent.futures import ThreadPoolExecutor
    _reload()
    rr, _, d = _ctx(tag)
    cuts, csha = _cuts(tag)
    nb = len(cuts) + 1
    UF = _unitfile(tag)
    units, files, fps = UF["units"], UF["files"], UF["fp"]
    nu = len(units)
    with ThreadPoolExecutor(64) as ex:
        A = list(ex.map(lambda u: _load("%s/a/u%05d.json" % (d, u)), range(nu)))
        B = list(ex.map(lambda j: _load("%s/b%s/%04d.json" % (d, variant, j)), range(nb)))
    A = [a if a is not None and a.get("cuts_sha256") == csha and a.get("files") == units[u] else None for u, a in enumerate(A)]
    B = [b if b is not None and b.get("cuts_sha256") == csha else None for b in B]
    out = {"tag": tag, "time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), "ranges": nb, "units": nu, "cuts_sha256": csha,
           "units_done": sum(1 for a in A if a), "jobs_missing_in_plan": len(UF["missing_jobs"]),
           "ranges_done": sum(1 for b in B if b), "ranges_partial": sum(1 for b in B if b and b.get("partial"))}
    fa_in, fa_out = [0, 0, 0, 0], [0, 0, 0, 0]
    rep_a = 0
    per_job = {}
    nfiles = 0
    for u, a in enumerate(A):
        if a:
            _add(fa_in, a["fp_in"])
            _add(fa_out, a["fp_out"])
            rep_a += a["repeats"]
            lo_, hi_ = units[u]
            if [x[:2] for x in a["in"]] != [f[:2] for f in files[lo_:hi_]]:
                raise RuntimeError("marker of unit %d lists other files than the plan" % u)
            for job, fno, n_, s1_, s2_, x_ in a["in"]:
                _add(per_job.setdefault(job, [0, 0, 0, 0]), [n_, s1_, s2_, x_])
                nfiles += 1
    # every job: the fingerprints of its files, added up over the units, must be the fingerprint of its status
    jobs_bad = [int(j) for j, f in fps.items() if per_job.get(int(j)) != f] if out["units_done"] == nu else []
    plan_fp = [0, 0, 0, 0]
    for f in fps.values():
        _add(plan_fp, f)
    out["stage_a"] = {"records_in": fa_in[0], "fp_in": fa_in, "records_out": fa_out[0], "fp_out": fa_out, "repeats": rep_a, "files_read": nfiles, "files_in_plan": len(files),
                      "jobs_with_records": len(fps), "jobs_with_another_fingerprint": len(jobs_bad), "first_such_jobs": jobs_bad[:20], "plan_fp": plan_fp,
                      "in_equals_plan": fa_in == plan_fp}
    fb, fb_in = [0, 0, 0, 0], [0, 0, 0, 0]
    H = {}
    T = {}
    dig, dig3 = [0, 0, 0], [0, 0, 0]
    top, big = [], []
    mx = [0, 0]
    for b in B:
        if not b:
            continue
        _add(fb, b["fp"])
        _add(fb_in, b["fp_in"])
        for name, h in b["hist"].items():
            g = H.setdefault(name, {})
            for k, v in h.items():
                g[k] = g.get(k, 0) + v
        for k in ("records_in", "unique_records", "repeats", "numbers", "candidates", "unresolved", "bad_records", "big_groups", "complete_graphs",
                  "candidates_with_unseen_ways", "rho64_calls", "rho96_calls", "primes_above_2_64", "big_count"):
            T[k] = T.get(k, 0) + b.get(k, 0)
        for D, key in ((dig, "digest_all"), (dig3, "digest_tau3")):
            D[0] = (D[0] + b[key][0]) & M64
            D[1] = (D[1] + b[key][1]) & M64
            D[2] ^= b[key][2]
        mx = [max(mx[0], b.get("max_seen_ways", 0)), max(mx[1], b.get("max_ways", 0))]
        top += b["top"]
        big += b["big"]
    for name in H:
        H[name] = {k: H[name][k] for k in sorted(H[name], key=int)}
    out["stage_b"] = dict(T, fp=fb, fp_in=fb_in, max_seen_ways=mx[0], max_ways=mx[1], digest_all=dig, digest_tau3=dig3, hist=H,
                          user_hours=round(sum(b["user_s"] for b in B if b) / 3600, 1))
    out["a_out_equals_b_in"] = fa_out == fb_in
    top.sort(key=lambda s: (-int(s.split()[1]), int(s.split()[0])))
    out["with_9_or_more_ways"] = len(top)
    byw = {}
    for s in top:
        byw[s.split()[1]] = byw.get(s.split()[1], 0) + 1
    out["top_by_ways"] = byw
    out["top"] = top[:400]
    out["unresolved"] = big[:200]
    scan = _load(rr + "/sum/total.json")
    out["scan_total_present"] = bool(scan)
    if scan:
        f = scan["fp"]
        out["scan"] = {"jobs": scan["jobs"], "done": scan["done"], "records": scan["records"], "fp": [f["n"], f["s1"], f["s2"], f["x"]], "time": scan.get("time")}
        out["a_in_equals_scan"] = fa_in == out["scan"]["fp"]
    complete = (out["units_done"] == nu and out["ranges_done"] == nb and not out["jobs_missing_in_plan"] and not out["ranges_partial"]
                and not jobs_bad and fa_in == plan_fp and fa_out == fb_in and nfiles == len(files) and out.get("a_in_equals_scan", True))
    out["complete"] = complete
    _save(d + "/total%s.json" % variant, out)
    # the whole lists, for the third count and for the record: every number with 9 or more ways, every unresolved number
    _save(d + "/top%s.json" % variant, {"tag": tag, "time": out["time"], "count": len(top), "top": top})
    _save(d + "/big%s.json" % variant, {"tag": tag, "time": out["time"], "count": len(big), "listed": len(big), "big": big})
    vol.commit()
    return {k: out[k] for k in out if k not in ("top", "unresolved")} | {"top_first": top[:12]}
