#!/usr/bin/env python3
"""local_test.py : run the count driver's own code (cab12c.py) without Modal on a complete small search, the case of 8.

  python3 local_test.py RECDIR WORKDIR
RECDIR holds s0.bin .. s7.bin: the sorted record files of a complete rs18 search for N = 137513849003496 with
K = 610925 in eight jobs (A in 1..1, 2..3, 4..10, 11..40, 41..200, 201..2000, 2001..30000, 30001..610925; d in 1..81934).
The test lays them out as the scan lays out its files (statuses with fingerprints, one job as a split row in three
files, spread over three units; 600 jobs, the other jobs empty), then runs make_cuts, plan_units, stage_a, stage_b and
total and compares the result with the published count of 8 (numbers, candidates, every histogram, the one number with
8 ways).  It also checks that a missing job, a zero-filled status, a short, a grown and a changed record file, a
changed file of the split row and a changed bucket file are all caught.
"""
import sys, os, json, struct, types, subprocess, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
RECDIR, WORK = sys.argv[1], sys.argv[2]
PUB = {"numbers": 3767355, "candidates": 229981, "records": 4274416,
       "fp": [4274416, 2704674517350689350, 5068643548288807341, 8979543635919594508],
       "pairs_per_number": {"1": 3537362, "2": 12, "3": 217415, "6": 10572, "10": 1744, "15": 224, "21": 25, "28": 1},
       "seen_ways_per_number": {"2": 3537362, "3": 217427, "4": 10572, "5": 1744, "6": 224, "7": 25, "8": 1},
       "cover_number_2plus_pairs": {"1": 12, "2": 217415, "3": 10572, "4": 1744, "5": 224, "6": 25, "7": 1},
       "ways": {"3": 217415, "4": 10572, "5": 1744, "6": 224, "7": 25, "8": 1},
       "ways_tau3": {"4": 10572, "5": 1744, "6": 224, "7": 25, "8": 1}}

# ---- a stand-in for the modal module: decorators that leave the functions as they are ----
class _F:
    def __getattr__(self, k):
        return _F()

    def __call__(self, *a, **k):
        if len(a) == 1 and callable(a[0]) and not k:
            return a[0]
        return _F()


m = types.ModuleType("modal")
m.App = lambda *a, **k: _F()
m.Image = _F()
m.Volume = _F()
sys.modules["modal"] = m
sys.path.insert(0, HERE)
import cab12c as c

shutil.rmtree(WORK, ignore_errors=True)
os.makedirs(WORK + "/src3")
os.makedirs(WORK + "/bin")
for t in ("ksplit", "kcount"):
    r = subprocess.run(["gcc", "-O2", "-o", "%s/bin/%s" % (WORK, t), "%s/%s.c" % (HERE, t), "-lm"], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
fpsrc = os.path.join(HERE, "fp.c")
subprocess.run(["gcc", "-O3", "-o", WORK + "/bin/fp", fpsrc], check=True)
c.V = WORK
c.RR = WORK + "/s12"
c.SRCDIR = WORK + "/src3"
c.BIN = WORK + "/bin"
c._tools = lambda: None
c.MERGE_PER_FILE = 500000
M = (1 << 64) - 1
checks = []


def check(name, ok):
    checks.append((name, bool(ok)))
    print("%-78s %s" % (name, "ok" if ok else "FAILED"))


def fp(path):
    w = subprocess.run([WORK + "/bin/fp", path], capture_output=True, text=True, check=True).stdout.split()
    return {"n": int(w[1]), "s1": int(w[3]), "s2": int(w[5]), "x": int(w[7])}


# ---- the plan: 600 jobs; the eight real ones at these places, the rest dummies with no record ----
RECT = [(1, 1), (2, 3), (4, 10), (11, 40), (41, 200), (201, 2000), (2001, 30000), (30001, 610925)]
PLACE = [0, 1, 2, 260, 261, 300, 510, 599]
SPLIT = 0                                                  # job 0 is laid out as a split row in several files
plan = []
for i in range(600):
    if i in PLACE:
        a, b = RECT[PLACE.index(i)]
        plan.append((a, b, 1, 81934, 3 if i == SPLIT else 1))
    else:
        plan.append((700000 + i, 700000 + i, 1, 1, 1))
open(c.SRCDIR + "/" + c.PLAN, "wb").write(b"".join(struct.pack("<5q", *r) for r in plan))
for i, row in enumerate(plan):
    k = i // 1000
    os.makedirs("%s/st/%03d" % (c.RR, k), exist_ok=True)
    os.makedirs("%s/rec/%03d" % (c.RR, k), exist_ok=True)
    st = {"i": i, "p": -1, "job": list(row[:4]), "parts": row[4], "records": 0, "fp": {"n": 0, "s1": 0, "s2": 0, "x": 0}, "files": 0}
    if i in PLACE:
        src = "%s/s%d.bin" % (RECDIR, PLACE.index(i))
        f = fp(src)
        st["records"], st["fp"] = f["n"], f
        if i == SPLIT:
            data = open(src, "rb").read()
            nf = 0
            for off in range(0, len(data), 24 * c.MERGE_PER_FILE):
                open("%s/rec/%03d/%06d.%03d.bin" % (c.RR, k, i, nf), "wb").write(data[off:off + 24 * c.MERGE_PER_FILE])
                nf += 1
            st["files"] = nf
        elif f["n"]:
            shutil.copyfile(src, "%s/rec/%03d/%06d.bin" % (c.RR, k, i))
            st["files"] = 1
    json.dump(st, open(c._st_path(c.RR, i), "w"))

TAG = "t"
info = c.make_cuts(TAG, 16, 600, 64, 12)
check("make_cuts: 15 cut points written, all split rows and whole jobs seen", info["nb"] == 16 and info["of_them_done"] == 599 and info["of_them_merged"] == 1)
UJ = "%s/%s/units.json" % (c.RR, TAG)
# a job without a status stops the plan
os.rename(c._st_path(c.RR, 300), c._st_path(c.RR, 300) + ".off")
r = c.plan_units(TAG, 600000, 2000)
check("plan_units: a job without a status -> not ready, no plan written", r.get("not_ready") and r["first_missing"] == [300] and not os.path.exists(UJ))
os.rename(c._st_path(c.RR, 300) + ".off", c._st_path(c.RR, 300))
# a zero-filled status counts as missing
good = open(c._st_path(c.RR, 261), "rb").read()
open(c._st_path(c.RR, 261), "wb").write(b"\0" * len(good))
r = c.plan_units(TAG, 600000, 2000)
check("plan_units: a status of zero bytes -> not ready", r.get("not_ready") and r["first_missing"] == [261] and not os.path.exists(UJ))
open(c._st_path(c.RR, 261), "wb").write(good)
# a record file shorter than its status says stops the plan
p = "%s/rec/000/%06d.bin" % (c.RR, 2)
whole = open(p, "rb").read()
open(p, "wb").write(whole[:-24])
try:
    c.plan_units(TAG, 600000, 2000)
    check("plan_units: a record file one record short is refused", False)
except RuntimeError as e:
    check("plan_units: a record file one record short is refused", "the status says" in str(e) and not os.path.exists(UJ))
open(p, "wb").write(whole)

us = c.plan_units(TAG, 600000, 2000)
UF = json.load(open(UJ))
U, FL = UF["units"], UF["files"]
check("plan_units: 600 jobs, 9 files, records and fingerprint = published 4,274,416", us["done"] == 600 and us["missing"] == 0 and us["files"] == 9 and us["records"] == PUB["records"] and us["fp"] == PUB["fp"])
check("plan_units: the split row (job 0, three files) is spread over units 0, 1 and 2", U[:3] == [[0, 1], [1, 2], [2, 4]] and [f[0] for f in FL[:4]] == [0, 0, 0, 1])
try:
    c.plan_units(TAG, 600000, 2000)
    check("plan_units: an existing plan is not replaced", False)
except RuntimeError as e:
    check("plan_units: an existing plan is not replaced", "already there" in str(e))
NU = len(U)
UOF = lambda job: [k for k, (a, b) in enumerate(U) if any(FL[x][0] == job for x in range(a, b))]
c.LOCAL_MAX = 15 << 20                                    # units above 15 MB are read where they are, the others are copied first: both ways run
BK = "%s/%s/bkt" % (c.RR, TAG)
named = lambda end: [f for dd in os.listdir(BK) for f in os.listdir(BK + "/" + dd) if f.endswith(end)]

# a record file with one changed byte is caught by its fingerprint (a job that lies in one unit)
p = "%s/rec/000/%06d.bin" % (c.RR, 260)
data = bytearray(open(p, "rb").read())
data[24 * 1000 + 17] ^= 1
orig = bytes(open(p, "rb").read())
open(p, "wb").write(bytes(data))
try:
    c.stage_a([TAG, UOF(260)[0]])
    check("stage_a: a changed record file is refused", False)
except RuntimeError as e:
    check("stage_a: a changed record file is refused", "fingerprint" in str(e) or "ksplit" in str(e))
open(p, "wb").write(orig)
# a record file that changed its size after the plan was made
open(p, "wb").write(orig + orig[-24:])
try:
    c.stage_a([TAG, UOF(260)[0]])
    check("stage_a: a record file that grew after the plan is refused", False)
except RuntimeError as e:
    check("stage_a: a record file that grew after the plan is refused", "the plan says" in str(e))
open(p, "wb").write(orig)
check("stage_a: nothing of the refused tries is left under a final name", named(".bin") == [])

res = [c.stage_a([TAG, u]) for u in range(NU)]
check("stage_a: all %d units done" % NU, all(r[1] == "done" for r in res) and sum(r[2] for r in res) == PUB["records"])
MK = [json.load(open("%s/%s/a/u%05d.json" % (c.RR, TAG, u))) for u in range(NU)]
check("stage_a: some units were copied to local disk first and some read in place", any(m["local"] for m in MK) and any(not m["local"] for m in MK))
check("stage_a: a second call finds the marker", c.stage_a([TAG, 0])[1] == "already")
check("stage_a: no unfinished output is left", named(".part") == [])

# one changed byte in a file of the split row, which no single unit can check: total() adds up the row's files and finds it
p = "%s/rec/000/%06d.%03d.bin" % (c.RR, 0, 1)
orig = open(p, "rb").read()
data = bytearray(orig)
rec = lambda k: struct.unpack_from("<QQII", orig, 24 * k)
k0 = [k for k in range(1000, 5000) if rec(k)[:2] != rec(k - 1)[:2] and rec(k)[:2] != rec(k + 1)[:2]][0]
data[24 * k0 + 20] ^= 4
open(p, "wb").write(bytes(data))
r = c.stage_a([TAG, 1, 1])
Tb = c.total(TAG, True)
check("total: a changed byte in one file of the split row is found (job 0 has another fingerprint)", r[1] == "done" and Tb["stage_a"]["jobs_with_another_fingerprint"] == 1 and Tb["stage_a"]["first_such_jobs"] == [0] and not Tb["complete"] and not Tb["stage_a"]["in_equals_plan"])
open(p, "wb").write(orig)
r = c.stage_a([TAG, 1, 1])
Tb = c.total(TAG, True)
check("total: with the file put back and the unit done again, every job has its fingerprint", r[1] == "done" and Tb["stage_a"]["jobs_with_another_fingerprint"] == 0 and Tb["stage_a"]["in_equals_plan"] and Tb["stage_a"]["files_read"] == 9)

# a bucket file with one changed byte is caught in stage B
d = "%s/%s" % (c.RR, TAG)
j0 = sorted(int(x) for x in json.load(open(d + "/a/u00000.json"))["out"])[0]
bp = "%s/bkt/%04d/u00000.bin" % (d, j0)
orig = open(bp, "rb").read()
data = bytearray(orig)
data[24 * 7 + 20] ^= 4
open(bp, "wb").write(bytes(data))
try:
    c.stage_b([TAG, j0])
    check("stage_b: a changed bucket file is refused", False)
except RuntimeError as e:
    check("stage_b: a changed bucket file is refused", "fingerprint" in str(e) or "kcount" in str(e))
open(bp, "wb").write(orig)
# a file that no marker lists is refused
open("%s/bkt/%04d/u00002.bin.x" % (d, j0), "wb").write(b"")           # a stray name that is not a bucket file: ignored
rb = [c.stage_b([TAG, j]) for j in range(16)]
check("stage_b: 16 ranges done", all(r[1] == "done" for r in rb) and sum(r[2] for r in rb) == PUB["records"])
check("stage_b: a second call finds the result", c.stage_b([TAG, 3])[1] == "already")

T = c.total(TAG)
B = T["stage_b"]
H = B["hist"]
check("total: complete", T["complete"] and T["units_done"] == NU and T["ranges_done"] == 16)
check("total: records and fingerprint through stage A = published fingerprint of 8", T["stage_a"]["fp_in"] == PUB["fp"] and T["stage_a"]["fp_out"] == PUB["fp"] and T["stage_a"]["repeats"] == 0)
check("total: records and fingerprint through stage B = published fingerprint of 8", B["fp"] == PUB["fp"] and B["repeats"] == 0 and T["a_out_equals_b_in"])
check("total: numbers and candidates", B["numbers"] == PUB["numbers"] and B["candidates"] == PUB["candidates"] and B["unresolved"] == 0 and B["bad_records"] == 0 and B["big_groups"] == 0)
check("total: pairs per number", H["pairs_per_number"] == PUB["pairs_per_number"])
check("total: seen ways per number", H["seen_ways_per_number"] == PUB["seen_ways_per_number"])
cv = dict(H["cover_number"])
cv["1"] -= PUB["pairs_per_number"]["1"]
check("total: cover numbers", cv == PUB["cover_number_2plus_pairs"])
w = dict(H["ways_tau3"])
for k, v in H["ways_tau2"].items():
    w[k] = w.get(k, 0) + v
check("total: exact ways of the candidates", w == PUB["ways"] and H["ways_tau3"] == PUB["ways_tau3"])
check("total: most ways seen and counted = 8", B["max_seen_ways"] == 8 and B["max_ways"] == 8)
top = json.load(open(d + "/total.json"))["top"]
check("total: one number with 9 or more ways? none; the top list is empty at WMIN 9", T["with_9_or_more_ways"] == 0 and top == [])
print("digest of all candidates:", B["digest_all"], " of those with cover number >= 3:", B["digest_tau3"])

# ---- cut points from an even sample of all records (make_cuts_even), on a second tag ----
c.plan_units("t2", 600000, 2000)
try:
    c.make_cuts("t2x", 16, 600, 64, 12)
    c.make_cuts_even("t2x", 16, 400)
    check("make_cuts_even: needs the plan first", False)
except RuntimeError as e:
    check("make_cuts_even: needs the plan first", "units.json" in str(e) or "already there" in str(e))
ie = c.make_cuts_even("t2", 16, 4000, 7)
ce = c._cuts("t2")[0]
check("make_cuts_even: 15 increasing cut points from 4,000 samples of 4,274,416 records", len(ce) == 15 and ie["sample_records"] == 4000 and ie["records"] == PUB["records"] and all(ce[i] < ce[i + 1] for i in range(14)))
try:
    import numpy as _np
    REC = _np.dtype([("lo", "<u8"), ("hi", "<u8"), ("s1", "<u4"), ("s2", "<u4")])
    cnt = [0] * 16
    import bisect
    for i in PLACE:
        src = "%s/s%d.bin" % (RECDIR, PLACE.index(i))
        if os.path.getsize(src):
            a = _np.fromfile(src, dtype=REC)
            key = [(int(h) << 64) | int(l) for l, h in zip(a["lo"][::97].tolist(), a["hi"][::97].tolist())]
            for kk in key:
                cnt[bisect.bisect_right(ce, kk)] += 1
    check("make_cuts_even: the 16 ranges are balanced (largest / smallest below 1.5 on a 1-in-97 sample)", max(cnt) / max(1, min(cnt)) < 1.5)
    print("   range sizes (1 in 97):", cnt)
except ImportError:
    pass

c.plan_units("t5", 600000, 2000)
check("finish_cuts: waits for every share", c.finish_cuts("t5", 16, 4000, 7, 7).get("first_missing_share") == 0)
sp = [c.sample_part(["t5", 4000, 7, p, 7]) for p in range(7)]
i5 = c.finish_cuts("t5", 16, 4000, 7, 7)
check("sample_part + finish_cuts: 7 shares give the same cut points as make_cuts_even", sum(x[2] for x in sp) == 4000 and c._cuts("t5")[0] == ce and i5["sha256"] == ie["sha256"])
ic = c.copy_cuts("t2", "t3")
check("copy_cuts: the cut points of another tag, same checksum", c._cuts("t3")[0] == ce and ic["sha256"] == ie["sha256"])

# ---- the second count (kregroup.py + waysc12.c), range by range, against the first ----
try:
    import numpy  # noqa: F401
    have_np = True
except Exception:
    have_np = False
if have_np:
    import kregroup as K2
    r = subprocess.run(["gcc", "-O2", "-o", WORK + "/bin/waysc12", HERE + "/waysc12.c", "-lm"], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    diffs, c3, cand2, num2 = [], 0, 0, 0
    fp2 = [0, 0, 0, 0]
    for j in range(16):
        first = json.load(open("%s/b/%04d.json" % (d, j)))
        bd = "%s/bkt/%04d" % (d, j)
        fl = sorted(os.path.join(bd, f) for f in os.listdir(bd) if f.endswith(".bin")) if os.path.isdir(bd) else []
        res2 = K2.regroup(fl, "%s/w2_%d" % (WORK, j), WORK + "/bin/waysc12", 9, 300000 if j % 2 else 2000000)
        diffs += ["range %d: %s" % (j, x) for x in K2.compare(res2, first)]
        c3 += res2["candidates_tau3"]
        cand2 += res2["candidates"]
        num2 += res2["numbers"]
        c.__dict__["_add"](fp2, res2["fp"])
    check("second count: all 16 ranges equal to the first count", diffs == [])
    if diffs:
        print(diffs[:5])
    check("second count: numbers, candidates, cover >= 3 (12,566 published), fingerprint", num2 == PUB["numbers"] and cand2 == PUB["candidates"] and c3 == 12566 and fp2 == PUB["fp"])
    # ---- both counts in one container from one local copy (cab12c2.count_both), into the folders bx and b2x ----
    import hashlib
    import cab12c2 as c2
    TOOLS = WORK + "/tools"
    os.makedirs(TOOLS + "/bin")
    for f in ("cab12c.py", "kregroup.py"):
        shutil.copyfile(os.path.join(HERE, f), os.path.join(TOOLS, f))
    sha_of = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
    for name in ("kcount", "waysc12"):
        shutil.copyfile("%s/bin/%s" % (WORK, name), "%s/bin/%s" % (TOOLS, name))
        open("%s/bin/%s.sha256" % (TOOLS, name), "w").write("%s  %s\n%s  %s.c\n" % (sha_of("%s/bin/%s" % (TOOLS, name)), name, sha_of("%s/%s.c" % (HERE, name)), name))
    for p in ("/tmp/cbin2", "/tmp/waysc12"):                 # copies an earlier run may have left
        if os.path.isdir(p):
            shutil.rmtree(p)
        elif os.path.exists(p):
            os.remove(p)
    check("count_both: cab12c2 names the cab12c.py and the sources that are here", c2.FIRST_SHA == sha_of(HERE + "/cab12c.py") and c2.SHA["kregroup.py"] == sha_of(HERE + "/kregroup.py") and c2.SHA["waysc12.c"] == sha_of(HERE + "/waysc12.c") and c.SHA["kcount.c"] == sha_of(HERE + "/kcount.c"))
    c2.V = WORK
    c2.RR = WORK + "/s12"
    c2.TOOLDIR = TOOLS
    c2.WAYSC_SHA_FILE = TOOLS + "/bin/waysc12.sha256"
    orig_first = c2._first_module

    def first_here():
        m = orig_first()
        m.V, m.RR, m.SRCDIR, m.MERGE_PER_FILE = WORK, WORK + "/s12", WORK + "/src3", 500000
        return m

    c2._first_module = first_here
    RB = [c2.count_both([TAG, j, 0, "x"]) for j in range(16)]
    check("count_both: 16 ranges, first count done, second count done and equal", all(r[0][1] == "done" and r[1][1] == "done" and r[1][2] is True for r in RB))
    timing = ("copy_s", "count_s", "user_s", "t_end")
    same_first = []
    shared = []
    for j in range(16):
        b0 = json.load(open("%s/b/%04d.json" % (d, j)))
        bx = json.load(open("%s/bx/%04d.json" % (d, j)))
        same_first.append({k: v for k, v in b0.items() if k not in timing} == {k: v for k, v in bx.items() if k not in timing})
        shared.append(json.load(open("%s/b2x/%04d.json" % (d, j)))["shared_local_copy"])
    check("count_both: its first count = stage B's result in every field but the timings", all(same_first))
    check("count_both: the second count read the first count's local copy", all(shared))
    Tx = c.total(TAG, False, "x")
    T2x = c2.total2(TAG, "x")
    check("count_both: totals of both counts as before (numbers, candidates, digests, 16 of 16 equal)",
          Tx["complete"] and Tx["stage_b"]["numbers"] == PUB["numbers"] and Tx["stage_b"]["digest_all"] == B["digest_all"] and T2x["complete"] and T2x["all_same"]
          and T2x["numbers"] == PUB["numbers"] and T2x["candidates"] == PUB["candidates"] and T2x["digest_all"] == B["digest_all"])
    r = c2.count_both([TAG, 5, 0, "x"])
    check("count_both: a second call finds both results", r[0][1] == "already" and r[1][1] == "already")
    os.remove("%s/b2x/%04d.json" % (d, 3))
    r = c2.count_both([TAG, 3, 0, "x"])
    check("count_both: with only the second result missing, the second count copies the files itself and agrees", r[0][1] == "already" and r[1][1] == "done" and r[1][2] is True and json.load(open("%s/b2x/0003.json" % d))["shared_local_copy"] is False)
    check("count_both: no local copy is left behind", not [x for x in os.listdir("/tmp") if x.startswith("b_" + TAG) or x.startswith("r_" + TAG)])
    top_full = json.load(open(d + "/topx.json"))
    check("total: the full list of numbers with 9 or more ways is kept in its own file", top_full["count"] == Tx["with_9_or_more_ways"] == len(top_full["top"]))
else:
    print("numpy is not here: the second count was not run")
bad = [n for n, ok in checks if not ok]
print("RESULT", "PASSED: %d checks" % len(checks) if not bad else "FAILED: %s" % bad)
sys.exit(1 if bad else 0)
