#!/usr/bin/env python3
# local_test.py : run the driver's own code (cab12.py) on a small made-up plan in a local folder, without Modal.
import sys, types, struct, hashlib, os, json, shutil
SRC = "/tmp/v12/src"; ROOT = "/tmp/v12/t1"; BIN = "/tmp/v12bin"; TMP = "/tmp/v12tmp"
for d in (BIN, TMP):
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
shutil.rmtree(ROOT, ignore_errors=True); os.makedirs(ROOT)
DMAX = 1929578421
jobs = [[400, 400, 621, 621, 3], [873, 873, 802, 802, 1], [250000000000, 250000200000, 1, DMAX, 1], [7141, 7141, 258, 258, 4],
        [2147470000, 2147480000, 1, DMAX, 1], [2147480001, 2147484000, 1, DMAX, 1], [7141, 7141, 258, 258, 1], [2147470000, 2147480000, 1, DMAX, 1]]
b = b"".join(struct.pack("<5q", *j) for j in jobs)
open(SRC + "/plan_test.bin", "wb").write(b)
# a stand-in for the modal module, so that cab12.py can be loaded as it is
m = types.ModuleType("modal")
class _App:
    def __init__(self, *a, **k): pass
    def function(self, *a, **k): return lambda f: f
m.App = _App
m.Image = types.SimpleNamespace(from_id=lambda *a, **k: None)
m.Volume = types.SimpleNamespace(from_name=lambda *a, **k: None)
sys.modules["modal"] = m
src = open("cab12.py").read().replace("MAXC", "200").replace("RUNNAME", "t1").replace("PLANNAME", "plan_test.bin")
src = src.replace("RSORT_SHA", hashlib.sha256(open("rsort.c", "rb").read()).hexdigest()).replace("RMERGE_SHA", hashlib.sha256(open("rmerge.c", "rb").read()).hexdigest())
src = src.replace("PLAN_SHA", hashlib.sha256(b).hexdigest())
C = types.ModuleType("cab12"); exec(compile(src, "cab12.py", "exec"), C.__dict__)
C.SRCDIR = SRC
def st(i, p=-1): return json.load(open(C._paths(ROOT, i, p)["st"]))
out = []
for p in range(3): out.append(C.run_job(ROOT, BIN, TMP, 0, p))
out.append(C.run_merge(ROOT, BIN, 0))
out.append(C.run_job(ROOT, BIN, TMP, 1, -1))
out.append(C.run_job(ROOT, BIN, TMP, 2, -1))
for p in range(4): out.append(C.run_job(ROOT, BIN, TMP, 3, p))
out.append(C.run_merge(ROOT, BIN, 3))
out.append(C.run_job(ROOT, BIN, TMP, 4, -1))
out.append(C.run_job(ROOT, BIN, TMP, 5, -1))
out.append(C.run_job(ROOT, BIN, TMP, 6, -1))
# job 7 = job 4 again, forced through a window instead of the shared table
save = C.LOWBITS; C.LOWBITS = 0
out.append(C.run_job(ROOT, BIN, TMP, 7, -1)); C.LOWBITS = save
print("returns:", out)
again = C.run_job(ROOT, BIN, TMP, 1, -1); print("second call of a finished job:", again)
ok = True
def want(name, cond):
    global ok; ok &= bool(cond); print(("  ok   " if cond else "  FAIL ") + name)
s0, s1, s3, s6, s4, s7, s2, s5 = st(0), st(1), st(3), st(6), st(4), st(7), st(2), st(5)
want("split row (400,621) in 3 parts: merged fingerprint equals the whole row's", s0["fp"] == {"n": 505286, "s1": 17580039738489126103, "s2": 10528967266639942270, "x": 8270067877981801627})
want("whole row (873,802): fingerprint as measured before", s1["fp"] == {"n": 283018, "s1": 6751811122292869988, "s2": 15387105020219355770, "x": 6705107535463692592})
want("split row (7141,258) in 4 parts equals the same row run whole: fingerprint, points, lattices", s3["fp"] == s6["fp"] and s3["counters"]["points"] == s6["counters"]["points"]
     and all(s3["counters"][k] == s6["counters"][k] for k in C.COUNTERS_SAME))
want("merged file of (7141,258) equals the whole job's file byte for byte", open(ROOT + "/rec/000/000003.000.bin", "rb").read() == open(ROOT + "/rec/000/000006.bin", "rb").read())
want("rectangle near 2^31 with the shared table and with a window: same fingerprint and counters", s4["fp"] == s7["fp"] and not s4["window"] and s7["window"]
     and all(s4["counters"][k] == s7["counters"][k] for k in ("raw_pairs", "rows", "live_rows", "systems", "lattices_E", "lattices_C", "points", "quadruples")))
want("window job across 2^31 ran: raw pairs = sum of K // A", s5["window"] and int(s5["counters"]["raw_pairs"]) == sum(min(C.K12 // A, DMAX) for A in range(2147480001, 2147484001)))
want("window job at A = 2.5e11 ran: one d per A", s2["window"] and int(s2["counters"]["raw_pairs"]) == 200001)
sc = C.run_scan(ROOT, 0)
want("scan: 8 jobs, all done, none bad", sc["jobs"] == 8 and sc["done"] == 8 and sc["bad"] == 0 and sc["missing"] == [])
led = C.run_ledger(ROOT, 0)
want("ledger: 8 lines of %d fields" % len(C.LEDGER_COLS), len(led) == 8 and all(len(l.split(",")) == len(C.LEDGER_COLS) for l in led))
print("job 2:", {k: s2["counters"][k] for k in ("raw_pairs", "rows", "live_rows", "lattices_E", "points", "unique_records")}, "user_s", s2["user_s"], "bitmap_s", s2["bitmap_s"])
print("job 4:", {k: s4["counters"][k] for k in ("raw_pairs", "rows", "live_rows", "lattices_E", "points", "unique_records")}, "user_s", s4["user_s"], "| job 7 bitmap_s", s7["bitmap_s"])
print("job 5:", {k: s5["counters"][k] for k in ("raw_pairs", "rows", "live_rows", "lattices_E", "points", "unique_records")}, "user_s", s5["user_s"])
print("merge 0:", {k: s0[k] for k in ("records", "part_records", "files", "user_s", "merge_user_s")})
print("RESULT", "PASSED" if ok else "FAILED")
