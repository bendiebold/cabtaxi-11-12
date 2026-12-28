#!/usr/bin/env python3
"""Check everything in this package that plain arithmetic can check.  Python 3 only, no other software.

usage:  python3 checks/check_claim.py          (run from anywhere; takes a few seconds)

What it checks
  1. The eleven ways of N11 and the twelve ways of N12 = 19^3 * N11 (exact integer arithmetic), and that
     plain divisor enumeration finds exactly eleven and exactly twelve.
  2. The 37 numbers up to N11 with ten or more ways, each with all of its ways.
  3. The search limits: the row cap K, the limit on d, the size of the table, the limit X0.
  4. The plan: its rectangles cover the table of rows exactly once.
  5. The ledger: one line per chunk, totals equal the run totals and the run fingerprint.
  6. The two counts and the census agree with each other, column by column, and reproduce Cabtaxi(2..10).
  7. The earlier runs of the same programs reproduce Cabtaxi(8), Cabtaxi(9) and Cabtaxi(10).
  8. Every cap certificate (exact fractions), with the independent checker verify_cert.py.
  9. The second full run (AWS, its own split into 90,532 jobs) and the third (changed program rs17.c): the same
     rows, the same records; for the third run chunk by chunk.
 10. The first checks at the Cabtaxi(12) size: the table, and the 305 pairs of ways found by plain search.
 11. The Cabtaxi(12) scan as prepared: the program rs18.c, the job list (it tiles the table exactly), the pilots.

What it cannot check: that the search program found every pair of ways on every row.  For that, rerun chunks
(checks/rerun_chunk.py) or run your own search.
"""
import csv
import gzip
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import gcd, isqrt

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
N11 = 261858398098545372249216
N12 = 1796086752557922708257372544
K11 = 6162136409
K12 = 289433581691
WAYS11 = [(842547006, -842424030), (732974292, -732811788), (84462453, -69842421), (74724756, -53761740),
          (64649508, -20285916), (64270332, -15356628), (63985950, -4834494), (63313364, 20051188),
          (60433506, 34522110), (57692397, 41180307), (55485234, 44986158)]
WAYS12 = [(16008393114, -16006056570), (13926511548, -13923423972), (7420826412, -7409938644),
          (1604786607, -1327005999), (1419770364, -1021473060), (1228340652, -385432404),
          (1221136308, -291775932), (1215733050, -91855386), (1202953916, 380972572),
          (1148236614, 655920090), (1096155543, 782425833), (1054219446, 854737002)]
CABTAXI = {2: 91, 3: 728, 4: 2741256, 5: 6017193, 6: 1412774811, 7: 11302198488, 8: 137513849003496,
           9: 424910390480793000, 10: 933528127886302221000}
C9 = Fraction(2408251, 10000000)
C10 = Fraction(2231077, 10000000)
M64 = (1 << 64) - 1
fails = []


def check(cond, what):
    print(("  ok    " if cond else "  FAIL  ") + what)
    if not cond:
        fails.append(what)


def path(*p):
    return os.path.join(ROOT, *p)


def load(*p):
    return json.load(open(path(*p)))


def icbrt(v):
    r = int(round(v ** (1 / 3)))
    while (r + 1) ** 3 <= v:
        r += 1
    while r ** 3 > v:
        r -= 1
    return r


def factor(n):
    f, d = {}, 2
    while d * d <= n and d < 10 ** 7:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        # nothing up to 10^7 divides what is left, so below 10^14 it is prime
        assert n < 10 ** 14, "cofactor too large for this simple factoring"
        f[n] = f.get(n, 0) + 1
    return f


def all_ways(n):
    """Every way n = x^3 + y^3 with x >= y, from the divisors of n: s = x + y divides n and s^3 <= 4n."""
    divs = [1]
    for p, e in factor(n).items():
        divs = [d * p ** k for d in divs for k in range(e + 1)]
    out = []
    for s in divs:
        if s ** 3 > 4 * n:
            continue
        v = 4 * n // s - s * s
        if v < 0 or v % 3:
            continue
        t = isqrt(v // 3)
        if t * t != v // 3 or (s + t) % 2:
            continue
        out.append(((s + t) // 2, (s - t) // 2))
    return sorted(out, key=lambda w: w[0] + w[1])


def least_cap(C, N):
    """Least integer K with K^9 >= C^9 N^4."""
    p, q = C.numerator, C.denominator
    rhs = p ** 9 * N ** 4
    lo, hi = 0, 1
    while (hi * q) ** 9 < rhs:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if (mid * q) ** 9 < rhs:
            lo = mid
        else:
            hi = mid
    return hi


def table_size(K, Dmax):
    """Number of pairs (A, d) with A d <= K and d <= Dmax."""
    tot, A = 0, 1
    while A <= K:
        q = K // A
        A2 = K // q
        tot += (A2 - A + 1) * min(q, Dmax)
        A = A2 + 1
    return tot


print("1. The ways of N11 and N12")
check(N11 == 568764 ** 3 * 1423214, "N11 = 568764^3 * 1423214")
check(all(x ** 3 + y ** 3 == N11 and x >= y and x + y > 0 for x, y in WAYS11) and len(set(WAYS11)) == 11,
      "eleven distinct pairs with x^3 + y^3 = N11")
check(sorted(all_ways(N11)) == sorted(WAYS11), "divisor enumeration finds exactly these eleven ways of N11")
check(N12 == 19 ** 3 * N11, "N12 = 19^3 * N11")
check(all(x ** 3 + y ** 3 == N12 and x >= y and x + y > 0 for x, y in WAYS12) and len(set(WAYS12)) == 12,
      "twelve distinct pairs with x^3 + y^3 = N12")
check(sorted(all_ways(N12)) == sorted(WAYS12), "divisor enumeration finds exactly these twelve ways of N12")
for m, n in CABTAXI.items():
    if len(all_ways(n)) != m:
        check(False, "known Cabtaxi(%d) has %d ways" % (m, m))
check(all(len(all_ways(n)) == m for m, n in CABTAXI.items()), "the known Cabtaxi(2..10) have 2..10 ways")

print("2. The numbers up to N11 with ten or more ways")
cert = load("results", "m11", "certificate_m11_10plus.json")["numbers"]
ns = [int(e["n"]) for e in cert]
good = True
for e in cert:
    n = int(e["n"])
    w = [tuple(p) for p in e["pairs"]]
    good &= all(x ** 3 + y ** 3 == n and x >= y and x + y > 0 for x, y in w) and len(set(w)) == e["ways"] == len(w)
    good &= sorted(all_ways(n)) == sorted(w)
check(good, "every listed way is exact, and divisor enumeration finds no other way of any listed number")
check(len(ns) == 37 and ns == sorted(ns) and ns[-1] == N11 and all(0 < n <= N11 for n in ns), "37 numbers, increasing, last is N11")
check(sorted(e["ways"] for e in cert) == [10] * 36 + [11], "36 numbers with ten ways and one with eleven")
check(ns[0] == CABTAXI[10], "the first is Cabtaxi(10)")
lean = load("lean", "certificates", "cert37.json")
check([int(n) for n, _ in lean] == ns and all(sorted(map(tuple, w)) == sorted(map(tuple, e["pairs"])) for (_, w), e in zip(lean, cert)),
      "the list checked in Lean (cert37.json) is the same list")

print("3. The search limits")
cfg = load("search", "m11", "config.json")
check(int(cfg["N"]) == N11 and cfg["K"] == K11, "config: N = N11, K = 6162136409")
check(least_cap(C9, N11) == K11, "K is the least integer with K^9 >= (0.2408251)^9 * N11^4")
check(least_cap(C10, N12) == K12, "for the next search: 289433581691 is the least integer with K^9 >= (0.2231077)^9 * N12^4")
Dmax = icbrt(4 * N11)
check(cfg["Dmax"] == Dmax == 101556759, "limit on d: floor cube root of 4 N11 = 101556759")
raw = table_size(K11, Dmax)
check(raw == int(cfg["raw_total"]) == 117111997439, "size of the table of rows: 117,111,997,439")
X0 = isqrt(isqrt(27 * K11 ** 9 // 4))
while 4 * (X0 + 1) ** 4 <= 27 * K11 ** 9:
    X0 += 1
while 4 * X0 ** 4 > 27 * K11 ** 9:
    X0 -= 1
check(X0 == 17148312372963787071384, "X0 = 17148312372963787071384 (below it every pair of ways is under the cap)")

print("4. The plan")
import hashlib
plan_raw = open(path("search", "m11", "plan.json"), "rb").read()
check(hashlib.sha256(plan_raw).hexdigest() == open(path("search", "m11", "plan.sha256")).read().strip(), "plan.json matches plan.sha256")
jobs = json.loads(plan_raw)["jobs"]
groups = {}
for alo, ahi, dlo, dhi in jobs:
    groups.setdefault((alo, ahi), []).append((dlo, dhi))
okplan, nextA = True, 1
for (alo, ahi), ds in sorted(groups.items()):
    okplan &= alo == nextA and ahi >= alo
    nextA = ahi + 1
    nd = 1
    for dlo, dhi in sorted(ds):
        okplan &= dlo == nd and dhi >= dlo
        nd = dhi + 1
    okplan &= nd - 1 >= min(K11 // alo, Dmax) and (len(ds) == 1 or alo == ahi)
okplan &= nextA - 1 >= K11
check(okplan and len(jobs) == 16279, "16,279 rectangles; every A from 1 to K once, every d from 1 to its limit once")

print("5. The ledger of chunks")
rows = list(csv.DictReader(open(path("results", "m11", "chunks_m11.csv"))))
audit = load("results", "m11", "audit.json")
check(len(rows) == len(jobs) and all([int(r[k]) for k in ("Alo", "Ahi", "Dlo", "Dhi")] == list(j) for r, j in zip(rows, jobs)),
      "one ledger line per rectangle of the plan, in order")
tp = sum(int(r["raw_pairs"]) for r in rows)
tr = sum(int(r["unique_records"]) for r in rows)
check(tp == raw == audit["raw_pairs_covered"], "rows visited add up to the size of the table")
check(tr == audit["records"] == 28908865599, "records add up to 28,908,865,599")
check(all(int(r["bytes"]) == 24 * int(r["unique_records"]) == 24 * int(r["fp_n"]) for r in rows), "every chunk file is 24 bytes per record")
s1 = sum(int(r["fp_s1"]) for r in rows) & M64
s2 = sum(int(r["fp_s2"]) for r in rows) & M64
x = 0
for r in rows:
    x ^= int(r["fp_x"])
check((s1, s2, x) == (audit["fp"]["s1"], audit["fp"]["s2"], audit["fp"]["x"]), "chunk fingerprints combine to the run fingerprint")
hours = sum(float(r["user_s"]) for r in rows) / 3600
print("        processor time in the scanner: %.0f hours" % hours)

print("6. The counts and the census")
cnt = load("results", "m11", "count_result.json")
sec = load("results", "m11", "second_count_m11.json")
allw = load("results", "m11", "allways_m11.json")
cen = load("results", "m11", "census_m11.json")
win = load("results", "m11", "window_check_m11.json")
hist = {int(k): v for k, v in cnt["exact_way_histogram"].items()}
check(cnt["records"] == sec["records"] == cen["records"] == tr, "all three passes read the same 28,908,865,599 records")
check(cnt["fp"] == cnt["scan_fp"] == audit["fp"], "the count read records with the run fingerprint")
check(cnt["at_least_m"] == [str(N11)] and hist.get(11) == 1 and max(hist) == 11, "first count: exactly one candidate has eleven ways, N11")
check(cnt["candidates"] == sum(hist.values()) == 744978927, "744,978,927 candidates, every one with its exact number of ways")
check(sec["all_ok"] and sec["ways_differ"] == 0 and sec["bad_records"] == 0 and sec["candidates"] == cnt["candidates"]
      and sec["eleven"] == [str(N11)] and sec["ten_way"] == 36, "second count (other code): same candidates, same ways, 36 + 1")
check(allw["all_ok"] and {int(k): v for k, v in allw["hist"].items()} == hist and allw["equal_first_count"], "recount in C of every candidate: same table")
hl, hg = cen["hist_le"], cen["hist_gt"]
seen = [sum(hl[r][w] + hg[r][w] for r in range(len(hl))) for w in range(len(hl[0]))]
check({w: seen[w] for w in range(2, 12)} == {int(k): v for k, v in cnt["seen_ways_per_number"].items()},
      "census (third code): numbers by ways seen equal the first count, every column")
check(cen["clique_fail_le"] == 0 and cen["missing"] == [] and cen["buckets_done"] == 256, "census: below X0 every number has all pairs of its ways recorded")
check(sum(hl[r][w] * w * (w - 1) // 2 for r in range(len(hl)) for w in range(len(hl[0]))) == sum(cen["pairs_le"]), "census: pair totals below X0 are w(w-1)/2 per number")
check(all(int(cen["firsts"][str(m)][0]) == n for m, n in CABTAXI.items()), "census: the first number with m ways is Cabtaxi(m), m = 2..10")
check(sum(hl[r][10] for r in range(len(hl))) == sum(1 for n in ns if n <= X0) == 8, "census: eight ten-way numbers below X0, as in the list")
check(win["ok"] and all(w["missing"] == 0 and w["extra"] == 0 for w in win["windows"]) and sum(w["under_cap"] for w in win["windows"]) == 11589,
      "window check: plain search of seven windows finds the same 11,589 pairs under the cap")
cen10 = load("results", "m10", "census_m10.json")
check(cen10["hist_le"][:19] == hl[:19], "census of the Cabtaxi(10) run agrees with this one in every cell up to 10^19")

print("7. The same programs on the known values")
for m, run in ((8, "m8"), (9, "m9"), (10, "m10")):
    a = load("results", run, "audit.json")
    c = load("results", run, "count_result.json")
    check(a["covered_ok"] and a["missing"] == 0 and c["at_least_m"] == [str(CABTAXI[m])] and c["records"] == a["records"],
          "run for %d: complete, and only Cabtaxi(%d) = %d has %d ways" % (m, m, CABTAXI[m], m))

print("8. The cap certificates")
cdir = path("lean", "certificates")
names = ["cert9.json", "cert12.json"] + ["certC%d.json" % r for r in range(3, 13)]
okc = True
for nm in names:
    p = subprocess.run([sys.executable, os.path.join(cdir, "verify_cert.py"), os.path.join(cdir, nm)], capture_output=True, text=True)
    okc &= p.returncode == 0 and "ALL PASS" in p.stdout
p = subprocess.run([sys.executable, os.path.join(cdir, "verify_cert10.py"), os.path.join(cdir, "cert10.json")], capture_output=True, text=True)
okc &= p.returncode == 0 and "ALL PASS" in p.stdout
check(okc, "13 certificates pass the exact checker (nine ways at K, ten ways at K, the cap for 12, and C_3 .. C_12)")

print("9. The second and third full runs")
FPA = (audit["fp"]["n"], audit["fp"]["s1"], audit["fp"]["s2"], audit["fp"]["x"])


def fp_of(f):
    return (f["records"] if "records" in f else f["n"], f["s1"], f["s2"], f["x"])


aws = load("results", "aws", "total.json")
check(aws["complete"] and aws["closed"] == aws["jobs"] == 90532 and aws["failed_lines"] == 0 and aws["removed"] == 0
      and aws["raw_pairs"] == raw and fp_of(aws["fp"]) == fp_of(aws["fp_raw"]) == FPA,
      "AWS run: 90,532 jobs, none failed, the same number of rows and the same record fingerprint as the first run")
aj = load("results", "aws", "jobs.json")
groups = {}
for alo, ahi, dlo, dhi in aj["jobs"]:
    groups.setdefault((alo, ahi), []).append((dlo, dhi))
okaws, nextA = int(aj["N"]) == N11 and aj["K"] == K11 and aj["Dmax"] == Dmax, 1
for (alo, ahi), ds in sorted(groups.items()):
    okaws &= alo == nextA and ahi >= alo
    nextA = ahi + 1
    nd = 1
    for dlo, dhi in sorted(ds):
        okaws &= dlo == nd and dhi >= dlo
        nd = dhi + 1
    okaws &= nd - 1 >= min(K11 // alo, Dmax) and (len(ds) == 1 or alo == ahi)
okaws &= nextA - 1 >= K11
check(okaws and len(aj["jobs"]) == 90532 and sorted(map(tuple, aj["jobs"])) != sorted(map(tuple, jobs)),
      "AWS job list: 90,532 rectangles, a different split; every A from 1 to K once, every d from 1 to its limit once")
t11 = load("rerun", "t11_total.json")
check(t11["closed"] == t11["jobs"] == 16279 and t11["bad"] == 0 and fp_of(t11["fp"]) == FPA and t11["counters"]["raw_pairs"] == raw,
      "third run (rs17.c): 16,279 chunks, the same number of rows and the same record fingerprint as the first run")
led = {int(r["idx"]): r for r in csv.DictReader(open(path("rerun", "t11_ledger.csv")))}
first = {int(r["idx"]): r for r in rows}
check(sorted(led) == sorted(first) == list(range(16279)) and all(
      all(led[i][k] == first[i][k] for k in ("fp_n", "fp_s1", "fp_s2", "fp_x", "raw_pairs", "live_rows"))
      and int(led[i]["lattices"]) == int(first[i]["lattices_E"]) + int(first[i]["lattices_C"]) for i in first),
      "third run: every one of the 16,279 chunks has the same record count and fingerprint as in the first run")
check(all(t11["counters"][k] == audit["counters"][k] for k in ("live_rows", "systems", "lattices_E", "lattices_C", "empty", "quadruples", "unique_records"))
      and t11["counters"]["points"] - audit["counters"]["points"] == 626023,
      "third run: rows solved, systems, lattices, empty lattices, quadruples and records equal the first run's")
for m, run in ((9, "m9"), (10, "m10")):
    a = load("results", run, "audit.json")
    t = load("rerun", "t%d_total.json" % m)
    check(t["closed"] == t["jobs"] == a["jobs"] and t["bad"] == 0 and fp_of(t["fp"]) == fp_of(a["fp"]),
          "third run at the Cabtaxi(%d) size: the same record fingerprint as the first run" % m)

print("10. First checks at the Cabtaxi(12) size")
Dmax12 = icbrt(4 * N12)
check(Dmax12 == 1929578421 and table_size(K12, Dmax12) == 6354356065503, "limit on d 1,929,578,421 and a table of 6,354,356,065,503 rows")


def own_row(n, s1, t1, s2, t2):
    """The row of a pair of ways: least A (B - A), then least A, over the three ways to pair up x1, y1, -x2, -y2."""
    x1, y1, x2, y2 = (s1 + t1) // 2, (s1 - t1) // 2, (s2 + t2) // 2, (s2 - t2) // 2
    best = None
    for p, q in ((s1, s2), (x1 - x2, y1 - y2), (x1 - y2, y1 - x2)):
        p, q = abs(p), abs(q)
        if p == 0 or q == 0 or p == q:
            continue
        g = gcd(p, q)
        a, b = min(p, q) // g, max(p, q) // g
        key = (a * (b - a), a, b - a)
        if best is None or key < best:
            best = key
    return best


WIN12 = ((N12, 350000000000000000, 128), (12 * 10 ** 26, 300000000000000000, 75), (6 * 10 ** 26, 240000000000000000, 102))
okp, own12, n12pairs = True, {}, 0
for w, (top, width, cnt) in enumerate(WIN12):
    lines = [[int(v) for v in ln.split()] for ln in open(path("prep12", "pairs_w%d.txt" % w))]
    okp &= len(lines) == cnt
    for n, s1, t1, s2, t2 in lines:
        okp &= top - width <= n <= top and s1 != s2 and all(4 * n == s * (s * s + 3 * t * t) and s > 0 and t >= 0 and (s - t) % 2 == 0 for s, t in ((s1, t1), (s2, t2)))
        own12.setdefault(own_row(n, s1, t1, s2, t2), []).append(n)
        n12pairs += n == N12
check(okp and n12pairs == 66, "305 pairs of ways in three windows near N12, each exact; 66 of them are the pairs of the twelve ways of N12")
check(max(k[0] for k in own12) == 193399925652 <= K12 and len(own12) == 287, "every one of those pairs has its own row under the cap 289,433,581,691 (287 rows, largest product 193,399,925,652)")
wr = load("prep12", "window_rows_m12.json")["rows"]
wc = load("prep12", "window_check_m12.json")
tested = [r for r in wr if r["tested"] != "not_run"]
check(sorted((r["A"] * r["d"], r["A"], r["d"]) for r in wr) == sorted(own12) and all(sorted(int(v) for v in r["numbers"]) == sorted(own12[(r["A"] * r["d"], r["A"], r["d"])]) for r in wr)
      and all(r["found"] is True for r in tested) and sum(len(r["numbers"]) for r in tested) == 258 == wc["found_locally"] + wc["found_on_modal"]
      and wc["pairs"] == 305 and wc["over_cap"] == 0 and wc["pairs_not_tested"] == 47,
      "window check at the 12 size: the row list matches the pairs; 258 pairs tested, 258 found, 47 on 35 heavy rows not tested")

print("11. The Cabtaxi(12) scan as prepared")
scan = path("prep12", "scan")
RS18 = "1f45590859209611ff8d5c7ffdebaa362639040a2a1e58698fdd2637e1d4ff99"
with tempfile.TemporaryDirectory() as td:
    out18 = os.path.join(td, "rs18.c")
    r = subprocess.run([sys.executable, os.path.join(scan, "make_rs18.py"), path("rerun", "rs17.c"), out18], capture_output=True, text=True)
    made = open(out18, "rb").read() if r.returncode == 0 else b""
have = open(os.path.join(scan, "rs18.c"), "rb").read()
check(made == have and hashlib.sha256(have).hexdigest() == RS18 and ('"rs18.c": "%s"' % RS18) in open(os.path.join(scan, "cab12.py")).read(),
      "rs18.c is what make_rs18.py writes from rerun/rs17.c, and the driver takes this file by its checksum")
raw = gzip.open(os.path.join(scan, "plan12_modal_v3.json.gz")).read()
P12 = json.loads(raw)
J = P12["jobs"]
check(hashlib.sha256(raw).hexdigest() == "81afdbd4ee5c8c18dc94b9f5a0fca223ff6895214ef6dbeaffd8996107a59c4c"
      and int(P12["N"]) == N12 and P12["K"] == K12 and P12["Dmax"] == Dmax12 and len(J) == 352584,
      "the job list of the scan: its checksum, the limits of the 12 search, 352,584 jobs")
check(hashlib.sha256(b"".join(struct.pack("<5q", *j) for j in J)).hexdigest() == "6bbfac2b4755fd5543c864f29e025ae4811ab076dfc41b12b4da41bef843857e",
      "the job list packed for the driver (five 64-bit integers per job) has the checksum 6bbfac2b...57e")
groups = {}
for alo, ahi, dlo, dhi, parts in J:
    groups.setdefault((alo, ahi), []).append((dlo, dhi))
okt, nxt, pairs12 = True, 1, 0
for (alo, ahi), ds in sorted(groups.items()):
    okt &= alo == nxt and ahi >= alo
    nxt = ahi + 1
    nd = 1
    for dlo, dhi in sorted(ds):
        okt &= dlo == nd and dhi >= dlo
        nd = dhi + 1
    if alo == ahi:
        okt &= nd - 1 == min(K12 // alo, Dmax12) or (len(ds) == 1 and nd - 1 == Dmax12)
    else:
        okt &= len(ds) == 1 and nd - 1 == Dmax12
    a = alo
    while a <= ahi:
        q = K12 // a
        a3 = min(ahi, K12 // q)
        pairs12 += (a3 - a + 1) * min(q, Dmax12)
        a = a3 + 1
okt &= nxt - 1 == K12
check(okt and pairs12 == 6354356065503,
      "the jobs tile the table of rows for 12 exactly: every A once, every d of that A once, 6,354,356,065,503 pairs in all")
split = [j for j in J if j[4] > 1]
check(len(split) == 810 and sum(j[4] for j in split) == 5598 and all(j[0] == j[1] and j[2] == j[3] for j in split),
      "810 jobs are split into 5,598 parts, and each of them is a single row")
okp, nsplit = True, 0
for k in (1, 2, 3):
    runs = load("prep12", "scan", "pilot%d_results.json" % k)["runs"]
    for j in sorted({d["job"] for d in runs if d["part"] >= 0}):
        parts = [d for d in runs if d["job"] == j and d["part"] >= 0]
        whole = [d for d in runs if d["job"] == j and d["part"] < 0]
        if len(whole) != 1 or len(parts) != whole[0]["parts"]:
            okp = False
            continue
        w = whole[0]
        nsplit += 1
        okp &= w["points"] == sum(d["points"] for d in parts) and w["records_written"] == sum(d["records"] for d in parts)
        okp &= max(d["records"] for d in parts) <= w["records"] <= w["records_written"]
        okp &= len({(d["lattices"], d["live_rows"]) for d in parts + [w]}) == 1
check(okp and nsplit == 7,
      "pilots: 7 split rows merged; lattice points add up over the parts, every part saw the same lattices, the merged set is no smaller than any part")

print()
if fails:
    print("FAILED: %d check(s)" % len(fails))
    sys.exit(1)
print("ALL CHECKS PASS")
