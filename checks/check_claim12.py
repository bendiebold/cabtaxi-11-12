#!/usr/bin/env python3
"""check_claim12.py : checks of the Cabtaxi(12) claim that need nothing but this package and plain Python.

    python3 checks/check_claim12.py            about half a minute
    python3 checks/check_claim12.py --all      also recounts, by listing divisors, the ways of all 13,734 numbers with 9+ ways

What it checks (everything is recomputed from the files; nothing is taken from a summary without a sum behind it):
  1. The number and its twelve ways.
  2. The scan: the ledger (one line per job) against the job list, the size of the table, the totals and the fingerprint.
  3. The checks of the stored files (every record file read back, the largest rows computed twice).
  4. The count: every range's result file of both counts, added up here, against the totals; the two counts against each other.
  5. The list of numbers with nine or more ways: every way exact; the only number with twelve ways is the claimed one.
  6. The 89 numbers with eleven or more ways: listing divisors finds exactly the listed ways.
  7. The lists of numbers with four or more ways, if their index is in the package.

What it cannot check: that the scan program finds every solution on a row (that is the Row Theorem, proved in lean/, and the
program, tested in rerun/ and prep12/), and that the cap is right (proved in lean/).  It checks that the run's own books close.
"""
import ast
import gzip
import hashlib
import json
import os
import re
import sys
from math import gcd, isqrt

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RES = os.path.join(ROOT, "cabtaxi12", "results")
N11 = 261858398098545372249216
N12 = 1796086752557922708257372544
K12 = 289433581691
DMAX12 = 1929578421
TABLE12 = 6354356065503
WAYS12 = [(16008393114, -16006056570), (13926511548, -13923423972), (7420826412, -7409938644),
          (1604786607, -1327005999), (1419770364, -1021473060), (1228340652, -385432404),
          (1221136308, -291775932), (1215733050, -91855386), (1202953916, 380972572),
          (1148236614, 655920090), (1096155543, 782425833), (1054219446, 854737002)]
KNOWN = {9: 424910390480793000, 10: 933528127886302221000, 11: N11}
M64 = (1 << 64) - 1
fails = []


def check(cond, what):
    print(("  ok    " if cond else "  FAIL  ") + what)
    if not cond:
        fails.append(what)


def res(name):
    return os.path.join(RES, name)


def add(a, f):
    a[0] += f[0]
    a[1] = (a[1] + f[1]) & M64
    a[2] = (a[2] + f[2]) & M64
    a[3] ^= f[3]


def icbrt(v):
    r = int(round(v ** (1 / 3)))
    while (r + 1) ** 3 <= v:
        r += 1
    while r ** 3 > v:
        r -= 1
    return r


def primes_to(m):
    s = bytearray([1]) * (m + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(m) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(m + 1) if s[i]]


PRIMES = primes_to(10 ** 6)


def factor(n):
    f = {}
    for p in PRIMES:
        if p * p > n:
            break
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    if n > 1:
        # nothing up to 10^6 divides what is left; below 10^12 it is then prime
        assert n < 10 ** 12, "cofactor too large for this simple factoring"
        f[n] = f.get(n, 0) + 1
    return f


def all_ways(n):
    """Every way n = x^3 + y^3 with x >= y: s = x + y divides n, s^3 <= 4n, and (4n/s - s^2)/3 is a square t^2 with s + t even."""
    lim = icbrt(4 * n)
    divs = [1]
    for p, e in factor(n).items():
        cur, pk = list(divs), 1
        for _ in range(e):
            pk *= p
            if pk > lim:
                break
            divs += [d * pk for d in cur if d * pk <= lim]
    out = []
    for s in divs:
        v = 4 * (n // s) - s * s
        if v < 0 or v % 3:
            continue
        t = isqrt(v // 3)
        if t * t != v // 3 or (s + t) % 2:
            continue
        out.append(((s + t) // 2, (s - t) // 2))
    return sorted(out, key=lambda w: w[0] + w[1])


def table_size(K, Dmax):
    tot, A = 0, 1
    while A <= K:
        q = K // A
        A2 = K // q
        tot += (A2 - A + 1) * min(q, Dmax)
        A = A2 + 1
    return tot


def job_pairs(alo, ahi, dlo, dhi):
    """Pairs (A, d) of the table in the job's rectangle: A from alo to ahi, d from dlo to dhi, d <= K12 // A, d <= DMAX12."""
    tot, a = 0, alo
    while a <= ahi:
        q = K12 // a
        a2 = min(ahi, K12 // q)
        top = min(q, DMAX12, dhi)
        if top >= dlo:
            tot += (a2 - a + 1) * (top - dlo + 1)
        a = a2 + 1
    return tot


def fold(d, cap=64):
    out = {}
    for k, v in d.items():
        kk = str(min(int(k), cap))
        out[kk] = out.get(kk, 0) + v
    return out


def ints(d):
    return {int(k): v for k, v in d.items()}


print("1. The number and its twelve ways")
check(N12 == 19 ** 3 * N11, "N12 = 1796086752557922708257372544 = 19^3 * N11")
check(all(x ** 3 + y ** 3 == N12 and x >= y and x + y > 0 for x, y in WAYS12) and len(set(WAYS12)) == 12, "twelve different ways, each exact: x^3 + y^3 = N12")
check(sorted(all_ways(N12)) == sorted(WAYS12), "listing the divisors of N12 finds exactly these twelve ways and no other")

print("2. The scan: 352,584 jobs over the whole table of rows")
J = json.loads(gzip.open(os.path.join(ROOT, "prep12", "scan", "plan12_modal_v3.json.gz")).read())["jobs"]
led = []
for part in ("ledger_1.csv.gz", "ledger_2.csv.gz"):          # one line per job, in two files (jobs 0 .. 175,999 and the rest)
    with gzip.open(res(part), "rt") as f:
        cols = f.readline().strip().split(",")
        for ln in f:
            led.append(ln.strip().split(","))
C = {c: i for i, c in enumerate(cols)}
check(len(led) == len(J) == 352584 and [int(r[0]) for r in led] == list(range(len(J))), "the ledger has one line for each of the 352,584 jobs of the job list, in order")
check(all([int(r[C[k]]) for k in ("Alo", "Ahi", "Dlo", "Dhi", "parts")] == list(j) for r, j in zip(led, J)), "every line names the rectangle of rows of its job")
check(table_size(K12, DMAX12) == TABLE12, "the table of rows has 6,354,356,065,503 pairs (A, d): A d <= 289,433,581,691 and d <= 1,929,578,421")
per_job = all(int(r[C["raw_pairs"]]) == job_pairs(*j[:4]) for r, j in zip(led, J))
tot = {k: sum(int(r[C[k]]) for r in led) for k in ("raw_pairs", "live_rows", "points", "quadruples", "records", "files")}
check(per_job, "every job reports exactly the number of pairs (A, d) of its rectangle")
check(tot["raw_pairs"] == TABLE12, "the jobs' pairs add up to the whole table: 6,354,356,065,503")
fp = [0, 0, 0, 0]
for r in led:
    add(fp, [int(r[C[k]]) for k in ("fp_n", "fp_s1", "fp_s2", "fp_x")])
check(all(r[C["records"]] == r[C["fp_n"]] for r in led) and tot["records"] == fp[0] == 933042863095, "records add up to 933,042,863,095")
S = json.load(open(res("scan_total.json")))
SFP = [S["fp"]["n"], S["fp"]["s1"], S["fp"]["s2"], S["fp"]["x"]]
check(S["jobs"] == S["done"] == len(J) and S["bad"] == 0 and S["missing_first"] == [], "the run's total: 352,584 jobs, all done, none bad, none missing")
check(fp == SFP and all(S[k] == tot[k] for k in ("raw_pairs", "live_rows", "points", "records")), "the lines' sums and fingerprint are the run's total and fingerprint")
whole = sum(1 for j in J if j[4] == 1)
split = [j for j in J if j[4] > 1]

print("3. The stored record files, read back")
V = json.load(open(res("verify_verdict.json")))
check(V["audit_whole_jobs"] == V["audit_ok"] == whole == 351774 and V["audit_nbad"] == 0 and V["audit_ntorn"] == 0 and not V["audit_bad"] and not V["audit_torn"],
      "all 351,774 whole jobs: the stored file has the size and the fingerprint of its ledger line")
check(V["split_rows"] == V["rows_checked"] == V["rows_ok"] == len(split) == 810 and not V["rows_bad"], "the 810 largest rows: merged again from their parts, equal to what is stored")
check(V["parts"] == V["parts_recomputed"] == V["parts_counters_ok"] == V["parts_fp_same"] == sum(j[4] for j in split) == 5598 and V["parts_fp_differ"] == 0
      and not V["parts_counters_bad"] and not V["parts_fp_bad"], "their 5,598 parts: computed a second time, same counters and same fingerprints")

print("4. The count")
T = json.load(open(res("count_total.json")))
T2 = json.load(open(res("count_total2.json")))
A, B = T["stage_a"], T["stage_b"]
H = B["hist"]
cuts_sha = hashlib.sha256(open(res("cuts.bin"), "rb").read()).hexdigest()
cuts = [int(c) for c in json.load(open(res("cuts.json")))["cuts"]]
check(T["complete"] and T["units_done"] == T["units"] and T["ranges_done"] == T["ranges"] == 1024 == len(cuts) + 1 and T["cuts_sha256"] == cuts_sha,
      "first count complete: every unit of files sorted into the 1,024 ranges, every range counted")
check(A["fp_in"] == SFP == A["plan_fp"] and A["files_read"] == A["files_in_plan"] == tot["files"] and A["jobs_with_another_fingerprint"] == 0 and A["repeats"] == 0,
      "what went into the count is the scan: all 294,793 record files, each job with its fingerprint, the same total")
check(A["fp_out"] == B["fp_in"] == SFP and B["repeats"] == 0 and B["unique_records"] == B["records_in"] == tot["records"], "sorting into ranges lost and added nothing (same fingerprint in and out)")
check(B["unresolved"] == 0 and B["bad_records"] == 0 and B["big_groups"] == 0 and T["unresolved"] == [] and json.load(open(res("unresolved.json")))["count"] == 0,
      "no number was left unresolved, no record was bad")
R1 = [json.loads(ln) for ln in gzip.open(res("count_first_by_range.jsonl.gz"), "rt")]
R2 = [json.loads(ln) for ln in gzip.open(res("count_second_by_range.jsonl.gz"), "rt")]
ok = len(R1) == len(R2) == 1024 and all(r["j"] == j and r["cuts_sha256"] == cuts_sha for j, r in enumerate(R1)) and all(r["j"] == j for j, r in enumerate(R2))
bounds = [0] + cuts
ok &= all(int(r["range"][0]) == bounds[j] and (r["range"][1] is None or int(r["range"][1]) == cuts[j]) for j, r in enumerate(R1)) and cuts == sorted(set(cuts))
check(ok, "1,024 result files of each count; the ranges follow one another with no gap from 0 up")
s = {k: sum(r[k] for r in R1) for k in ("records_in", "unique_records", "numbers", "candidates", "unresolved", "bad_records")}
f1, f1in, d_all, d_3 = [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0, 0]
hs = {}
for r in R1:
    add(f1, r["fp"])
    add(f1in, r["fp_in"])
    for D, key in ((d_all, "digest_all"), (d_3, "digest_tau3")):
        D[0] = (D[0] + r[key][0]) & M64
        D[1] = (D[1] + r[key][1]) & M64
        D[2] ^= r[key][2]
    for name, h in r["hist"].items():
        g = hs.setdefault(name, {})
        for k, v in h.items():
            g[k] = g.get(k, 0) + v
check(all(s[k] == B[k] for k in s) and f1 == f1in == SFP and d_all == B["digest_all"] and d_3 == B["digest_tau3"] and all(ints(hs[k]) == ints(H[k]) for k in H),
      "first count: the 1,024 files add up to the totals (records, numbers, candidates, every table, fingerprint, digests)")
s2 = {k: sum(r[k] for r in R2) for k in ("records_in", "unique_records", "numbers", "candidates", "candidates_tau3", "bad_records")}
f2, e_all, e_3 = [0, 0, 0, 0], [0, 0, 0], [0, 0, 0]
P2, W2, WA2 = {}, {}, {}
for r in R2:
    add(f2, r["fp"])
    for D, key in ((e_all, "digest_all"), (e_3, "digest_tau3")):
        D[0] = (D[0] + r[key][0]) & M64
        D[1] = (D[1] + r[key][1]) & M64
        D[2] ^= r[key][2]
    for src, dst in ((r["pairs_per_number"], P2), (r["seen_ways_per_number"], W2), (r["ways_all"], WA2)):
        for k, v in src.items():
            dst[k] = dst.get(k, 0) + v
check(all(s2[k] == T2[k] for k in s2) and f2 == T2["fp"] == SFP and e_all == T2["digest_all"] and e_3 == T2["digest_tau3"],
      "second count: its 1,024 files add up to its totals")
check(s2["numbers"] == s["numbers"] and s2["candidates"] == s["candidates"] and s2["unique_records"] == s["unique_records"] and e_all == d_all and e_3 == d_3 and f2 == f1,
      "second count = first count: records, numbers, candidates, fingerprint, and the digests over every candidate with its ways")
w1 = dict(H["ways_tau3"])
for k, v in H["ways_tau2"].items():
    w1[k] = w1.get(k, 0) + v
check(ints(WA2) == ints(w1) == ints(T2["hist"]["ways_all"]) and ints(W2) == ints(H["seen_ways_per_number"]), "second count = first count: numbers by exact number of ways, numbers by ways seen")
differ = [j for j, r in enumerate(R2) if not r["same"]]
only_cap = True
for j in differ:
    d = R2[j]["diff"]
    m = re.match(r"^pairs per number: second count (\{.*?\}), first count (\{.*\})$", d[0]) if len(d) == 1 else None
    if not m:
        only_cap = False
        continue
    a, b = ast.literal_eval(m.group(1)), ast.literal_eval(m.group(2))
    only_cap &= a != b and fold(a) == fold(b) and any(int(k) > 64 for k in a) and a == R2[j]["pairs_per_number"] and b == R1[j]["hist"]["pairs_per_number"]
check(T2["complete"] and T2["ranges_done"] == 1024 and T2["ranges_same"] == 1024 - len(differ) and [x[0] for x in T2["differences"]] == differ,
      "the second count compared itself with the first on every range: equal in every item on %d of 1,024" % (1024 - len(differ)))
check(differ == [1023] and only_cap and fold(P2) == fold(H["pairs_per_number"]) and ints(P2).get(66) == 1,
      "the one range that differs (the last) differs in one table label only: the first count's program files 64 or more pair records under 64, and N12 has 66")
check(sum(P2.values()) == s2["numbers"] and sum(int(k) * v for k, v in P2.items()) == s2["unique_records"] and sum(W2.values()) == s2["numbers"],
      "the tables close: numbers by pair records add up to all numbers, and pair records times numbers add up to all 933,042,863,095 records")

print("5. The numbers with nine or more ways")
TOP = json.load(open(res("nine_or_more_ways.json")))
rows = []
exact = True
for ln in TOP["top"]:
    w = ln.split()
    n, k = int(w[0]), int(w[1])
    ws = [((int(a) + int(b)) // 2, (int(a) - int(b)) // 2) for a, b in zip(w[5::2], w[6::2])]
    exact &= len(ws) == k == len(set(ws)) and all((int(a) + int(b)) % 2 == 0 for a, b in zip(w[5::2], w[6::2])) and all(x ** 3 + y ** 3 == n and x >= y and x + y > 0 for x, y in ws)
    exact &= 0 < n <= N12
    rows.append((n, k, ws))
by = {}
for n, k, _ in rows:
    by[k] = by.get(k, 0) + 1
check(exact and len(rows) == TOP["count"] == 13734 == len({n for n, _, _ in rows}), "13,734 different numbers, none above N12; every listed way is exact, and each number has as many ways listed as stated")
check(by == {9: 12452, 10: 1193, 11: 88, 12: 1} and all(by[k] == ints(w1)[k] == ints(WA2)[k] for k in by) and max(ints(w1)) == 12,
      "12,452 with nine ways, 1,193 with ten, 88 with eleven, 1 with twelve: the same in the list and in the tables of both counts")
union = sorted(ln for r in R1 for ln in r["top"])
check(union == sorted(TOP["top"]) and all(bounds[j] <= int(ln.split()[0]) and (j == 1023 or int(ln.split()[0]) < cuts[j]) for j, r in enumerate(R1) for ln in r["top"]),
      "the list is the ranges' lists put together, each number in its own range")
t2 = sorted((int(x.split()[0]), int(x.split()[1]), tuple(int(y) for y in x.split()[2:])) for r in R2 for x in r["top"])
t1 = sorted((int(x.split()[0]), int(x.split()[1]), tuple(int(y) for y in x.split()[5:])) for x in TOP["top"])
check(t1 == t2, "the second count lists the same 13,734 numbers with the same ways")
twelve = [(n, ws) for n, k, ws in rows if k >= 12]
check(len(twelve) == 1 and twelve[0][0] == N12 and sorted(twelve[0][1]) == sorted(WAYS12), "EXACTLY ONE NUMBER HAS TWELVE OR MORE WAYS: N12, with the twelve ways of part 1")
for m in (9, 10, 11):
    check(min(n for n, k, _ in rows if k >= m) == KNOWN[m], "the smallest listed number with %d or more ways is the known Cabtaxi(%d) = %d" % (m, m, KNOWN[m]))
old = json.load(open(os.path.join(ROOT, "cabtaxi12", "count", "rehearsal", "nine_or_more_ways.json")))["top"]
key = lambda x: (int(x.split()[0]), int(x.split()[1]), tuple(sorted(zip(map(int, x.split()[5::2]), map(int, x.split()[6::2])))))
check(len(old) == 621 and sorted(key(x) for x in old) == sorted(key(x) for x in TOP["top"] if int(x.split()[0]) <= N11),
      "up to Cabtaxi(11) the list holds the same 621 numbers, with the same ways, as the count of the search for 11")
X0 = 99040086475670925155950366
check(X0 ** 4 * 4 <= 27 * K12 ** 9 < (X0 + 1) ** 4 * 4 and {m: sum(1 for n, k, _ in rows if k == m and n <= X0) for m in (9, 10, 11)} == {9: 4633, 10: 419, 11: 21},
      "below X0 = 99040086475670925155950366 (every pair of ways is in the table there): 4,633 numbers with nine ways, 419 with ten, 21 with eleven")
txt = open(res("third_count.txt")).read()
check("numbers checked: 13734" in txt and "RESULT: every listed number has exactly the listed ways" in txt, "the stored output of the third count (third_count.py, with sympy) says the same")

print("6. The 89 numbers with eleven or more ways")
cert = json.load(open(res("certificate_m12_11plus.json")))["numbers"]
want = sorted((n, sorted(ws)) for n, k, ws in rows if k >= 11)
check(len(cert) == 89 and sorted((int(e["n"]), sorted(map(tuple, e["pairs"]))) for e in cert) == want and [e["ways"] for e in cert].count(11) == 88,
      "the certificate holds the 88 numbers with eleven ways and N12, with the ways of the list")
check(all(sorted(all_ways(int(e["n"]))) == sorted(map(tuple, e["pairs"])) for e in cert), "listing divisors finds exactly the listed ways of each of the 89 numbers, and no other")
cubes = sorted(round((int(e["n"]) // N11) ** (1 / 3)) for e in cert if int(e["n"]) % N11 == 0 and int(e["n"]) != N12)
check(cubes == list(range(1, 19)) and all(int(e["n"]) != N11 * 19 ** 3 or e["ways"] == 12 for e in cert), "among them N11 times 1^3, 2^3, ..., 18^3; N11 times 19^3 is N12")
if "--all" in sys.argv:
    check(all(sorted(all_ways(n)) == sorted(ws) for n, k, ws in rows), "listing divisors finds exactly the listed ways of all 13,734 numbers")

print("7. The lists of numbers with four or more ways")
idx = res("dataset_index.json")
if os.path.exists(idx):
    I = json.load(open(idx))
    want4 = {k: v for k, v in ints(w1).items() if k >= 4}
    check(I["ranges_done"] == I["ranges"] == 1024 and I["equals_count"] is True and I["unresolved_not_listed"] == 0 and ints(I["by_ways"]) == want4 and I["lines"] == sum(want4.values()),
          "the written-out list has one line for every counted number with four or more ways: %d lines" % I["lines"])
    for name in ("list_ways5plus.json", "list_ways5plus_primitive.json"):
        if os.path.exists(res(name)):
            L = json.load(open(res(name)))
            prim = L["primitive"]
            wantk = {k: v for k, v in (ints(I["primitive_by_ways"]) if prim else want4).items() if k >= 5}
            check(ints(L["by_ways"]) == wantk and L["lines"] == sum(wantk.values()), "%s: %d lines, by number of ways as in the index" % (name, L["lines"]))
    lf = os.path.join(os.path.dirname(RES), "dataset", "cabtaxi12_ways5plus_primitive.txt.gz")
    if os.path.exists(lf) and os.path.exists(res("list_ways5plus_primitive.json")):
        import gzip, hashlib
        L = json.load(open(res("list_ways5plus_primitive.json")))
        hz = hashlib.sha256(open(lf, "rb").read()).hexdigest()
        ht = hashlib.sha256(); nl = 0; byk = {}; good = True; last = 0; first = None
        for ln in gzip.open(lf, "rb"):
            ht.update(ln); w = ln.split(); nl += 1
            n, k, g = int(w[0]), int(w[1]), int(w[2])
            xy = list(map(int, w[6:]))
            ws = list(zip(xy[0::2], xy[1::2]))
            gg = 0
            for x, y in ws:
                gg = gcd(gg, gcd(abs(x), abs(y)))
            if not (n > last and g == 1 and gg == 1 and k >= 5 and len(ws) == k and len(set(ws)) == k and all(x >= y and x ** 3 + y ** 3 == n for x, y in ws)):
                good = False
            last = n; byk[k] = byk.get(k, 0) + 1
            if first is None: first = n
        check(hz == L["gz_sha256"] and ht.hexdigest() == L["text_sha256"] and nl == L["lines"] == 168743, "the file of the 168,743 primitive numbers with five or more ways has the stored checksums")
        check(good and byk == ints(L["by_ways"]) and first == 6017193 and last == N12,
              "every line of it: the listed ways are different, each gives its number, there are as many as stated, no common factor; first line Cabtaxi(5), last line N12")
        lf11 = os.path.join(os.path.dirname(lf), "cabtaxi11_ways5plus_primitive.txt.gz")
        if os.path.exists(lf11):
            def upto(path, nmax):
                d = {}
                for ln in gzip.open(path, "rt"):
                    w = ln.split()
                    if int(w[0]) > nmax:
                        break
                    xy = list(map(int, w[6:]))
                    d[int(w[0])] = (int(w[1]), tuple(sorted(zip(xy[0::2], xy[1::2]))))
                return d
            a11, a12 = upto(lf11, N11), upto(lf, N11)
            check(len(a11) == 39612 and a11 == a12, "up to Cabtaxi(11) it holds the same 39,612 numbers, each with the same ways, as the list made from the search for 11")
else:
    print("  (no dataset_index.json in this copy of the package)")

print()
if fails:
    print("FAILED: %d of the checks" % len(fails))
    sys.exit(1)
print("ALL CHECKS PASSED")
