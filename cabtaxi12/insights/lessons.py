#!/usr/bin/env python3
# lessons.py : the numbers behind the write-up's section "Lessons from the two searches" and behind the
# paragraphs on small rows in section 7(b).  Reads only files of this package.  Standard library only.
#
#   python3 lessons.py            prints the report and writes lessons.txt and lessons.json beside this file
#
# Part 1  the job ledgers of the two searches: where the processor-hours went, and how the work grew from 11 to 12
# Part 2  the pass over all pair records: pairs by the size of their own row
# Part 3  every listed number with five or more ways: the row size at which it would be caught, sets of ways
#         that are pairwise far, and the scaled-cover lemma checked on the data
# Part 4  the best known numbers with 13 to 17 ways (published upper bounds), treated the same way
import csv, gzip, json, math, os, sys, time
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
C12 = os.path.dirname(HERE)                       # cabtaxi12/
ROOT = os.path.dirname(C12)                       # the package
OUT = []
def say(s=""):
    print(s); OUT.append(s)

N11 = 261858398098545372249216
N12 = 1796086752557922708257372544
K12 = 289433581691
X0 = 99040086475670925155950366
# constants of the Cap Theorem (write-up, table of C_r)
C = {2: 0.8088261, 3: 0.5647847, 4: 0.4526417, 5: 0.3694243, 6: 0.3178907, 7: 0.2836535, 8: 0.2595259,
     9: 0.2408251, 10: 0.2231077, 11: 0.2080211, 12: 0.1956982}
RES = {}

# ------------------------------------------------------------------------------------------------ Part 1
def nnls3(rows):
    """least squares y ~ a x1 + b x2 + c x3 with a, b, c >= 0: the best of the seven subsets of variables"""
    best = None
    for mask in range(1, 8):
        idx = [k for k in range(3) if mask >> k & 1]
        m = len(idx)
        G = [[0.0] * m for _ in range(m)]; v = [0.0] * m
        for x, y in rows:
            for a in range(m):
                v[a] += x[idx[a]] * y
                for b in range(m): G[a][b] += x[idx[a]] * x[idx[b]]
        # solve G c = v by elimination with pivoting
        A = [G[a][:] + [v[a]] for a in range(m)]
        ok = True
        for col in range(m):
            p = max(range(col, m), key=lambda r: abs(A[r][col]))
            if abs(A[p][col]) < 1e-300: ok = False; break
            A[col], A[p] = A[p], A[col]
            for r in range(m):
                if r != col:
                    f = A[r][col] / A[col][col]
                    for cc in range(col, m + 1): A[r][cc] -= f * A[col][cc]
        if not ok: continue
        co = [A[a][m] / A[a][a] for a in range(m)]
        if min(co) < 0: continue
        full = [0.0, 0.0, 0.0]
        for a in range(m): full[idx[a]] = co[a]
        res = sum((y - sum(full[k] * x[k] for k in range(3))) ** 2 for x, y in rows)
        if best is None or res < best[0]: best = (res, full)
    return best[1]

def part1():
    say("PART 1. THE JOB LEDGERS")
    led = []
    for name in ("ledger_1.csv.gz", "ledger_2.csv.gz"):
        with gzip.open(os.path.join(C12, "results", name), "rt") as f:
            for r in csv.DictReader(f):
                led.append((int(r["Alo"]), int(r["Ahi"]), int(r["Dlo"]), int(r["Dhi"]), int(r["live_rows"]),
                            int(r["lattices_E"]) + int(r["lattices_C"]), int(r["pruned"]), int(r["points"]),
                            int(r["records"]), float(r["user_s"])))
    hours = sum(r[9] for r in led) / 3600
    recs = sum(r[8] for r in led); live = sum(r[4] for r in led); lat = sum(r[5] for r in led)
    pruned = sum(r[6] for r in led); pts = sum(r[7] for r in led)
    say("search for 12: jobs %d, processor-hours %.1f, records %d" % (len(led), hours, recs))
    say("  rows solved %d, lattices %.4e (%.0f a row), skipped by the tree test %.1f%%, lattice points %.4e"
        % (live, lat, lat / live, 100 * pruned / lat, pts))
    DMAX = max(r[3] for r in led)
    say("  by size of A (decade of the middle of a job's range): hours, share of hours, share of records")
    dec = {}
    for r in led:
        k = int(math.floor(math.log10(math.sqrt(r[0] * r[1]))))
        d = dec.setdefault(k, [0.0, 0]); d[0] += r[9] / 3600; d[1] += r[8]
    byA = []
    for k in sorted(dec):
        say("    A ~ 1e%-2d %10.0f h  %5.1f%%  %9.4f%%" % (k, dec[k][0], 100 * dec[k][0] / hours, 100 * dec[k][1] / recs))
        byA.append([k, round(dec[k][0], 1), dec[k][1]])
    h7 = sum(dec[k][0] for k in dec if k >= 7); r7 = sum(dec[k][1] for k in dec if k >= 7)
    h9 = sum(dec[k][0] for k in dec if k >= 9); r9 = sum(dec[k][1] for k in dec if k >= 9)
    h5 = sum(dec[k][0] for k in dec if k < 5); r5 = sum(dec[k][1] for k in dec if k < 5)
    say("  A below 1e5: %.1f%% of the hours, %.2f%% of the records" % (100 * h5 / hours, 100 * r5 / recs))
    say("  A from 1e7: %.1f%% of the hours, %.4f%% of the records;  A from 1e9: %.0f hours, %d records" % (100 * h7 / hours, 100 * r7 / recs, h9, r9))
    say("  hours in jobs that lie wholly on rows with A d <= P, and in all jobs that touch such rows:")
    bounds = []
    for P in (36, 392, 1308, 7320, 10000, 100000, 1000000):
        lo = hi = 0.0
        for a0, a1, d0, d1, *_rest in led:
            u = _rest[-1]
            dcap = min(d1, K12 // a0)
            pmax = max(a1 * min(d1, max(1, K12 // a1)), a0 * dcap)
            if pmax <= P: lo += u
            if a0 * d0 <= P: hi += u
        say("    P = %9d: %8.0f to %8.0f hours (%.1f%% to %.1f%%)" % (P, lo / 3600, hi / 3600, 100 * lo / 3600 / hours, 100 * hi / 3600 / hours))
        bounds.append([P, round(lo / 3600, 1), round(hi / 3600, 1)])
    # set-up against points: one fit over all jobs, seconds ~ a rows + b lattices built + c points, no negative term
    rows = [((r[4], r[5] - r[6], r[7]), r[9]) for r in led if r[9] > 0]
    co = nnls3(rows)
    parts = [co[0] * live, co[1] * (lat - pruned), co[2] * pts]
    tot = sum(parts)
    say("  fit of a job's seconds: %.3g s a row + %.3g s a lattice built + %.3g ns a point; the three terms give %.0f, %.0f and %.0f hours"
        % (co[0], co[1], co[2] * 1e9, parts[0] / 3600, parts[1] / 3600, parts[2] / 3600))
    say("  so about %.0f%% of the time is set-up of rows and lattices and about %.0f%% is the points (fit total %.0f hours against %.0f)"
        % (100 * (parts[0] + parts[1]) / tot, 100 * parts[2] / tot, tot / 3600, hours))
    # the search for 11 with the same program family (third run, rs17)
    h11 = 0.0
    with open(os.path.join(ROOT, "rerun", "t11_ledger.csv")) as f:
        for r in csv.DictReader(f): h11 += float(r["user_s"])
    h11 /= 3600
    one11 = {}; rec11 = 0
    with open(os.path.join(ROOT, "results", "m11", "chunks_m11.csv")) as f:
        for r in csv.DictReader(f):
            rec11 += int(r["unique_records"])
            if r["Alo"] == r["Ahi"] and r["Dlo"] == r["Dhi"] and r["live_rows"] == "1":
                one11[(int(r["Alo"]), int(r["Dlo"]))] = int(r["points"])
    rN = N12 / N11
    e_h = math.log(hours / h11) / math.log(rN); e_r = math.log(recs / rec11) / math.log(rN)
    say("from 11 to 12: the bound grew %.0f times; processor-hours %.1f -> %.1f (x%.1f, the power %.3f of the bound); records x%.1f (power %.3f)"
        % (rN, h11, hours, hours / h11, e_h, recs / rec11, e_r))
    ex = []; p11 = p12 = 0
    for a0, a1, d0, d1, lv, *_r in led:
        if a0 == a1 and d0 == d1 and lv == 1 and (a0, d0) in one11 and one11[(a0, d0)] > 0:
            ex.append(math.log(_r[2] / one11[(a0, d0)]) / math.log(rN)); p11 += one11[(a0, d0)]; p12 += _r[2]
    ex.sort()
    say("  the same single row in both searches (%d rows): lattice points x%.1f; power of the bound: median %.4f, least %.4f, largest %.4f"
        % (len(ex), p12 / p11, ex[len(ex) // 2], ex[0], ex[-1]))
    N13 = 116776387 * 13818168 ** 3
    r13 = N13 / N12
    say("a search for 13 at the published bound (%.1f times N12), scaled with these powers: about %.0f times the hours of the search for 12 (%.2e), about %.1e records"
        % (r13, r13 ** e_h, hours * r13 ** e_h, recs * r13 ** e_r))
    say("  its small rows alone: x%.1f; rows with A d <= 10,000: about %.0f to %.0f hours" % (r13 ** 0.5, bounds[4][1] * r13 ** 0.5, bounds[4][2] * r13 ** 0.5))
    RES["ledger"] = {"jobs": len(led), "hours": round(hours, 1), "records": recs, "rows": live, "lattices": lat, "pruned": pruned, "points": pts,
                     "by_decade_of_A": byA, "hours_by_row_product_bounds": bounds, "fit_seconds": co,
                     "share_setup": (parts[0] + parts[1]) / tot, "share_points": parts[2] / tot,
                     "hours_11_third_run": round(h11, 1), "power_hours": e_h, "power_records": e_r,
                     "single_rows": len(ex), "single_row_power_median": ex[len(ex) // 2],
                     "scale_13_hours": hours * r13 ** e_h, "scale_13_records": recs * r13 ** e_r,
                     "small_rows_13_hours": [bounds[4][1] * r13 ** 0.5, bounds[4][2] * r13 ** 0.5]}

# ------------------------------------------------------------------------------------------------ Part 2
def part2():
    say(""); say("PART 2. PAIRS BY THE SIZE OF THEIR OWN ROW (pass over all pair records)")
    ps = json.load(open(os.path.join(C12, "results", "pair_stats_total.json")))
    th = {(b, t): c for b, t, c in ps["TH"]}
    t1 = th[(1, K12)]; t0 = th[(0, K12)]
    assert t0 + t1 == ps["records"]
    say("pairs of numbers up to X0 (every pair is on record): %d; above X0: %d" % (t1, t0))
    out = []
    for t in (36, 392, 1308, 7320, 10000, 100000, 10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9, 10 ** 10, 10 ** 11):
        say("  own row <= %12d: %7.3f%% of the pairs up to X0, %7.3f%% of those above" % (t, 100 * th[(1, t)] / t1, 100 * th[(0, t)] / t0))
        out.append([t, th[(1, t)], th[(0, t)]])
    RES["pairs_by_own_row"] = {"up_to_X0": t1, "above_X0": t0, "table": out}

# ------------------------------------------------------------------------------------------------ Part 3
def own_row(w1, w2):
    """least A (B - A) over the three pairings; A : B is the ratio of the two pair sums in lowest terms"""
    x1, y1 = w1; x2, y2 = w2
    best = None
    for p, q in ((x1 + y1, x2 + y2), (x1 - x2, y1 - y2), (x1 - y2, y1 - x2)):
        p = abs(p); q = abs(q); g = gcd(p, q)
        a, b = p // g, q // g
        if a > b: a, b = b, a
        v = a * (b - a)
        if best is None or v < best: best = v
    return best

def weights(ways):
    m = len(ways); W = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            W[i][j] = W[j][i] = own_row(ways[i], ways[j])
    return W

def caps(W):
    """least cap at which the pairs with own row <= cap have cover number at least 1, 2, 3"""
    m = len(W); E = [(W[i][j], i, j) for i in range(m) for j in range(i + 1, m)]
    c1 = min(e[0] for e in E)
    c2 = max(min(w for w, i, j in E if i != u and j != u) for u in range(m))
    c3 = 0
    for u in range(m):
        for v in range(u + 1, m):
            mn = min(w for w, i, j in E if i != u and j != u and i != v and j != v)
            if mn > c3: c3 = mn
    return c1, c2, c3

def far_set(W, R):
    """size of the largest set of ways no two of which lie on a row with product <= R"""
    m = len(W); adj = [0] * m
    for i in range(m):
        for j in range(m):
            if i != j and W[i][j] > R: adj[i] |= 1 << j
    best = [1]
    def rec(cand, size):
        if size > best[0]: best[0] = size
        while cand:
            if size + bin(cand).count("1") <= best[0]: return
            i = cand.bit_length() - 1; cand &= ~(1 << i)
            rec(cand & adj[i], size + 1)
    rec((1 << m) - 1, 0)
    return best[0]

def divisors_of(c):
    ds = [1]; x = c; p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0: x //= p; e += 1
            ds = [d * p ** k for d in ds for k in range(e + 1)]
        p += 1 if p == 2 else 2
    if x > 1: ds = [d * x ** k for d in ds for k in range(2)]
    return ds

def scaled_cover(n, ways):
    """Scaled-cover lemma: if L >= 4 ways of n are all divisible by g, then with r = min(L - 2, 12) the number
    has cover number at least 3 on the rows with A d <= C_r (n / g^3)^(4/9).  Returns the least such bound."""
    cont = [gcd(x, y) for x, y in ways]; best = None; arg = None; seen = set()
    for c in set(cont):
        for g in divisors_of(c):
            if g in seen: continue
            seen.add(g)
            L = sum(1 for cc in cont if cc % g == 0)
            if L >= 4:
                r = min(L - 2, 12); val = C[r] * (n // g ** 3) ** (4 / 9)
                if best is None or val < best: best, arg = val, (g, L)
    return best, arg, cont

def q(vals, p):
    s = sorted(vals); return s[min(len(s) - 1, int(p * len(s)))]

def part3():
    say(""); say("PART 3. EVERY LISTED NUMBER WITH FIVE OR MORE WAYS (primitive numbers; a multiple has the same rows)")
    top = json.load(open(os.path.join(C12, "results", "nine_or_more_ways.json")))["top"]
    v = top[0].split(); n = int(v[0]); st = list(map(int, v[5:]))
    ways = [((st[2 * i] + st[2 * i + 1]) // 2, (st[2 * i] - st[2 * i + 1]) // 2) for i in range(int(v[1]))]
    assert n == N12 and all(x ** 3 + y ** 3 == n for x, y in ways)
    c1, c2, c3 = caps(weights(ways))
    say("self-test on N12: least own-row product %d, least cap with cover number 2: %d, with cover number 3: %d" % (c1, c2, c3))
    assert (c1, c3) == (3, 36)
    curve = {}
    with gzip.open(os.path.join(C12, "dataset", "cabtaxi12_ways5plus_primitive_curves.txt.gz"), "rt") as f:
        for line in f:
            a = line.split(); curve[int(a[0])] = (int(a[1]), int(a[2]))
    rows = []; pairs = 0; viol_pair = 0; viol_cover = 0; worst_pair = 0.0; with_bound = 0
    with gzip.open(os.path.join(C12, "dataset", "cabtaxi12_ways5plus_primitive.txt.gz"), "rt") as f:
        for line in f:
            v = line.split(); n = int(v[0]); m = int(v[1]); xy = list(map(int, v[6:]))
            ways = [(xy[2 * i], xy[2 * i + 1]) for i in range(m)]
            assert len(ways) == m and all(x ** 3 + y ** 3 == n for x, y in ways)
            W = weights(ways); c1, c2, c3 = caps(W)
            # the lemma for a pair, in whole numbers: 27 w^9 g^12 <= 4 n^4, where g divides all four numbers
            n4 = 4 * n ** 4
            for i in range(m):
                for j in range(i + 1, m):
                    g = gcd(gcd(ways[i][0], ways[i][1]), gcd(ways[j][0], ways[j][1]))
                    lhs = 27 * W[i][j] ** 9 * g ** 12
                    pairs += 1
                    if lhs > n4: viol_pair += 1
                    elif g > 1:
                        ratio = W[i][j] / (C[2] * (n // g ** 3) ** (4 / 9))
                        if ratio > worst_pair: worst_pair = ratio
            sc, arg, cont = scaled_cover(n, ways)
            if sc is not None:
                with_bound += 1
                if c3 > sc * (1 + 1e-9): viol_cover += 1
            rows.append((n, m, c1, c2, c3, far_set(W, 10 ** 4), far_set(W, 10 ** 6), sc, arg, max(cont)))
    say("numbers read: %d; pairs of ways: %d" % (len(rows), pairs))
    say("lemma for a pair (own row <= 0.8089 (n / g^3)^(4/9), g the common factor of the four numbers), checked in whole numbers: %d failures; "
        "for pairs with g > 1 the bound is reached to at most %.4f" % (viol_pair, worst_pair))
    say("scaled-cover lemma (four or more ways sharing a factor): bound defined for %d numbers; cover number 3 later than the bound: %d failures" % (with_bound, viol_cover))
    assert viol_pair == 0 and viol_cover == 0
    tabs = {}
    for name, sel in (("up to X0 = 9.9e25, where the list is complete", lambda r: r[0] <= X0), ("all listed, up to N12", lambda r: True)):
        say(""); say("least cap with cover number 3, by number of ways (" + name + ")")
        say("  ways  numbers        median           90%           99%          largest | largest set of pairwise far ways: at 10^4, at 10^6")
        t = []
        for m in range(5, 13):
            R = [r for r in rows if r[1] == m and sel(r)]
            if not R: continue
            c3s = [r[4] for r in R]
            say("  %4d %8d %13d %13d %13d %16d | %d, %d" % (m, len(R), q(c3s, .5), q(c3s, .9), q(c3s, .99), max(c3s), max(r[5] for r in R), max(r[6] for r in R)))
            t.append([m, len(R), q(c3s, .5), q(c3s, .9), q(c3s, .99), max(c3s), max(r[5] for r in R), max(r[6] for r in R), max(r[2] for r in R)])
        tabs[name] = t
    below = [r for r in rows if r[0] <= X0]
    say(""); say("numbers up to X0 by the largest set of ways that are pairwise far (complete for five or more ways)")
    fs = {}
    for R_, idx in ((10 ** 4, 5), (10 ** 6, 6)):
        cnt = {}
        for r in below: cnt[r[idx]] = cnt.get(r[idx], 0) + 1
        line = "  far = no row with product <= %d: " % R_ + ", ".join("%d ways: %d numbers" % (k, cnt[k]) for k in sorted(cnt))
        say(line)
        fs[R_] = {k: cnt[k] for k in sorted(cnt)}
        for k in (5, 6, 7, 8):
            by = {}
            for r in below:
                if r[idx] >= k: by[r[1]] = by.get(r[1], 0) + 1
            say("     a far set of %d or more: %d numbers; by their number of ways %s" % (k, sum(by.values()), dict(sorted(by.items()))))
    say(""); say("the number of each kind whose smallest own-row product is largest (every pair of its ways is far)")
    exs = []
    for m in range(5, 13):
        R = [r for r in rows if r[1] == m]
        r = max(R, key=lambda r: r[2]); M, z = curve[r[0]]
        say("  %2d ways: n = %d = %d x %d^3; least own-row product %d; cover number 3 from cap %d" % (m, r[0], M, z, r[2], r[4]))
        exs.append([m, str(r[0]), str(M), z, r[2], r[4]])
    say(""); say("scaled-cover bound, numbers with 8 to 12 ways (all listed)")
    sc_t = []
    for m in range(8, 13):
        R = [r for r in rows if r[1] == m]
        have = sorted(r[7] for r in R if r[7] is not None)
        sh = lambda t: 100 * sum(1 for v in have if v <= t) / len(R)
        say("  %2d ways: %5d numbers; bound: median %.0f, largest %.0f; at most 10^4: %.1f%%, 10^5: %.1f%%, 10^6: %.1f%%, 10^7: %.1f%%; largest cap really needed %d"
            % (m, len(R), have[len(have) // 2], have[-1], sh(1e4), sh(1e5), sh(1e6), sh(1e7), max(r[4] for r in R)))
        sc_t.append([m, len(R), have[len(have) // 2], have[-1], sh(1e4), sh(1e5), sh(1e6), sh(1e7), max(r[4] for r in R)])
    RES["small_rows"] = {"numbers": len(rows), "pairs": pairs, "pair_lemma_failures": viol_pair, "cover_lemma_failures": viol_cover,
                         "cap_for_cover_3_by_ways": tabs, "far_sets_up_to_X0": fs, "all_far_examples": exs, "scaled_cover_by_ways": sc_t}

# ------------------------------------------------------------------------------------------------ Part 4
def icbrt(v):
    r = int(round(v ** (1 / 3)))
    while r ** 3 > v: r -= 1
    while (r + 1) ** 3 <= v: r += 1
    return r

def all_ways(n):
    """every way of n, from its factorisation (n must be a small core times a smooth cube: trial division)"""
    f = {}; x = n; p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0: x //= p; e += 1
            f[p] = e
        p += 1 if p == 2 else 2
        if p > 3000000: raise ValueError("a prime factor beyond trial division")
    if x > 1: f[x] = f.get(x, 0) + 1
    lim = icbrt(4 * n); ds = [1]
    for p, e in f.items():
        ds = [d * p ** k for d in ds for k in range(e + 1) if d * p ** k <= lim]
    out = []
    for s in ds:
        q4 = 4 * n // s - s * s
        if q4 <= 0 or q4 % 3: continue
        t2 = q4 // 3; t = isqrt(t2)
        if t * t != t2 or (s - t) % 2: continue
        x_, y_ = (s + t) // 2, (s - t) // 2
        assert x_ ** 3 + y_ ** 3 == n
        out.append((x_, y_))
    return out

def part4():
    say(""); say("PART 4. THE BEST KNOWN NUMBERS WITH 13 TO 17 WAYS (published upper bounds; write-up, section 7c)")
    assert len(all_ways(N12)) == 12
    known = {13: 308110458144384714689809795584, 14: 3424462108508996825708504669331456,
             15: 119860206095954108554485737248700928, 16: 822121153612149230575217671788839665152,
             17: 228528345587492406268587814296067158147072}
    t = []
    for k, n in known.items():
        ways = all_ways(n); assert len(ways) == k
        W = weights(ways); c1, c2, c3 = caps(W); sc, arg, cont = scaled_cover(n, ways)
        zs = sorted(max(cont) // c for c in cont)
        say("  %d ways: least own-row product %d; cover number 2 from cap %d, cover number 3 from cap %d; largest far set at 10^4: %d, at 10^6: %d;"
            % (k, c1, c2, c3, far_set(W, 10 ** 4), far_set(W, 10 ** 6)))
        say("      scaled-cover bound %.0f (%d ways share the factor %d); cap of a full search with C_11: %.3e; denominators of its points %s"
            % (sc, arg[1], arg[0], C[11] * n ** (4 / 9), zs))
        t.append([k, str(n), c1, c2, c3, far_set(W, 10 ** 4), far_set(W, 10 ** 6), sc, arg[1], arg[0], C[11] * n ** (4 / 9), zs])
    RES["best_known_13_to_17"] = t

if __name__ == "__main__":
    t0 = time.time()
    part1(); part2(); part3(); part4()
    say(""); say("done in %.0f s" % (time.time() - t0))
    with open(os.path.join(HERE, "lessons.txt"), "w") as f: f.write("\n".join(OUT[:-1]) + "\n")
    with open(os.path.join(HERE, "lessons.json"), "w") as f: json.dump(RES, f, indent=1)
