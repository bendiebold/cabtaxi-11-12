#!/usr/bin/env python3
"""insights1.py : first look at the structure of the Cabtaxi(12) results, from files that are in the package.
1. Curves: the cube-free part M of every number with nine or more ways (n = M k^3), and the primitive points seen on each curve.
2. Rows: the own row of every pair of ways of those numbers, against the cap and against n^(4/9); the least cap at which a
   number would still have cover number 2 or 3.
3. Upper bounds for more ways: on a curve, the ways of M j^3 are the primitive points whose z divides j; search the least j.
4. Census at the count's 1,024 cut points: numbers by ways seen, cumulative; growth exponents below X0.
Writes insights1.json next to itself and prints a summary."""
import gzip, json, os, sys, time, heapq
from math import gcd, isqrt, log, log10

OUT = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(os.path.dirname(OUT), "results") + os.sep
N11 = 261858398098545372249216
N12 = 1796086752557922708257372544
K12 = 289433581691
X0 = 99040086475670925155950366
t00 = time.time()


def primes_to(m):
    s = bytearray([1]) * (m + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(m) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(m + 1) if s[i]]


PR = primes_to(10 ** 6)


def factor(n):
    f = {}
    for p in PR:
        if p * p > n:
            break
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    if n > 1:
        assert n < 10 ** 12
        f[n] = f.get(n, 0) + 1
    return f


def icbrt(v):
    r = int(round(v ** (1 / 3)))
    while (r + 1) ** 3 <= v:
        r += 1
    while r ** 3 > v:
        r -= 1
    return r


def all_ways(n, f=None):
    lim = icbrt(4 * n)
    divs = [1]
    for p, e in (f or factor(n)).items():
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
    return out


def own_row(x1, y1, x2, y2):
    best = None
    for p, q in ((x1 + y1, x2 + y2), (x1 - x2, y1 - y2), (x1 - y2, y1 - x2)):
        p, q = abs(p), abs(q)
        if p == 0 or q == 0 or p == q:
            continue
        g = gcd(p, q)
        a, b = min(p, q) // g, max(p, q) // g
        key = (a * (b - a), a, b - a)
        if best is None or key < best:
            best = key
    return best


def cover_threshold(edges, want):
    """edges: list of (product, a, b) sorted by product.  The least product K such that the graph of edges with product <= K
    has vertex cover number >= want (want = 2 or 3); None if never."""
    masks = [(1 << a) | (1 << b) for _, a, b in edges]
    nv = 1 + max(max(a, b) for _, a, b in edges)
    if want == 2:
        cands = [1 << v for v in range(nv)]
    else:
        cands = [(1 << u) | (1 << v) for u in range(nv) for v in range(u + 1, nv)]

    def small(k):                       # is there a cover of size want - 1 for the first k edges?
        ms = masks[:k]
        for c in cands:
            for m in ms:
                if not (m & c):
                    break
            else:
                return True
        return False

    lo, hi = 0, len(edges)
    if small(hi):
        return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if small(mid):
            lo = mid
        else:
            hi = mid
    return edges[hi - 1][0]


top = json.load(open(R + "nine_or_more_ways.json"))["top"]
NUM = []
for ln in top:
    w = ln.split()
    n, k = int(w[0]), int(w[1])
    ws = [((int(a) + int(b)) // 2, (int(a) - int(b)) // 2) for a, b in zip(w[5::2], w[6::2])]
    NUM.append((n, k, ws))
NUM.sort()
res = {}

# ---------------------------------------------------------------- 1. curves
curves = {}
pts = {}
info = {}
for n, k, ws in NUM:
    f = factor(n)
    M, c = 1, 1
    for p, e in f.items():
        M *= p ** (e % 3)
        c *= p ** (e // 3)
    info[n] = (M, c, f)
    curves.setdefault(M, []).append((n, k))
    P = pts.setdefault(M, set())
    for x, y in ws:
        g = gcd(gcd(abs(x), abs(y)), c)
        P.add((x // g, y // g, c // g))
print("1. CURVES  n = M k^3, M cube-free")
print("   numbers with 9+ ways: %d on %d curves" % (len(NUM), len(curves)))
for m in (12, 11, 10, 9):
    cs = {M for M, v in curves.items() if any(k >= m for _, k in v)}
    print("   curves that carry a number with %d or more ways: %d" % (m, len(cs)))
rank = sorted(curves.items(), key=lambda kv: (-len(kv[1]), kv[0]))
print("   curves by how many of the 13,734 numbers they carry (M, its factors, numbers, most ways, primitive points seen):")
res["curves_top"] = []
for M, v in rank[:14]:
    fm = factor(M)
    print("     M = %-12d %-34s %5d numbers, most ways %2d, %3d primitive points" % (M, " x ".join("%d^%d" % (p, e) if e > 1 else str(p) for p, e in sorted(fm.items())), len(v), max(k for _, k in v), len(pts[M])))
    res["curves_top"].append({"M": M, "numbers": len(v), "most_ways": max(k for _, k in v), "primitive_points_seen": len(pts[M])})
share = sum(len(v) for _, v in rank[:6]) / len(NUM)
print("   the 6 largest curves carry %.1f%% of the numbers; the 14 largest %.1f%%; curves with a single number: %d" % (100 * share, 100 * sum(len(v) for _, v in rank[:14]) / len(NUM), sum(1 for _, v in rank if len(v) == 1)))
el = [(n, k) for n, k, _ in NUM if k >= 11]
cel = {}
for n, k in el:
    cel.setdefault(info[n][0], []).append(n)
print("   the 89 numbers with 11+ ways lie on %d curves:" % len(cel))
for M, v in sorted(cel.items(), key=lambda kv: -len(kv[1])):
    print("     M = %-12d %2d numbers, %3d primitive points seen; k of the numbers: %s" % (M, len(v), len(pts[M]), sorted(info[n][1] for n in v)[:12]))
res["curves"] = len(curves)
res["curves_11plus"] = {str(M): len(v) for M, v in cel.items()}
M0 = info[N12][0]
print("   N12 is on M = %d with k = %d; N11 on M = %d with k = %d" % (M0, info[N12][1], info[N11][0], info[N11][1]))
z0 = sorted({z for _, _, z in pts[M0]})
print("   curve M = %d: %d primitive points seen, with %d different z; the smallest z: %s" % (M0, len(pts[M0]), len(z0), z0[:24]))

# ---------------------------------------------------------------- 3. upper bounds by scaling on a curve
print("3. MORE WAYS BY SCALING  ways(M j^3) = number of primitive points whose z divides j")


def least_j(zs, want, limit):
    """Least j (below limit) such that at least `want` of the z in zs divide j; best-first over lcm's."""
    zs = sorted(zs)
    start = 1
    heap = [(1, )]
    seen = {1}
    while heap:
        (j,) = heapq.heappop(heap)
        cnt = sum(1 for z in zs if j % z == 0)
        if cnt >= want:
            return j, cnt
        if len(seen) > 400000:
            return None
        for z in zs:
            if j % z:
                j2 = j * z // gcd(j, z)
                if j2 <= limit and j2 not in seen:
                    seen.add(j2)
                    heapq.heappush(heap, (j2,))
    return None


best = {}
LIM_N = 10 ** 45
for M, P in pts.items():
    zs = [z for _, _, z in P]
    if len(zs) < 12:
        continue
    for want in range(12, 21):
        if len(zs) < want:
            break
        r = least_j(zs, want, icbrt(LIM_N // M))
        if r is None:
            break
        j, cnt = r
        n = M * j ** 3
        if want not in best or n < best[want][0]:
            best[want] = (n, M, j, cnt)
res["upper_bounds_from_seen_points"] = {}
for want in sorted(best):
    n, M, j, cnt = best[want]
    exact = len(all_ways(n))
    print("   %2d ways: n = %d = %d x %d^3  (%.3e); seen points with z | j: %d; all ways of n by divisors: %d%s" % (want, n, M, j, n, cnt, exact, "  = N12" if n == N12 else ("  = N11" if n == N11 else "")))
    res["upper_bounds_from_seen_points"][str(want)] = {"n": str(n), "M": M, "j": j, "ways_exact": exact}

# The best known upper bounds for 13 to 17 ways, as Su (J. Integer Sequences 19 (2016), Article 16.4.3) prints them: as ratios
# of consecutive bounds, starting from the bound for 12 ways (which is N12).  In the ratios for 13, 14 and 15 the primes 109 and
# 193 occur; in those for 16 and 17 the cube 19^3.  That paper credits Boyer, Wroblewski and Moore.
SU = {13: (2 ** 2 * 3 ** 3 * 7 * 13 ** 3 * 109 * 193, 19 * 43 * 61 ** 2 * 67), 14: (2 ** 4 * 19 * 31 ** 3 * 43 * 61 ** 2 * 67, 3 ** 3 * 7 * 13 ** 3 * 109 * 193),
      15: (3 ** 3 * 7 * 13 ** 3 * 73 ** 3 * 109 * 193, 2 ** 4 * 19 * 31 ** 3 * 43 * 61 ** 2 * 67), 16: (19 ** 3, 1), 17: (2 ** 6 * 31 ** 3, 19 ** 3)}
known = {12: N12}
for want in range(13, 18):
    a_, b_ = SU[want]
    assert known[want - 1] * a_ % b_ == 0
    known[want] = known[want - 1] * a_ // b_
same = [want for want in range(13, 18) if want in best and best[want][0] == known[want]]
print("   the bounds for 13 to 17 ways printed (as ratios) in Su 2016: equal to the numbers above for %s" % same)
res["equal_to_bounds_in_su_2016"] = same

# ---------------------------------------------------------------- 2. rows of the many-way numbers
print("2. ROWS OF THE MANY-WAY NUMBERS  cap K12 = %d; two-way constant of the Cap Theorem 0.80883" % K12)
C2 = 4 ** (1 / 9) / 3 ** (1 / 3)
stat = {}
worst_rho = (0, None)
thr = {9: [], 10: [], 11: [], 12: []}
over = 0
pairs_total = 0
maxprod_all = 0
for n, k, ws in NUM:
    edges = []
    for a in range(k):
        for b in range(a + 1, k):
            r = own_row(ws[a][0], ws[a][1], ws[b][0], ws[b][1])
            edges.append((r[0], a, b))
    edges.sort()
    pairs_total += len(edges)
    n49 = n ** (4 / 9)
    mx = edges[-1][0]
    maxprod_all = max(maxprod_all, mx)
    over += sum(1 for e in edges if e[0] > K12)
    rho = mx / n49
    if rho > worst_rho[0]:
        worst_rho = (rho, n, k)
    t2 = cover_threshold(edges, 2)
    t3 = cover_threshold(edges, 3)
    thr[k].append((n, edges[0][0], t2, t3, mx, n49))
print("   pairs of ways of the 13,734 numbers: %d; pairs whose own row is above the cap: %d; largest own-row product: %d (%.4f of the cap)" % (pairs_total, over, maxprod_all, maxprod_all / K12))
print("   largest (own-row product) / n^(4/9) over all those pairs: %.5f at n = %d (%d ways); the proven constant is %.5f" % (worst_rho[0], worst_rho[1], worst_rho[2], C2))
res["rows"] = {"pairs": pairs_total, "pairs_above_cap": over, "largest_product": maxprod_all, "largest_rho": worst_rho[0]}
for k in (12, 11, 10, 9):
    v = thr[k]
    t2 = sorted(t[2] for t in v)
    t3 = sorted(t[3] for t in v)
    lo = sorted(t[1] for t in v)
    mx = sorted(t[4] for t in v)
    q = lambda a, f: a[min(len(a) - 1, int(f * len(a)))]
    print("   %2d ways (%5d numbers): least own-row product: median %d, max %d | least cap with cover number 2: median %d, 99%% %d, max %d | with cover number 3: median %d, 99%% %d, max %d | largest own-row product of a number: median %d, max %d"
          % (k, len(v), q(lo, .5), lo[-1], q(t2, .5), q(t2, .99), t2[-1], q(t3, .5), q(t3, .99), t3[-1], q(mx, .5), mx[-1]))
    res["rows"]["ways_%d" % k] = {"numbers": len(v), "least_product_max": lo[-1], "cover2_cap_median": q(t2, .5), "cover2_cap_max": t2[-1], "cover3_cap_median": q(t3, .5), "cover3_cap_99pct": q(t3, .99), "cover3_cap_max": t3[-1],
                                 "largest_product_median": q(mx, .5), "largest_product_max": mx[-1]}
allt3 = sorted((t[3], t[0], k) for k in thr for t in thr[k])
print("   over all 13,734 numbers: cover number 3 is reached at a cap of at most %d (n = %d, %d ways); for 99.9%% of them at most %d; the search used %d" % (allt3[-1][0], allt3[-1][1], allt3[-1][2], allt3[int(.999 * len(allt3))][0], K12))
print("   the ten largest such caps:", [(a, "%.3e" % b, c) for a, b, c in allt3[-10:]])
t12 = thr[12][0]
print("   N12 itself: least own-row product %d; cover number 2 from cap %d; cover number 3 from cap %d; largest own-row product of its 66 pairs %d" % (t12[1], t12[2], t12[3], t12[4]))
lows = {}
for k in (9, 10, 11, 12):
    for t in thr[k]:
        lows[t[1]] = lows.get(t[1], 0) + 1
print("   least own-row product of a number, over all 13,734: the values that occur most: %s" % sorted(lows.items(), key=lambda kv: -kv[1])[:10])

# ---------------------------------------------------------------- 4. census at the cut points
print("4. CENSUS at the count's cut points (numbers by ways seen; complete below X0 = %.4e)" % X0)
R1 = [json.loads(ln) for ln in gzip.open(R + "count_first_by_range.jsonl.gz", "rt")]
cuts = [int(c) for c in json.load(open(R + "cuts.json"))["cuts"]]
cum = {}
rows = []
tot2 = 0
for j, r in enumerate(R1):
    for k, v in r["hist"]["seen_ways_per_number"].items():
        cum[int(k)] = cum.get(int(k), 0) + v
    tot2 += r["numbers"]
    hi = cuts[j] if j < len(cuts) else N12
    rows.append((hi, tot2, dict(cum)))
below = [r for r in rows if r[0] <= X0]
print("   ranges wholly below X0: %d of 1,024; numbers with 2+ ways below the last such cut (%.4e): %d" % (len(below), below[-1][0], below[-1][1]))
res["census"] = []
prev = None
for target in [10 ** e for e in range(20, 28)] + [X0, N12]:
    r = min(rows, key=lambda r: abs(log(r[0]) - log(target)))
    line = {"x": str(r[0]), "numbers_2plus": r[1], "by_ways_seen": {str(k): v for k, v in sorted(r[2].items())}}
    res["census"].append(line)
    slope = ""
    if prev is not None and r[0] != prev[0]:
        slope = "  growth exponent since the line above: %.4f" % ((log(r[1]) - log(prev[1])) / (log(r[0]) - log(prev[0])))
    print("   up to %.4e%s: %15d numbers with 2+ ways; 3+: %13d; 4+: %11d; 5+: %10d%s" % (r[0], " (above X0: seen only)" if r[0] > X0 else "", r[1], sum(v for k, v in r[2].items() if k >= 3), sum(v for k, v in r[2].items() if k >= 4), sum(v for k, v in r[2].items() if k >= 5), slope))
    prev = r
# local exponent of the two-way count below X0, from a least-squares line through log(count) against log(x)
xs = [log(r[0]) for r in below[5:]]
ys = [log(r[1]) for r in below[5:]]
mx_, my_ = sum(xs) / len(xs), sum(ys) / len(ys)
slope = sum((a - mx_) * (b - my_) for a, b in zip(xs, ys)) / sum((a - mx_) ** 2 for a in xs)
print("   least-squares growth exponent of the count of numbers with 2+ ways, between %.3e and %.3e: %.4f  (4/9 = 0.4444, 5/9 = 0.5556)" % (below[5][0], below[-1][0], slope))
res["census_exponent_below_X0"] = slope
import math
def fit(xs_, ys_):
    n_ = len(xs_); mx2 = sum(xs_) / n_; my2 = sum(ys_) / n_
    b_ = sum((p - mx2) * (q - my2) for p, q in zip(xs_, ys_)) / sum((p - mx2) ** 2 for p in xs_)
    a_ = my2 - b_ * mx2
    rms = math.sqrt(sum((q - a_ - b_ * p) ** 2 for p, q in zip(xs_, ys_)) / n_)
    return a_, b_, rms
for wmin in (2, 3, 4, 5, 6):
    pts_ = [(log(r[0]), sum(v for k, v in r[2].items() if k >= wmin)) for r in below[5:]]
    lx = [p[0] for p in pts_]; ly = [log(p[1]) for p in pts_]
    a1, b1, rms1 = fit(lx, ly)                                             # pure power: log N = a + b log x
    a2, b2, rms2 = fit([log(p) for p in lx], [q - p / 3 for p, q in zip(lx, ly)])   # N = C x^(1/3) (log x)^a
    loc = [(ly[i + 40] - ly[i]) / (lx[i + 40] - lx[i]) for i in (0, len(lx) // 2 - 20, len(lx) - 41)]
    print("   %d+ ways below X0: power fit exponent %.4f (rms %.5f) | x^(1/3) (log x)^a fit: a = %.3f (rms %.5f) | local exponent at the start, middle, end: %.4f %.4f %.4f"
          % (wmin, b1, rms1, b2, rms2, loc[0], loc[1], loc[2]))
    res["census_fit_%dplus" % wmin] = {"power_exponent": b1, "power_rms": rms1, "log_power_a": b2, "log_power_rms": rms2, "local_exponents": loc}

# ---------------------------------------------------------------- 5. the pair count against x^(1/3) times a polynomial in ln x
# P(x) = number of pairs of ways of numbers up to x (a number with w ways counts w(w-1)/2 times); N2(x) = numbers with 2+ ways.
# First search: exact at every power of ten up to 10^22 (results/m11/census_m11.json; decade k holds 10^k <= n < 10^(k+1)).
# Second search: exact at its cut points below X0 (the pair records of a range are all pairs of its numbers).
print("5. PAIR COUNT against x^(1/3) times a polynomial in ln x (both searches; none of this is proved)")
LN10 = log(10)
c11 = json.load(open(os.path.join(os.path.dirname(os.path.dirname(OUT)), "results", "m11", "census_m11.json")))
p11 = []; cn = cp = 0
for k in range(0, 22):
    cn += sum(c11["hist_le"][k][2:]); cp += c11["pairs_le"][k]
    p11.append(((k + 1) * LN10, cn, cp))
assert p11[-1][1] == 7375261117 and p11[2][1] == 8          # below 10^22 and below 10^3, as in the write-up's census table
p12 = []; cn = cp = 0
for j, r in enumerate(R1[:-1]):
    cn += r["numbers"]; cp += r["records_in"]
    if cuts[j] <= X0: p12.append((log(cuts[j]), cn, cp))
print("   second search at its last complete cut point %.4e: %d numbers with 2+ ways, %d pairs of ways" % (below[-1][0], p12[-1][1], p12[-1][2]))

def lsq(cols, y):
    # least squares by modified Gram-Schmidt: cols is a list of columns
    m = len(cols); Q = []; Rm = [[0.0] * m for _ in range(m)]
    for j in range(m):
        v = cols[j][:]
        for i in range(j):
            Rm[i][j] = sum(q * a for q, a in zip(Q[i], v)); v = [a - Rm[i][j] * q for a, q in zip(v, Q[i])]
        Rm[j][j] = math.sqrt(sum(a * a for a in v)); Q.append([a / Rm[j][j] for a in v])
    qty = [sum(q * b for q, b in zip(Q[i], y)) for i in range(m)]; c = [0.0] * m
    for i in range(m - 1, -1, -1):
        c[i] = (qty[i] - sum(Rm[i][k] * c[k] for k in range(i + 1, m))) / Rm[i][i]
    return c
def fit_poly(P, deg):
    # count = x^(1/3) * polynomial of degree deg in u = (ln x - 45) / 15, least squares on the relative error
    cols = [[((L - 45.0) / 15.0) ** d / (N / math.exp(L / 3)) for L, N in P] for d in range(deg + 1)]
    return lsq(cols, [1.0] * len(P))
def val_poly(co, L): return math.exp(L / 3) * sum(c * ((L - 45.0) / 15.0) ** d for d, c in enumerate(co))
def errs(co, P): return [val_poly(co, L) / N - 1 for L, N in P]
def rms_(e): return math.sqrt(sum(v * v for v in e) / len(e))
def worst_(e): return max(e, key=abs)
res["pair_count"] = {}
for name, col in (("pairs of ways", 2), ("numbers with two or more ways", 1)):
    A = [(p[0], float(p[col])) for p in p11 if p[0] >= 9 * LN10 - 1e-9]            # first search, 10^9 .. 10^22
    B = [(p[0], float(p[col])) for p in p12 if p[0] > 22.3 * LN10]                # second search, above 2 x 10^22
    B2 = [(p[0], float(p[col])) for p in p12 if p[0] > log(3.85e21)]              # second search, above 3.85 x 10^21
    ALL = A + B
    print("   %s: %d points of the first search (10^9 to 10^22), %d of the second (2 x 10^22 to %.3e)" % (name, len(A), len(B), below[-1][0]))
    out = {}
    for deg in (3, 4, 5):
        c_all = fit_poly(ALL, deg); e_all = errs(c_all, ALL)
        c_a = fit_poly(A, deg); e_ab = errs(c_a, B)
        c_b = fit_poly(B2, deg); e_ba = errs(c_b, A)
        lead = [c[deg] / 15.0 ** deg for c in (c_all, c_b, c_a)]
        print("     degree %d: all points rms %.4f%%, worst %+.3f%% | fitted to the first search, largest error on the second %+.3f%% | fitted to the second search, error at 10^15 %+.2f%%, at 10^9 %+.1f%% | top coefficient from all / second / first: %.3g / %.3g / %.3g"
              % (deg, 100 * rms_(e_all), 100 * worst_(e_all), 100 * worst_(e_ab), 100 * e_ba[6], 100 * e_ba[0], lead[0], lead[1], lead[2]))
        out["degree_%d" % deg] = {"rms_all": rms_(e_all), "worst_all": worst_(e_all), "first_to_second_worst": worst_(e_ab), "second_to_first_at_1e15": e_ba[6], "second_to_first_at_1e9": e_ba[0], "top_coefficient_all_second_first": lead}
        if deg == 4:
            eB = errs(c_all, B)
            print("       degree 4 on the %d points of the second search: rms %.2e; counting noise 1/sqrt(count) runs from %.1e to %.1e" % (len(B), rms_(eB), 1 / math.sqrt(B[0][1]), 1 / math.sqrt(B[-1][1])))
            out["degree_4"]["rms_second_search_points"] = rms_(eB)
            plain = [0.0] * 5
            for d, c in enumerate(c_all):       # expand c * ((L - 45) / 15)^d into powers of L
                for i in range(d + 1):
                    plain[i] += c * math.comb(d, i) * (-45.0) ** (d - i) / 15.0 ** d
            print("       degree 4 from all points: count = x^(1/3) * (%.6g + %.6g L + %.6g L^2 + %.6g L^3 + %.6g L^4), L = ln x" % tuple(plain))
            out["degree_4"]["coefficients_of_1_L_L2_L3_L4"] = plain
            A6 = [(p[0], float(p[col])) for p in p11 if p[0] >= 6 * LN10 - 1e-9]
            c6 = fit_poly(A6 + B, 4); e6 = errs(c6, A6)
            print("       degree 4 fitted from 10^6: errors at 10^6, 10^7, 10^8: %+.2f%% %+.2f%% %+.2f%% (counts there %d, %d, %d)" % (100 * e6[0], 100 * e6[1], 100 * e6[2], A6[0][1], A6[1][1], A6[2][1]))
            out["degree_4"]["from_1e6_errors_at_1e6_1e7_1e8"] = e6[:3]
    # a power of the logarithm alone, for comparison
    ys = [log(N) - L / 3 for L, N in ALL]; ls = [log(L) for L, N in ALL]
    a_, b_, _ = fit(ls, ys); e_ = [math.exp(a_ + b_ * l - y) - 1 for l, y in zip(ls, ys)]
    print("     C x^(1/3) (ln x)^a over the same points: a = %.3f, rms %.3f%%, worst %+.2f%%" % (b_, 100 * rms_(e_), 100 * worst_(e_)))
    out["power_of_log"] = {"a": b_, "rms": rms_(e_), "worst": worst_(e_)}
    res["pair_count"][name] = out


# ---------------------------------------------------------------- 6. the constant that Peyre's form of Manin's conjecture predicts
# Pairs of ways with no common factor are the rational points, off the lines, of the Fermat cubic surface x1^3 + x2^3 + x3^3 + x4^3 = 0
# (8 points a pair).  Conjecture (Manin, Peyre), with the points counted by the value |x1^3 + x2^3| <= B^3:
#     points ~ alpha * sigma * L(1, chi)^3 * G * B (ln B)^3,     alpha = 7/18 (from Browning, arXiv:0704.1217, section 2),
#     sigma = (1/6) * integral over |x1^3 + x2^3| <= 1 of |x1^3 + x2^3 + x3^3|^(-2/3) = B(1/3,1/3)^2 / 3 = Gamma(1/3)^6 / (4 pi^2),
#     L(1, chi) = pi / (3 sqrt 3) for the character mod 3,
#     G = product over primes of (density of primitive solutions mod p) * (1 - 1/p)^3 (1 - chi(p)/p)^3;  the density is
#         (1 - 1/p)(1 + 7/p + 1/p^2) for p = 1 mod 3, (1 - 1/p)(1 + 1/p + 1/p^2) for p = 2 mod 3, and 2 for p = 3.
# Then primitive pairs up to x ~ (that constant / (8 * 27)) x^(1/3) (ln x)^3, and all pairs ~ C x^(1/3) (ln x)^4 with C one twelfth of it.
print("6. THE PREDICTED CONSTANT (Manin and Peyre, for the count by value; the real density and the arithmetic are this project's)")
def dens_direct(p, k):
    m = p ** k
    from collections import Counter
    c1 = Counter(pow(a, 3, m) for a in range(m)); c0 = Counter(pow(a, 3, m) for a in range(0, m, p))
    def conv(a, b):
        o = Counter()
        for u, cu in a.items():
            for v, cv in b.items(): o[(u + v) % m] += cu * cv
        return o
    two = conv(c1, c1); two0 = conv(c0, c0)
    return (sum(two[u] * two[(-u) % m] for u in two) - sum(two0[u] * two0[(-u) % m] for u in two0)) / m ** 3
for p_, k_ in ((2, 3), (3, 3), (5, 2), (7, 2), (13, 1)):
    want = 2.0 if p_ == 3 else (1 - 1 / p_) * (1 + (7 if p_ % 3 == 1 else 1) / p_ + 1 / p_ ** 2)
    got = dens_direct(p_, k_); assert abs(got - want) < 1e-12, (p_, got, want)
print("   density of primitive solutions mod p^k by direct count, p = 2, 3, 5, 7, 13: as in the formula (2 at p = 3)")
PLIM = 10 ** 7
sv = bytearray([1]) * (PLIM + 1); sv[0:2] = b"\x00\x00"
for i_ in range(2, isqrt(PLIM) + 1):
    if sv[i_]: sv[i_ * i_::i_] = bytearray(len(sv[i_ * i_::i_]))
lg = log(16 / 27)
for p_ in range(2, PLIM + 1):
    if sv[p_] and p_ != 3:
        u_ = 1.0 / p_
        lg += (math.log1p(7 * u_ + u_ * u_) + 7 * math.log1p(-u_)) if p_ % 3 == 1 else (math.log1p(-u_ ** 3) + 3 * math.log1p(-u_ * u_))
lg += -15.0 / (PLIM * log(PLIM))                     # the primes above the limit: -27/p^2 for half of them, -3/p^2 for the other half
G_ = math.exp(lg)
Kb = math.gamma(1 / 3) ** 2 / math.gamma(2 / 3)      # B(1/3, 1/3); also the area of |x1^3 + x2^3| <= 1
sigma_v = Kb * Kb / 3
L1 = math.pi / (3 * math.sqrt(3))
c_points = 7 / 18 * sigma_v * L1 ** 3 * G_
C4 = c_points / (8 * 27 * 12)
C4_closed = 7 * math.pi * math.gamma(1 / 3) ** 6 / (2 ** 4 * 3 ** 13 * math.sqrt(3)) * G_ * 27 / 16
assert abs(C4 / C4_closed - 1) < 1e-12
print("   G = %.7f (primes to 10^7 and a tail term), sigma = %.6f, L(1,chi)^3 = %.6f" % (G_, sigma_v, L1 ** 3))
print("   points by value ~ %.6f B (ln B)^3 ; primitive pairs ~ %.5e x^(1/3) (ln x)^3 ; ALL PAIRS ~ C x^(1/3) (ln x)^4 with C = %.5e" % (c_points, 12 * C4, C4))
def fit_fixed_top(P, deg, top):
    # count = x^(1/3) (top L^deg + polynomial of degree deg - 1 in u), relative least squares
    cols = [[((L - 45.0) / 15.0) ** d / (N / math.exp(L / 3)) for L, N in P] for d in range(deg)]
    y = [1.0 - top * L ** deg / (N / math.exp(L / 3)) for L, N in P]
    co = lsq(cols, y)
    return [math.exp(L / 3) * (top * L ** deg + sum(c * ((L - 45.0) / 15.0) ** d for d, c in enumerate(co))) / N - 1 for L, N in P]
A = [(p[0], float(p[2])) for p in p11 if p[0] >= 9 * LN10 - 1e-9]; B = [(p[0], float(p[2])) for p in p12 if p[0] > 22.3 * LN10]
free = fit_poly(A + B, 4); e_free = errs(free, A + B)
print("   pairs, 334 points: five coefficients free: top %.4e (%.4f of C), rms %.5f%%, on the second search's points %.2e" % (free[4] / 15.0 ** 4, free[4] / 15.0 ** 4 / C4, 100 * rms_(e_free), rms_(e_free[len(A):])))
res["peyre"] = {"G": G_, "sigma_by_value": sigma_v, "L1_cubed": L1 ** 3, "points_by_value_constant": c_points, "C": C4, "free_top_over_C": free[4] / 15.0 ** 4 / C4, "profile": {}}
for f_ in (0.95, 0.99, 1.0, 1.01, 1.05):
    e_ = fit_fixed_top(A + B, 4, f_ * C4)
    print("   top coefficient held at %.2f C: rms %.5f%%, on the second search's points %.2e" % (f_, 100 * rms_(e_), rms_(e_[len(A):])))
    res["peyre"]["profile"]["%.2f" % f_] = [rms_(e_), rms_(e_[len(A):])]

# ---------------------------------------------------------------- 7. the plain search to 10^15 (pairs_bf.c): primitive pairs and signs
pb = os.path.join(OUT, "pairs_to_1e15.txt.gz")
if os.path.exists(pb):
    print("7. PLAIN SEARCH of every number up to 10^15 (pairs_bf.c, output pairs_to_1e15.txt.gz)")
    EDG = [int(l) for l in open(os.path.join(OUT, "edges.txt"))]
    tot = {}; ca = {}; cpm = {}
    for ln in gzip.open(pb, "rt"):
        w = ln.split()
        if w[0] == "total":
            for k_, v_ in zip(w[1::2], w[2::2]):
                if k_ in ("ways", "numbers", "pairs", "primitive_pairs"): tot[k_] = tot.get(k_, 0) + int(v_)
        elif w[0] == "n":
            b_, c_ = int(w[1]), int(w[2]); ca[(b_, c_)] = ca.get((b_, c_), 0) + int(w[3]); cpm[(b_, c_)] = cpm.get((b_, c_), 0) + int(w[4])
    print("   %d ways, %d numbers with 2+ ways, %d pairs, %d primitive pairs" % (tot["ways"], tot["numbers"], tot["pairs"], tot["primitive_pairs"]))
    assert tot["numbers"] == p11[14][1] and tot["pairs"] == p11[14][2]       # the first search below 10^15
    print("   numbers and pairs equal the first search's census below 10^15")
    def cumul(dct, classes):
        a = [0] * 302
        for (b_, c_), v_ in dct.items():
            if c_ in classes: a[b_ + 1] += v_
        for i_ in range(1, 302): a[i_] += a[i_ - 1]
        return a                                                          # a[k] = pairs with n < edge[k]
    PPm = cumul(cpm, (0, 1, 2)); PAl = cumul(ca, (0, 1, 2)); S0 = cumul(cpm, (0,)); S1 = cumul(cpm, (1,)); S2 = cumul(cpm, (2,))
    for k_ in (180, 240, 300):
        print("   below 10^%d: %d primitive pairs; two sums %.1f%%, one of each %.1f%%, two differences %.1f%%  (limits predicted: 11.1, 44.4, 44.4)"
              % (k_ // 20, PPm[k_], 100 * S0[k_] / PPm[k_], 100 * S1[k_] / PPm[k_], 100 * S2[k_] / PPm[k_]))
    def fitw(P, deg, top=None):
        # weights 1/sqrt(count); returns (top coefficient, rms misfit in units of sqrt(count))
        nfree = deg + 1 if top is None else deg
        cols = [[math.exp(L / 3) * ((L - 25.0) / 10.0) ** d / math.sqrt(N) for L, N in P] for d in range(nfree)]
        y = [(N - (0.0 if top is None else top * L ** deg * math.exp(L / 3))) / math.sqrt(N) for L, N in P]
        co = lsq(cols, y)
        mis = [(math.exp(L / 3) * (sum(c * ((L - 25.0) / 10.0) ** d for d, c in enumerate(co)) + (0.0 if top is None else top * L ** deg)) - N) / math.sqrt(N) for L, N in P]
        return (co[deg] / 10.0 ** deg if top is None else top), rms_(mis)
    Pp = [(log(EDG[k_]), float(PPm[k_])) for k_ in range(120, 301)]; Pa = [(log(EDG[k_]), float(PAl[k_])) for k_ in range(120, 301)]
    for deg in (2, 3, 4):
        t_, m_ = fitw(Pp, deg); print("   primitive pairs, 10^6 to 10^15, degree %d: top coefficient %.4e, misfit %.2f of counting noise" % (deg, t_, m_))
    t_, m_ = fitw(Pp, 3, 12 * C4); print("   primitive pairs, degree 3 with the top coefficient held at 12 C = %.4e: misfit %.2f" % (12 * C4, m_))
    for deg in (3, 4):
        t_, m_ = fitw(Pa, deg); print("   all pairs, 10^6 to 10^15, degree %d: top coefficient %.4e, misfit %.2f" % (deg, t_, m_))
    res["plain_search_1e15"] = dict(tot, share_two_sums_at_1e15=S0[300] / PPm[300])

# ---------------------------------------------------------------- 8. from all pairs to primitive pairs: the cube multiples
# Every pair of ways is one primitive pair (no common factor) scaled by one cube k^3, so, exactly,
#     P(x) = sum over k >= 1 of P'(x / k^3)            (as Dirichlet series: Z(s) = zeta(3s) Z'(s)).
# If P'(x) = x^(1/3) (q0 + q1 L + q2 L^2 + q3 L^3) + smaller (L = ln x), then with
#     sum over k <= K of (ln k)^m / k = (ln K)^(m+1) / (m+1) + g_m + O((ln K)^m / K)      (g_m: the Stieltjes constants)
# the sum over k gives P(x) = x^(1/3) (c0 + c1 L + c2 L^2 + c3 L^3 + c4 L^4) + smaller, where
#     c4 = q3/12,   c3 = q2/9 + g0 q3,   c2 = q1/6 + g0 q2 - 9 g1 q3,   c1 = q0/3 + g0 q1 - 6 g1 q2 + 27 g2 q3
# (c0 also holds a constant that these terms do not fix).  So the quartic fitted to ALL pairs in section 5 fixes the cubic of the
# PRIMITIVE pairs.  That cubic is then compared with the primitive pairs that the plain search counted, which were not used in the fit.
print("8. FROM ALL PAIRS TO PRIMITIVE PAIRS (cube multiples; the Stieltjes constants)")
G0, G1, G2 = 0.5772156649015329, -0.0728158454836767, -0.0096903631928723
c0_, c1_, c2_, c3_, c4_ = res["pair_count"]["pairs of ways"]["degree_4"]["coefficients_of_1_L_L2_L3_L4"]
q3_ = 12 * c4_
q2_ = 9 * (c3_ - G0 * q3_)
q1_ = 6 * (c2_ - G0 * q2_ + 9 * G1 * q3_)
q0_ = 3 * (c1_ - G0 * q1_ + 6 * G1 * q2_ - 27 * G2 * q3_)
print("   primitive pairs up to x, from the quartic of all pairs: x^(1/3) * (%.6g + %.6g L + %.6g L^2 + %.6g L^3)" % (q0_, q1_, q2_, q3_))
res["transfer"] = {"q0_q1_q2_q3": [q0_, q1_, q2_, q3_], "stieltjes": [G0, G1, G2]}
if os.path.exists(pb):
    worst_sig = 0.0; rows_ = []
    for k_ in range(120, 301):
        L_ = log(EDG[k_]); pred = math.exp(L_ / 3) * (q0_ + q1_ * L_ + q2_ * L_ ** 2 + q3_ * L_ ** 3); got = PPm[k_]
        sig = (pred - got) / math.sqrt(got); worst_sig = max(worst_sig, abs(sig))
        if k_ in (120, 180, 240, 300): rows_.append((k_ // 20, got, pred, pred / got - 1, sig))
    for e_, got, pred, rel, sig in rows_:
        print("   below 10^%d: counted %d primitive pairs, predicted %.0f (%+.2f%%, %+.2f of counting noise)" % (e_, got, pred, 100 * rel, sig))
    print("   over the 181 points from 10^6 to 10^15 the largest difference is %.2f of counting noise" % worst_sig)
    res["transfer"]["plain_search_check"] = {"rows": rows_, "worst_in_counting_noise": worst_sig}

# ---------------------------------------------------------------- 9. the same constant for the usual height (largest coordinate)
# Points of the Fermat cubic with all |x_i| <= B, off the lines: Peyre's constant is alpha * sigma_inf * L(1,chi)^3 * G with the SAME
# alpha, L and G as in section 6 and only the real density changed: sigma_inf = (1/2) * density at 0 of x1^3+x2^3+x3^3+x4^3 on the box
# [-1,1]^4.  With h(n) = the density of x1^3 + x2^3 on the square [-1,1]^2 and b(x) = B(x; 1/3, 1/3) the incomplete beta function:
#     h(n) = n^(-1/3) (3 Bt - 2 b(n)) / 9 for 0 < n <= 1,   h(n) = n^(-1/3) (2 b(1/n) - Bt) / 9 for 1 <= n <= 2,   Bt = B(1/3,1/3),
#     sigma_inf = integral from 0 to 2 of h(n)^2 dn.
print("9. THE CONSTANT FOR THE USUAL HEIGHT (largest coordinate at most B)")
_ak = [1.0]
for i_ in range(120): _ak.append(_ak[-1] * (2 / 3 + i_) / (i_ + 1))
def b_small(x):                                   # B(x; 1/3, 1/3) for 0 <= x <= 1/2, by the binomial series in v = x^(1/3)
    v = x ** (1 / 3); v3 = x; t = v; tot = 0.0
    for k_, a_ in enumerate(_ak):
        tot += a_ * t / (3 * k_ + 1); t *= v3
    return 3 * tot
def simpson(f, a, b_, n=4000):
    h_ = (b_ - a) / n; tot = f(a) + f(b_)
    for i_ in range(1, n): tot += (4 if i_ % 2 else 2) * f(a + i_ * h_)
    return tot * h_ / 3
RM = 0.5 ** (1 / 3)
assert abs(2 * b_small(0.5) - Kb) < 1e-12        # b(1/2) is half of B(1/3,1/3)
I_a = simpson(lambda m: 3 * (3 * Kb - 2 * b_small(m ** 3)) ** 2, 0.0, RM)                                              # n from 0 to 1/2, n = m^3
I_b = simpson(lambda r: (1 - r ** 3) ** (-2 / 3) * (Kb + 2 * b_small(r ** 3)) ** 2 * 3 * r * r, 0.0, RM)               # n from 1/2 to 1, n = 1 - r^3
I_c = simpson(lambda r: (1 - r ** 3) ** (-4 / 3) * (Kb - 2 * b_small(r ** 3)) ** 2 * 3 * r * r, 0.0, RM)               # n from 1 to 2, n = 1/(1 - r^3)
sigma_h = (I_a + I_b + I_c) / 81
area = 2 * (simpson(lambda m: 3 * m * (3 * Kb - 2 * b_small(m ** 3)) / 9, 0.0, RM)
            + simpson(lambda r: (1 - r ** 3) ** (-1 / 3) * (Kb + 2 * b_small(r ** 3)) / 9 * 3 * r * r, 0.0, RM)
            + simpson(lambda r: (1 - r ** 3) ** (-5 / 3) * (Kb - 2 * b_small(r ** 3)) / 9 * 3 * r * r, 0.0, RM))
assert abs(area - 4) < 1e-9                      # h integrates to the area of the square
# A second formula for the same number: take the quarter of the surface where the fourth coordinate is the largest in size and
# scale it out.  That gives sigma_inf = (4/3) * integral from 0 to 2 of h(n) |1 - n|^(-2/3) dn, linear in h where the first is quadratic.
J_a = simpson(lambda m: 3 * m * (3 * Kb - 2 * b_small(m ** 3)) / 9 * (1 - m ** 3) ** (-2 / 3), 0.0, RM)               # n from 0 to 1/2, n = m^3
J_b = simpson(lambda r: 3 * (1 - r ** 3) ** (-1 / 3) * (Kb + 2 * b_small(r ** 3)) / 9, 0.0, RM)                       # n from 1/2 to 1, n = 1 - r^3
J_c = simpson(lambda r: 3 * (1 + r ** 3) ** (-1 / 3) * (Kb - 2 * b_small(r ** 3 / (1 + r ** 3))) / 9, 0.0, 1.0)      # n from 1 to 2, n = 1 + r^3
sigma_h2 = 4 / 3 * (J_a + J_b + J_c)
assert abs(sigma_h2 - sigma_h) < 1e-7
c_height = 7 / 18 * sigma_h * L1 ** 3 * G_
print("   sigma_inf = %.6f (check: the density h integrates to %.9f, the area of the square)" % (sigma_h, area))
print("   the same from a second formula, (4/3) * integral of h(n) |1 - n|^(-2/3): %.6f" % sigma_h2)
print("   Peyre and Tschinkel (arXiv:math/0009092) print 6.121864 for this density, computed numerically; that is %.2f%% more" % (100 * (6.121864 / sigma_h - 1)))
res["peyre"]["sigma_by_height_second_formula"] = sigma_h2
# The same closed form gives the real density of every surface c1 (x^3 + y^3) + c2 (z^3 + t^3) = 0 in the box:
#     (1/2) * integral over n of [h(n/c1)/c1] [h(n/c2)/c2] dn.
# Peyre and Tschinkel's table (the surfaces they call S4 to S8) prints these densities, computed numerically.
def b_any(x):                                     # B(x; 1/3, 1/3) for 0 <= x <= 1
    return b_small(x) if x <= 0.5 else Kb - b_small(1 - x)
def h_box(n):
    n = abs(n)
    if n <= 1: return n ** (-1 / 3) * (3 * Kb - 2 * b_any(n)) / 9
    if n < 2: return n ** (-1 / 3) * (2 * b_any(1 / n) - Kb) / 9
    return 0.0
def sigma_pairs(c1, c2, steps=6000):
    top = min(2 * c1, 2 * c2)
    f = lambda m: 3 * m * m * h_box(m ** 3 / c1) / c1 * h_box(m ** 3 / c2) / c2 if m > 0 else 3 * (3 * Kb / 9) ** 2 / (c1 * c2) ** (2 / 3)
    brk = sorted(set([0.0] + [b_ ** (1 / 3) for b_ in (c1, c2) if b_ < top] + [top ** (1 / 3)]))
    return sum(simpson(f, a, b_, steps) for a, b_ in zip(brk[:-1], brk[1:]))
print("   real densities of c1 (x^3 + y^3) + c2 (z^3 + t^3) = 0: closed form here, and the value printed by Peyre and Tschinkel")
res["peyre"]["table_densities"] = {}
for nm_, c1_, c2_, theirs_ in (("S4", 1, 2, 4.105301), ("S5", 1, 5, 2.347970), ("S6", 1, 7, 1.910125), ("S7", 2, 3, 2.430506), ("S8", 1, 1, 6.121864)):
    mine_ = sigma_pairs(c1_, c2_)
    print("     %s  (%d, %d, %d, %d): %.5f here, %.6f printed, %+.2f%%" % (nm_, c1_, c1_, c2_, c2_, mine_, theirs_, 100 * (theirs_ / mine_ - 1)))
    res["peyre"]["table_densities"][nm_] = [mine_, theirs_]
assert abs(res["peyre"]["table_densities"]["S8"][0] - sigma_h) < 2e-5
print("   points with largest coordinate at most B ~ %.6f B (ln B)^3 ; primitive pairs with x1, y1, x2, y2 all at most B in size ~ %.6e B (ln B)^3" % (c_height, c_height / 8))
res["peyre"]["sigma_by_height"] = sigma_h; res["peyre"]["points_by_height_constant"] = c_height

# ---------------------------------------------------------------- 10. the 56 curves as elliptic curves
# x^3 + y^3 = M z^3 is an elliptic curve with the point at infinity O = (1 : -1 : 0) as zero and -(x : y : z) = (y : x : z).
# The ways of M j^3 are the pairs {P, -P} of rational points whose z divides j.  Here: the group law on the cubic itself, the
# canonical height (limit of log(largest coordinate of 2^k P) / 4^k), the height pairing, and from the points the search saw:
# a set of independent points on every curve, a check that every seen point is a whole-number combination of them, all points
# of small height in the group they generate, and the least numbers with 10 to 14 ways among those points.
print("10. THE 56 CURVES AS ELLIPTIC CURVES (independent points among the points seen; nothing here bounds the rank from above)")
EO = (1, -1, 0)
def e_norm(P):
    x, y, z = P; g = gcd(gcd(abs(x), abs(y)), abs(z)); x, y, z = x // g, y // g, z // g
    if z < 0 or (z == 0 and x < 0): x, y, z = -x, -y, -z
    return (x, y, z)
def e_neg(P): return (P[1], P[0], P[2])
def e_add(P, Q, M):
    if P[2] == 0: return Q
    if Q[2] == 0: return P
    if P == e_neg(Q): return EO
    x1, y1, z1 = P; x2, y2, z2 = Q
    if P == Q:
        a, b = x1 ** 3, y1 ** 3
        T = (x1 * (a + 2 * b), -y1 * (2 * a + b), z1 * (a - b))             # the tangent meets the curve again here
    else:
        T12 = x1 * x1 * x2 + y1 * y1 * y2 - M * z1 * z1 * z2
        T21 = x1 * x2 * x2 + y1 * y2 * y2 - M * z1 * z2 * z2
        T = (T21 * x1 - T12 * x2, T21 * y1 - T12 * y2, T21 * z1 - T12 * z2)   # the chord meets the curve again here
    return e_norm(e_neg(T))
def e_mul(P, k, M):
    if k < 0: return e_mul(e_neg(P), -k, M)
    Rr, Q = EO, P
    while k:
        if k & 1: Rr = e_add(Rr, Q, M)
        Q = e_add(Q, Q, M); k >>= 1
    return Rr
def biglog(v):
    v = abs(v); b = v.bit_length()
    return log(v) if b < 1000 else log(v >> (b - 900)) + (b - 900) * log(2)
def e_h(P, M, nd=4):
    if P[2] == 0: return 0.0
    for _ in range(nd): P = e_add(P, P, M)
    return max(biglog(P[0]), biglog(P[1]), biglog(P[2])) / 4 ** nd if P[2] else 0.0
def e_pair(P, Q, M): return (e_h(e_add(P, Q, M), M) - e_h(e_add(P, e_neg(Q), M), M)) / 4
def solve(Gm, v):                                  # Gm c = v for a small symmetric positive definite matrix
    n_ = len(v); A = [row[:] + [v[i]] for i, row in enumerate(Gm)]
    for i in range(n_):
        piv = max(range(i, n_), key=lambda r_: abs(A[r_][i])); A[i], A[piv] = A[piv], A[i]
        for r_ in range(i + 1, n_):
            f_ = A[r_][i] / A[i][i]
            for c_ in range(i, n_ + 1): A[r_][c_] -= f_ * A[i][c_]
    c = [0.0] * n_
    for i in range(n_ - 1, -1, -1): c[i] = (A[i][n_] - sum(A[i][k_] * c[k_] for k_ in range(i + 1, n_))) / A[i][i]
    return c
def e_basis(M, P_seen, tol=0.05):
    ps = sorted((e_norm(p_) for p_ in P_seen), key=lambda p_: max(abs(p_[0]), abs(p_[1]), p_[2]))
    basis, Gm, whole = [], [], True
    for P in ps:
        hP = e_h(P, M)
        v = [e_pair(P, B, M) for B in basis]
        c = solve(Gm, v) if basis else []
        resid = hP - sum(a * b for a, b in zip(c, v))
        GAP[0 if resid > tol else 1].append(resid)
        if resid > tol:                            # P is independent of the points kept so far
            for row, t in zip(Gm, v): row.append(t)
            Gm.append(v + [hP]); basis.append(P)
        else:                                      # P must be a whole-number combination of them: rebuild it exactly
            ci = [round(t) for t in c]; Q = EO
            for t, B in zip(ci, basis): Q = e_add(Q, e_mul(B, t, M), M)
            if Q != P or max(abs(a - b) for a, b in zip(c, ci)) > 0.01: whole = False
    return basis, Gm, whole
def e_enum(M, basis, Gm, H):                       # every whole-number combination with canonical height <= H, one of each pair +-P
    r_ = len(basis)
    # q(c) = sum_i d_i (c_i + sum_{j > i} u_ij c_j)^2  (Cholesky form), then search from the last coordinate down
    d = [0.0] * r_; u = [[0.0] * r_ for _ in range(r_)]; A = [row[:] for row in Gm]
    for i in range(r_):
        d[i] = A[i][i]
        for j in range(i + 1, r_): u[i][j] = A[i][j] / d[i]
        for j in range(i + 1, r_):
            for k_ in range(j, r_): A[j][k_] -= u[i][j] * A[i][k_]; A[k_][j] = A[j][k_]
    outp = []
    def rec(i, c, left):
        if i < 0:
            if any(c):
                first = next(t for t in c if t)
                if first > 0: outp.append((H - left, tuple(c)))
            return
        ctr = -sum(u[i][j] * c[j] for j in range(i + 1, r_)); rad = math.sqrt(max(left, 0.0) / d[i])
        for t in range(math.ceil(ctr - rad - 1e-9), math.floor(ctr + rad + 1e-9) + 1):
            c[i] = t; rec(i - 1, c, left - d[i] * (t - ctr) ** 2)
        c[i] = 0
    rec(r_ - 1, [0] * r_, H)
    mult = [{} for _ in range(r_)]
    pts_ = []
    for q_, c in outp:
        P = EO
        for i, t in enumerate(c):
            if t:
                if t not in mult[i]: mult[i][t] = e_mul(basis[i], t, M)
                P = e_add(P, mult[i][t], M)
        pts_.append((q_, P))
    return pts_
def least_j_all(zs, want, limit, cap=1500000):
    zs = sorted(z for z in zs if z <= limit); zu = sorted(set(zs))
    heap, seen_ = [1], {1}
    while heap:
        j = heapq.heappop(heap)
        if sum(1 for z in zs if j % z == 0) >= want: return j
        if len(seen_) > cap: return None
        for z in zu:
            if j % z:
                j2 = j * z // gcd(j, z)
                if j2 <= limit and j2 not in seen_: seen_.add(j2); heapq.heappush(heap, j2)
    return None
GAP = [[], []]
ranks = {}; all_whole = True; HENUM = 27.5; npts = nnew = 0; gap_lo, gap_hi = 9.0, -9.0; best10 = {}
LIMN = {10: N11, 11: N12, 12: known[13], 13: known[13], 14: known[14]}        # look for 10 ways below N11, ..., 13 and 14 ways up to the known bounds
for M, P_seen in sorted(pts.items(), key=lambda kv: -len(kv[1])):
    basis, Gm, whole = e_basis(M, P_seen)
    all_whole &= whole; ranks[M] = (len(basis), basis, Gm)
    E_ = e_enum(M, basis, Gm, HENUM); npts += len(E_)
    seen_n = {e_norm(p_) for p_ in P_seen}
    zs = []
    for q_, P in E_:
        assert P[0] ** 3 + P[1] ** 3 == M * P[2] ** 3
        if P not in seen_n and e_neg(P) not in seen_n: nnew += 1
        g_ = q_ - log(max(abs(P[0]), abs(P[1]), P[2])); gap_lo, gap_hi = min(gap_lo, g_), max(gap_hi, g_)
        zs.append(P[2])
    for want in (10, 11, 12, 13, 14):
        j = least_j_all(zs, want, icbrt(LIMN[want] // M))
        if j is not None and (want not in best10 or M * j ** 3 < best10[want][0]): best10[want] = (M * j ** 3, M, j)
dist = {}
for M, (r_, _, _) in ranks.items(): dist[r_] = dist.get(r_, 0) + 1
print("   independent points found on the 56 curves (a lower bound for the rank): %s" % ", ".join("%d curves with %d" % (v, k) for k, v in sorted(dist.items())))
print("   every seen point is a whole-number combination of them, rebuilt exactly by the group law: %s" % all_whole)
print("   the test for independence: the part of a point's height not explained by the points kept before it.  Accepted points: at least %.2f.  Rejected points: at most %.4f in size"
      % (min(GAP[0]), max(abs(t) for t in GAP[1])))
res_gap = [min(GAP[0]), max(abs(t) for t in GAP[1])]
for M in sorted(cel, key=lambda m: -len(cel[m])):
    r_, basis, Gm = ranks[M]
    print("     M = %-12d at least %d: %s ; heights %s" % (M, r_, " ".join("(%d:%d:%d)" % b for b in basis), " ".join("%.2f" % Gm[i][i] for i in range(r_))))
print("   points of canonical height up to %.1f in those groups (one of each pair P, -P): %d, of which %d were not seen by the search" % (HENUM, npts, nnew))
print("   canonical height minus log of the largest coordinate, over those points: %.3f to %.3f" % (gap_lo, gap_hi))
for want in sorted(best10):
    n_, M, j = best10[want]
    tag_ = "= Cabtaxi(10)" if n_ == 933528127886302221000 else "= N11" if n_ == N11 else "= N12" if n_ == N12 else ("= the known bound" if n_ == known.get(want) else "")
    print("   least number with %d ways among those points: %d = %d x %d^3 %s" % (want, n_, M, j, tag_))
res["elliptic"] = {"independence_gap": res_gap, "rank_lower_bounds": {str(M): v[0] for M, v in ranks.items()}, "independent_points": {str(M): [list(b) for b in v[1]] for M, v in ranks.items()},
                   "all_seen_points_are_whole_combinations": all_whole, "height_limit": HENUM, "points_enumerated": npts, "points_not_seen": nnew,
                   "least_by_ways": {str(k): [str(v[0]), v[1], v[2]] for k, v in best10.items()}}

json.dump(res, open(os.path.join(OUT, "insights1.json"), "w"), indent=1)
print("seconds %.0f" % (time.time() - t00))
