#!/usr/bin/env python3
"""insights2.py : what one pass over every pair record shows (standard library only; about 10 seconds).

Reads   ../results/pair_stats_total.json          the pass over the 933,042,863,095 records of the search for 12 (pairstat.c, cab12g.py)
        ../../results/m11/pair_stats_total.json   the same pass over the 28,908,865,599 records of the search for 11
        pairs_to_1e15.txt.gz, edges.txt           the plain search of every number up to 10^15 (pairs_bf.c)
        ../../results/m11/census_m11.json         the first search's census
Prints  1. checks: the three sources against each other, cell by cell where two of them are complete
        2. primitive pairs (no common factor) up to x: x^(1/3) times a cubic in ln x, and the constant Peyre's formula predicts
        3. the same pairs counted by their largest coordinate (the usual height), up to 3.5 x 10^8, against Peyre's constant
        4. the shares of the three sign classes
        5. own rows of all pairs: the largest (row product) / n^(4/9), and how many pairs lie on small rows
Writes  insights2.json next to itself.

A record is a pair of ways of one number.  Bin k holds the values v with edge[k] <= v < edge[k+1]; edge[20 m] = 10^m.
Sign class 0: two sums of positive cubes; 1: one sum and one difference; 2: two differences.
"""
import gzip, json, math, os, sys, time
from math import log, sqrt

OUT = os.path.dirname(os.path.abspath(__file__))
R12 = os.path.join(os.path.dirname(OUT), "results", "pair_stats_total.json")
R11 = os.path.join(os.path.dirname(os.path.dirname(OUT)), "results", "m11", "pair_stats_total.json")
C11 = os.path.join(os.path.dirname(os.path.dirname(OUT)), "results", "m11", "census_m11.json")
X0_12 = 99040086475670925155950366
X0_11 = 17148312372963787071384
t00 = time.time()
EDG = [int(l) for l in open(os.path.join(OUT, "edges.txt"))]
NB = len(EDG)
res = {}


def load(path):
    d = json.load(open(path))
    T = {}
    for key in ("A", "P", "H"):
        a = [[0, 0, 0] for _ in range(NB + 1)]
        for k, c, n in d[key]:
            a[k][c] += n
        T[key] = a
    T["raw"] = d
    return T


def cum(cells, classes=(0, 1, 2)):
    """c[k] = number of pairs with value below edge[k]."""
    c = [0] * (NB + 1)
    for k in range(NB):
        c[k + 1] = c[k] + sum(cells[k][j] for j in classes)
    return c


def lsq(cols, y):
    n = len(cols)
    A = [[sum(a * b for a, b in zip(cols[i], cols[j])) for j in range(n)] + [sum(a * b for a, b in zip(cols[i], y))] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(A[r][i])); A[i], A[p] = A[p], A[i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n + 1): A[r][c] -= f * A[i][c]
    x = [0.0] * n
    for i in range(n - 1, -1, -1): x[i] = (A[i][n] - sum(A[i][k] * x[k] for k in range(i + 1, n))) / A[i][i]
    return x


def fit(points, expo, deg, top=None, mid=0.0, scale=1.0):
    """count = exp(expo * L) * polynomial of degree deg in L.  Weights 1/sqrt(count).  With top given, the coefficient of L^deg is held.
    Returns (coefficients of 1, L, ..., L^deg ; rms misfit in units of sqrt(count) ; rms relative misfit)."""
    nfree = deg + 1 if top is None else deg
    cols = [[math.exp(expo * L) * ((L - mid) / scale) ** d / sqrt(N) for L, N in points] for d in range(nfree)]
    y = [(N - (0.0 if top is None else top * L ** deg * math.exp(expo * L))) / sqrt(N) for L, N in points]
    co = lsq(cols, y)
    plain = [0.0] * (deg + 1)
    for d, c in enumerate(co):
        for i in range(d + 1):
            plain[i] += c * math.comb(d, i) * (-mid) ** (d - i) / scale ** d
    if top is not None: plain[deg] += top
    model = [math.exp(expo * L) * sum(plain[i] * L ** i for i in range(deg + 1)) for L, N in points]
    sig = [(m - N) / sqrt(N) for m, (L, N) in zip(model, points)]
    rel = [m / N - 1 for m, (L, N) in zip(model, points)]
    return plain, sqrt(sum(v * v for v in sig) / len(sig)), sqrt(sum(v * v for v in rel) / len(rel))


def fit_bins(cumul, lo, hi, expo):
    """The counts of the separate bins lo .. hi-1, which do not overlap: count of bin k = F(edge k+1) - F(edge k), F = exp(expo L) x cubic in L.
    Poisson weights.  Returns (coefficient of L^3, its error from the weights, chi-square per degree of freedom).  Unlike the fits of the
    running totals above, this one has an error: the bins are separate counts."""
    Ls = [log(EDG[k]) for k in range(lo, hi + 1)]
    mid = sum(Ls) / len(Ls); sc = sqrt(sum((l - mid) ** 2 for l in Ls) / len(Ls))
    def bas(L): return [math.exp(expo * L) * ((L - mid) / sc) ** j for j in range(4)]
    B_ = [bas(L) for L in Ls]
    rows, ys = [], []
    for i, k in enumerate(range(lo, hi)):
        y = float(cumul[k + 1] - cumul[k]); w = 1 / sqrt(y)
        rows.append([(B_[i + 1][j] - B_[i][j]) * w for j in range(4)]); ys.append(y * w)
    N = [[sum(r[i] * r[j] for r in rows) for j in range(4)] for i in range(4)]
    v = [sum(r[i] * y for r, y in zip(rows, ys)) for i in range(4)]
    def solve(rhs):                          # N x = rhs by elimination with pivoting
        A = [N[i][:] + [rhs[i]] for i in range(4)]
        for i in range(4):
            p_ = max(range(i, 4), key=lambda r: abs(A[r][i])); A[i], A[p_] = A[p_], A[i]
            for r in range(i + 1, 4):
                f = A[r][i] / A[i][i]
                for c in range(i, 5): A[r][c] -= f * A[i][c]
        x = [0.0] * 4
        for i in range(3, -1, -1): x[i] = (A[i][4] - sum(A[i][k] * x[k] for k in range(i + 1, 4))) / A[i][i]
        return x
    co = solve(v)
    inv = [solve([1.0 if i == c else 0.0 for i in range(4)]) for c in range(4)]      # inv[c] = column c of the inverse (the matrix is symmetric)
    chi2 = sum((sum(r[j] * co[j] for j in range(4)) - y) ** 2 for r, y in zip(rows, ys))
    return co[3] / sc ** 3, sqrt(inv[3][3]) / sc ** 3, chi2 / (len(ys) - 4)


# ---------------------------------------------------------------- constants (as in insights1.py, sections 6 and 9)
def peyre():
    PLIM = 10 ** 7
    sv = bytearray([1]) * (PLIM + 1); sv[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(PLIM) + 1):
        if sv[i]: sv[i * i::i] = bytearray(len(sv[i * i::i]))
    lg = log(16 / 27)
    for p in range(2, PLIM + 1):
        if sv[p] and p != 3:
            u = 1.0 / p
            lg += (math.log1p(7 * u + u * u) + 7 * math.log1p(-u)) if p % 3 == 1 else (math.log1p(-u ** 3) + 3 * math.log1p(-u * u))
    lg += -15.0 / (PLIM * log(PLIM))
    G = math.exp(lg)
    Kb = math.gamma(1 / 3) ** 2 / math.gamma(2 / 3)
    L1 = math.pi / (3 * sqrt(3))
    ak = [1.0]
    for i in range(120): ak.append(ak[-1] * (2 / 3 + i) / (i + 1))
    def b_small(x):
        v = x ** (1 / 3); t = v; tot = 0.0
        for k, a in enumerate(ak):
            tot += a * t / (3 * k + 1); t *= x
        return 3 * tot
    def simpson(f, a, b, n=4000):
        h = (b - a) / n; tot = f(a) + f(b)
        for i in range(1, n): tot += (4 if i % 2 else 2) * f(a + i * h)
        return tot * h / 3
    RM = 0.5 ** (1 / 3)
    I_c = simpson(lambda r: (1 - r ** 3) ** (-4 / 3) * (Kb - 2 * b_small(r ** 3)) ** 2 * 3 * r * r, 0.0, RM)      # n from 1 to 2
    I = (simpson(lambda m: 3 * (3 * Kb - 2 * b_small(m ** 3)) ** 2, 0.0, RM)
         + simpson(lambda r: (1 - r ** 3) ** (-2 / 3) * (Kb + 2 * b_small(r ** 3)) ** 2 * 3 * r * r, 0.0, RM) + I_c)
    sigma_h = I / 81
    sigma_v = Kb * Kb / 3
    # sign classes in the box: the part of sigma_h where both ways are sums of positive cubes.  For 0 < n <= 1 the density of
    # x1^3 + x2^3 with both positive is n^(-1/3) Bt / 9, and for n > 1 only positive pairs occur.  A point with two positive and two
    # negative coordinates gives one pair of class 0 and two of class 2, so class 2 has exactly twice the measure of class 0.
    s0 = (3 * Kb * Kb + I_c) / 81
    common = 7 / 18 * L1 ** 3 * G
    return {"G": G, "sigma_value": sigma_v, "sigma_height": sigma_h, "points_by_value": common * sigma_v, "points_by_height": common * sigma_h,
            "primitive_pairs_by_value": common * sigma_v / (8 * 27), "primitive_pairs_by_height": common * sigma_h / 8, "C": common * sigma_v / (8 * 27 * 12),
            "sign_shares_by_height": [s0 / sigma_h, 1 - 3 * s0 / sigma_h, 2 * s0 / sigma_h]}


K = peyre()
res["constants"] = K
T11 = load(R11) if os.path.exists(R11) else None
if os.path.exists(R12):
    T12 = load(R12); NAME = "12"
else:                                   # only the pass over the first search's records is here: everything below is then about those
    T12 = T11; NAME = "11"; X0_12 = X0_11
d12 = T12["raw"]
res["records_of_the_search_for"] = NAME

# ---------------------------------------------------------------- 1. checks
print("1. CHECKS")
recs = d12["records"]
print("   search for %s: %d records in %d of %d ranges; equal to the count's total (number and fingerprint): %s" % (NAME, recs, d12["ranges_done"], d12["ranges"], d12["records_equal_count_total"]))
assert d12["ranges_done"] == d12["ranges"] and d12["records_equal_count_total"] is True
assert sum(sum(r) for r in T12["A"]) == recs and sum(n for _, n in d12["PW"]) == recs
A12, P12, H12 = cum(T12["A"]), cum(T12["P"]), cum(T12["H"])
k0_12 = max(k for k in range(NB) if EDG[k] <= X0_12)                       # the last edge at or below X0: all pairs below it are in the records
hmax12 = int((X0_12 // 2) ** (1 / 3))
kh_12 = max(k for k in range(NB) if EDG[k] <= hmax12)                      # heights are complete up to here: a pair of height B has n <= 2 B^3
print("   complete below X0 = %.4e: n-bins up to edge %d (10^%.2f); heights up to edge %d (10^%.2f = %.3e)" % (X0_12, k0_12, k0_12 / 20, kh_12, kh_12 / 20, EDG[kh_12]))
res["checks"] = {"records": recs, "last_complete_n_edge": k0_12, "last_complete_height_edge": kh_12}
# the first search's census at powers of ten
if os.path.exists(C11):
    c11 = json.load(open(C11)); cp = 0; ok = 0; tot = 0
    for k in range(0, 22):
        cp += c11["pairs_le"][k]; tot += 1
        ok += (A12[20 * (k + 1)] == cp)
    print("   all pairs below 10^1 ... 10^22 against the first search's census: equal at %d of %d powers of ten (below 10^22: %d)" % (ok, tot, A12[440]))
    res["checks"]["census_equal"] = [ok, tot]
# the plain search to 10^15
pb = os.path.join(OUT, "pairs_to_1e15.txt.gz")
if os.path.exists(pb):
    pa = [[0, 0, 0] for _ in range(NB + 1)]; pp = [[0, 0, 0] for _ in range(NB + 1)]; ph = [[0, 0, 0] for _ in range(NB + 1)]
    for ln in gzip.open(pb, "rt"):
        w = ln.split()
        if w[0] == "n": pa[int(w[1])][int(w[2])] += int(w[3]); pp[int(w[1])][int(w[2])] += int(w[4])
        elif w[0] == "h": ph[int(w[1])][int(w[2])] += int(w[3])
    kh_p = max(k for k in range(NB) if EDG[k] <= int((10 ** 15 // 2) ** (1 / 3)))
    for name, T in ((("12", T12), ("11", T11)) if NAME == "12" else (("11", T11),)):
        if T is None: continue
        ea = sum(1 for k in range(300) for c in range(3) if T["A"][k][c] != pa[k][c])
        ep = sum(1 for k in range(300) for c in range(3) if T["P"][k][c] != pp[k][c])
        eh = sum(1 for k in range(kh_p) for c in range(3) if T["H"][k][c] != ph[k][c])
        print("   records of the search for %s against the plain search to 10^15: cells that differ: all pairs %d of 900, primitive pairs %d of 900, by height %d of %d" % (name, ea, ep, eh, 3 * kh_p))
        res["checks"]["plain_search_vs_%s" % name] = [ea, ep, eh]
# the two searches against each other below X0 of the first
if T11 is not None and NAME == "12":
    k0_11 = max(k for k in range(NB) if EDG[k] <= X0_11); kh_11 = max(k for k in range(NB) if EDG[k] <= int((X0_11 // 2) ** (1 / 3)))
    ea = sum(1 for k in range(k0_11) for c in range(3) if T11["A"][k][c] != T12["A"][k][c])
    ep = sum(1 for k in range(k0_11) for c in range(3) if T11["P"][k][c] != T12["P"][k][c])
    eh = sum(1 for k in range(kh_11) for c in range(3) if T11["H"][k][c] != T12["H"][k][c])
    print("   the two searches against each other below 10^%.2f (X0 of the first is %.3e): cells that differ: all pairs %d of %d, primitive %d, by height %d of %d"
          % (k0_11 / 20, X0_11, ea, 3 * k0_11, ep, eh, 3 * kh_11))
    print("     pairs below 10^%.2f: %d in both; primitive: %d in both" % (k0_11 / 20, cum(T11["A"])[k0_11], cum(T11["P"])[k0_11]))
    res["checks"]["two_searches"] = [ea, ep, eh, k0_11, kh_11]

# ---------------------------------------------------------------- 2. primitive pairs up to x
print("2. PRIMITIVE PAIRS up to x (complete to 10^%.2f = %.3e)" % (k0_12 / 20, EDG[k0_12]))
tp = P12[k0_12]; ta = A12[k0_12]
print("   below %.3e: %d pairs, %d primitive (%.2f%%)" % (EDG[k0_12], ta, tp, 100 * tp / ta))
pts = [(log(EDG[k]), float(P12[k])) for k in range(180, k0_12 + 1)]          # from 10^9
res["primitive_by_value"] = {"below": str(EDG[k0_12]), "pairs": ta, "primitive": tp, "fits": {}}
for deg in (2, 3, 4):
    co, ms, mr = fit(pts, 1 / 3, deg, None, 40.0, 15.0)
    print("   %d points from 10^9: degree %d free: top coefficient %.5e, misfit %.2f of counting noise, rms %.2e" % (len(pts), deg, co[deg], ms, mr))
    res["primitive_by_value"]["fits"]["degree_%d" % deg] = {"coefficients": co, "misfit_sigma": ms, "rms_relative": mr}
pred = K["primitive_pairs_by_value"]
co3, _, _ = fit(pts, 1 / 3, 3, None, 40.0, 15.0)
print("   predicted top coefficient 12 C = %.5e; the free cubic has %.5e = %.4f of it" % (pred, co3[3], co3[3] / pred))
res["primitive_by_value"]["predicted_top"] = pred
res["primitive_by_value"]["profile"] = {}
for f_ in (0.90, 0.95, 0.98, 0.99, 1.00, 1.01, 1.02, 1.05, 1.10):
    co, ms, mr = fit(pts, 1 / 3, 3, f_ * pred, 40.0, 15.0)
    print("     top held at %.2f of the prediction: misfit %.2f of counting noise, rms %.2e" % (f_, ms, mr))
    res["primitive_by_value"]["profile"]["%.2f" % f_] = [ms, mr]
tb, eb, cb = fit_bins(P12, 180, k0_12, 1 / 3)
print("   the same cubic fitted to the %d separate bins from 10^9 (Poisson weights): top coefficient %.4f +- %.4f of the prediction; chi-square per degree of freedom %.2f"
      % (k0_12 - 180, tb / pred, eb / pred, cb))
res["primitive_by_value"]["bins_fit"] = {"top_over_predicted": tb / pred, "sigma": eb / pred, "chi2_per_dof": cb, "sigma_scaled": eb / pred * sqrt(max(cb, 1.0))}
co, ms, mr = fit(pts, 1 / 3, 3, pred, 40.0, 15.0)
print("   with the predicted top: primitive pairs up to x = x^(1/3) (%.6g + %.6g L + %.6g L^2 + %.6g L^3), L = ln x" % tuple(co))
res["primitive_by_value"]["cubic_with_predicted_top"] = co
i1 = os.path.join(OUT, "insights1.json")
if os.path.exists(i1):
    tr = json.load(open(i1)).get("transfer")
    if tr:
        q = tr["q0_q1_q2_q3"]; worst = 0.0; rows = []
        for k in range(180, k0_12 + 1):
            L = log(EDG[k]); m = math.exp(L / 3) * sum(q[i] * L ** i for i in range(4)); worst = max(worst, abs(m / P12[k] - 1))
            if k % 60 == 0 or k == k0_12: rows.append((k / 20, P12[k], m / P12[k] - 1))
        print("   the cubic that section 8 of insights1.py derived from ALL pairs, against these counts: largest difference %.3f%% from 10^9 up" % (100 * worst))
        for e, n, r in rows: print("     below 10^%.2f: %d primitive pairs counted, derived cubic %+.3f%%" % (e, n, 100 * r))
        res["primitive_by_value"]["derived_cubic_worst"] = worst
        res["primitive_by_value"]["derived_cubic_rows"] = rows
        w18 = max(abs(math.exp(log(EDG[k]) / 3) * sum(q[i] * log(EDG[k]) ** i for i in range(4)) / P12[k] - 1) for k in range(360, k0_12 + 1))
        print("     from 10^18 up the largest difference is %.4f%%" % (100 * w18))
        res["primitive_by_value"]["derived_cubic_worst_from_1e18"] = w18

# ---------------------------------------------------------------- 3. the usual height
print("3. BY LARGEST COORDINATE (the usual height; complete to B = 10^%.2f = %.3e)" % (kh_12 / 20, EDG[kh_12]))
th = H12[kh_12]
print("   primitive pairs with x1, y1, x2, y2 all at most %.3e in size: %d  (8 points of the surface each: %d points)" % (EDG[kh_12], th, 8 * th))
ph_ = [(log(EDG[k]), float(H12[k])) for k in range(60, kh_12 + 1)]           # from B = 1,000
res["by_height"] = {"B": EDG[kh_12], "primitive_pairs": th, "fits": {}, "profile": {}}
for deg in (2, 3, 4):
    co, ms, mr = fit(ph_, 1.0, deg, None, 13.0, 5.0)
    print("   %d points from B = 1,000: degree %d free: top coefficient %.5e, misfit %.2f of counting noise, rms %.2e" % (len(ph_), deg, co[deg], ms, mr))
    res["by_height"]["fits"]["degree_%d" % deg] = {"coefficients": co, "misfit_sigma": ms, "rms_relative": mr}
predh = K["primitive_pairs_by_height"]
coh, _, _ = fit(ph_, 1.0, 3, None, 13.0, 5.0)
print("   predicted top coefficient (Peyre) %.5e; the free cubic has %.5e = %.4f of it" % (predh, coh[3], coh[3] / predh))
res["by_height"]["predicted_top"] = predh; res["by_height"]["free_top_over_predicted"] = coh[3] / predh
for f_ in (0.90, 0.95, 0.98, 0.99, 1.00, 1.01, 1.02, 1.05, 1.10):
    co, ms, mr = fit(ph_, 1.0, 3, f_ * predh, 13.0, 5.0)
    print("     top held at %.2f of the prediction: misfit %.2f of counting noise, rms %.2e" % (f_, ms, mr))
    res["by_height"]["profile"]["%.2f" % f_] = [ms, mr]
tbh, ebh, cbh = fit_bins(H12, 60, kh_12, 1.0)
print("   the same cubic fitted to the %d separate bins from B = 1,000 (Poisson weights): top coefficient %.4f +- %.4f of the prediction; chi-square per degree of freedom %.2f;"
      % (kh_12 - 60, tbh / predh, ebh / predh, cbh))
print("     with the error scaled by that scatter: +- %.4f.  The running totals are not separate counts, so the fits of them above carry no error of their own." % (ebh / predh * sqrt(max(cbh, 1.0))))
res["by_height"]["bins_fit"] = {"top_over_predicted": tbh / predh, "sigma": ebh / predh, "chi2_per_dof": cbh, "sigma_scaled": ebh / predh * sqrt(max(cbh, 1.0))}
# Peyre and Tschinkel (arXiv:math/0009092, the table for the surface they call S8) print theta = 4.904057e-2 with the real density
# 6.121864, computed numerically, and 12,137,664 points of height at most 100,000.  The closed form here gives the real density
# 6.044151 (insights1.py, section 9, with three checks), so their constant is 1.0129 times the one used above.
PT_THETA, PT_N = 4.904057e-2, 12137664
ratio_pt = PT_THETA / K["points_by_height"]
co, ms, mr = fit(ph_, 1.0, 3, PT_THETA / 8, 13.0, 5.0)
print("   Peyre and Tschinkel's printed constant is %.4f of the one above (their real density 6.121864, ours %.6f); top held there: misfit %.2f, rms %.2e" % (ratio_pt, K["sigma_height"], ms, mr))
print("   their count of points of height at most 100,000: %d; 8 x (primitive pairs with largest coordinate below 100,000) here: %d (difference %d)" % (PT_N, 8 * H12[100], PT_N - 8 * H12[100]))
res["by_height"]["peyre_tschinkel"] = {"theta": PT_THETA, "ratio_to_ours": ratio_pt, "misfit_sigma": ms, "rms_relative": mr, "their_points_1e5": PT_N, "ours_8x_pairs_below_1e5": 8 * H12[100]}
for lo in (80, 100, 120):
    pl = [(log(EDG[k]), float(H12[k])) for k in range(lo, kh_12 + 1)]
    co, ms, mr = fit(pl, 1.0, 3, None, 13.0, 5.0)
    print("   fitted from B = 10^%d only: free top %.5e = %.4f of the prediction, misfit %.2f" % (lo // 20, co[3], co[3] / predh, ms))
    res["by_height"]["fits"]["from_1e%d" % (lo // 20)] = {"top_over_predicted": co[3] / predh, "misfit_sigma": ms}
for e in (3, 4, 5, 6, 7, 8):
    k = 20 * e
    if k <= kh_12:
        B = EDG[k]; lead = predh * B * log(B) ** 3
        print("     B = 10^%d: %d primitive pairs; the leading term alone would give %.0f (%.1f%% of the count)" % (e, H12[k], lead, 100 * lead / H12[k]))

# ---------------------------------------------------------------- 4. sign classes
print("4. SIGN CLASSES of primitive pairs (predicted limits: 1/9 two sums, 4/9 one of each, 4/9 two differences)")
res["signs"] = {"by_value": [], "by_height": []}
S = [cum(T12["P"], (c,)) for c in range(3)]
for k in [k for k in (180, 240, 300, 360, 420, 480) if k < k0_12] + [k0_12]:
    t = sum(s[k] for s in S)
    print("   n below 10^%.2f: %.2f%%  %.2f%%  %.2f%%   (%d pairs)" % (k / 20, 100 * S[0][k] / t, 100 * S[1][k] / t, 100 * S[2][k] / t, t))
    res["signs"]["by_value"].append([k / 20, S[0][k] / t, S[1][k] / t, S[2][k] / t, t])
SH = [cum(T12["H"], (c,)) for c in range(3)]
sh_ = K["sign_shares_by_height"]
print("   by largest coordinate the predicted limits are different: %.2f%%  %.2f%%  %.2f%%  (the real density of the box; class 2 is exactly twice class 0)" % (100 * sh_[0], 100 * sh_[1], 100 * sh_[2]))
off = max(abs(SH[2][k] - 2 * SH[0][k]) for k in range(kh_12 + 1))
print("   check: (pairs of class 2) - 2 x (pairs of class 0) by largest coordinate, at every edge up to 10^%.2f: at most %d in size (of %d pairs)" % (kh_12 / 20, off, SH[2][kh_12]))
res["signs"]["class2_minus_twice_class0_max"] = off
for k in [k for k in (60, 80, 100, 120, 140, 160) if k < kh_12] + [kh_12]:
    t = sum(s[k] for s in SH)
    print("   largest coordinate below 10^%.2f: %.2f%%  %.2f%%  %.2f%%   (%d pairs)" % (k / 20, 100 * SH[0][k] / t, 100 * SH[1][k] / t, 100 * SH[2][k] / t, t))
    res["signs"]["by_height"].append([k / 20, SH[0][k] / t, SH[1][k] / t, SH[2][k] / t, t])

# ---------------------------------------------------------------- 5. own rows of all pairs
print("5. OWN ROWS of all pairs (the Cap Theorem proves row product <= 0.80883 n^(4/9) for a pair of ways)")
mr_ = d12.get("max_rho"); mp_ = d12.get("max_product")
if mr_: print("   largest (own-row product) / n^(4/9) over all %d records: %s at n = %s (sums %d and %d)" % (recs, mr_[0], mr_[1], mr_[2], mr_[3]))
if mp_: print("   largest own-row product: %s at n = %s" % (mp_[0], mp_[1]))
rh = {0: {}, 1: {}}
for b, i, n in d12["RH"]: rh[b][i] = rh[b].get(i, 0) + n
below = sum(rh[1].values())
if below:
    shares = {}
    for thr in (0.005, 0.05, 0.1, 0.25, 0.5, 0.7):
        shares[thr] = sum(n for i, n in rh[1].items() if (i + 1) / 200 <= thr + 1e-12) / below
    top_bins = [(i / 200, rh[1][i]) for i in sorted(rh[1]) if i >= 140]
    print("   pairs with n <= X0: %d; share with ratio below 0.005: %.2f%%, below 0.05: %.2f%%, below 0.1: %.3f%%, below 0.25: %.3f%%, below 0.5: %.4f%%, below 0.7: %.5f%%"
          % (below, 100 * shares[0.005], 100 * shares[0.05], 100 * shares[0.1], 100 * shares[0.25], 100 * shares[0.5], 100 * shares[0.7]))
    print("   pairs with n <= X0 and ratio at least 0.70, by bins of 0.005: %s" % top_bins)
    res["rows"] = {"max_rho": mr_, "max_product": mp_, "shares_below": {str(k): v for k, v in shares.items()}, "top_bins": top_bins, "pairs_below_X0": below}
th_ = {}
for b, t, n in d12["TH"]: th_[(b, t)] = n
alln = sum(n for (b, t), n in th_.items() if t == 289433581691)
print("   pairs by own-row product (all %d records): %s" % (recs, ", ".join("<= %s: %.2f%%" % (format(t, ","), 100 * (th_.get((0, t), 0) + th_.get((1, t), 0)) / recs) for t in (36, 392, 1308, 7320, 10 ** 6, 10 ** 8, 10 ** 10))))
pw = {i: n for i, n in d12["PW"]}
print("   own row from the sums s1, s2: %.1f%%; from x1 - x2, y1 - y2: %.1f%%; from x1 - y2, y1 - x2: %.1f%%" % (100 * pw[0] / recs, 100 * pw[1] / recs, 100 * pw[2] / recs))
res.setdefault("rows", {})["pairing_shares"] = [pw[i] / recs for i in range(3)]

json.dump(res, open(os.path.join(OUT, "insights2.json"), "w"), indent=1)
print("seconds %.0f" % (time.time() - t00))
