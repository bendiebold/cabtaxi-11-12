#!/usr/bin/env python3
# find_candidates.py : numbers with r ways as a sum of two integer cubes, for r = 13 to 100.  Each one is an
# upper bound for Cabtaxi(r).  They are built from the rational points of the curves x^3 + y^3 = M z^3 that the
# search for Cabtaxi(12) met.  Standard library only.
#
#   python3 find_candidates.py              runs the search (some minutes), prints a report, and writes beside this
#                                           file candidates_13_to_100.txt, candidates_13_to_100_ways.json.gz and
#                                           find_candidates.txt
#   python3 find_candidates.py --verify     writes nothing; exits 1 unless the numbers and ways it finds equal the
#                                           ones in candidates_13_to_100_ways.json.gz
#   python3 find_candidates.py --selftest   tests the optimizer of step 4 against brute force on small random cases
#   option  --curves M,M,...                only these curves
#
# How it works
#   1. A way x^3 + y^3 = M j^3 is a rational point (X : Y : Z) of the curve x^3 + y^3 = M z^3 whose denominator Z
#      divides j: then x = X j / Z and y = Y j / Z.  Every way arises so (lemma in the write-up).
#   2. For each of the 56 curves listed in ../cabtaxi12/insights/insights1.json (the curves of the numbers with
#      nine or more ways up to the Cabtaxi(12) value), take the independent points given there and form every
#      whole-number combination of them with canonical height at most H_MAX.
#   3. Keep the points whose denominator divides a test number made of the primes below P_MAX (each prime to a
#      bounded power).  The program checks that this loses nothing: no enumerated point has a denominator made
#      of those primes alone that the test number does not take.  So the kept points are exactly the
#      enumerated points whose denominator is made of primes below P_MAX.
#   4. For every r and every curve, find the least j that at least r of the kept denominators divide.  This is
#      solved exactly.  Write j as a product of prime powers; each level of a prime p costs ln p, and a point is
#      served once every level its denominator needs is bought.  For a price L per point, the purchase that
#      maximizes L * (points served) - cost is found by one minimum cut (a project-selection network).  Varying
#      L gives the purchases on the lower convex hull of (points served, cost), and each of them is the cheapest
#      for its number of points.  For the numbers of points between two hull vertices the cut gives a lower
#      bound, and a branch and bound over single levels (bought or forbidden) closes the gap.
#   5. For every r take the least number M j^3 over the curves, list its ways, and check each way in whole numbers.
#
# What the result is: for every r, the least number M j^3 such that at least r of the kept points have a
# denominator dividing j.  What it is not: a proof that no smaller number has r ways.  A smaller number would have
# to use another curve, a point outside the whole-number combinations of the listed points, a point of height
# above H_MAX, or a prime above P_MAX.
#
# Exact arithmetic.  The costs are the whole numbers floor(10^400 ln p).  Two different whole numbers below 10^380
# differ in logarithm by more than 10^-381, and the rounding of a purchase is below 10^-390, so comparing costs
# decides which of two numbers j is smaller without error.  (On a curve whose least j is above 10^380 the cost
# decides it only up to a factor 1 + 10^-380; step 5 checks that such a curve loses by a factor above 2.)
# Floating point is used only for the heights that order the enumeration in step 2.
import gzip, heapq, itertools, json, math, os, random, sys, time
from decimal import Decimal, getcontext
from math import gcd, log

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
H_MAX = 140.0          # canonical height bound of the enumeration
P_MAX = 100000         # primes allowed in a denominator
R_LO, R_HI = 13, 100   # the numbers of ways that are written out
DIGITS = 400           # the costs are floor(10^DIGITS * ln p)
OUT = []


def say(s="", note=""):
    """a line of the report; the note (timing) goes to the screen only"""
    print(s + note, flush=True); OUT.append(s)


def ratio(a, b):
    """a / b for whole numbers of any size, as a short string"""
    q = a // b
    if q < 10 ** 15: return "%.4g" % (a / b)
    d = len(str(q)) - 1
    return "%.3fe+%d" % (q / 10 ** d, d)


# ------------------------------------------------------------------ the curve x^3 + y^3 = M z^3
EO = (1, -1, 0)                                   # the point at infinity, the zero of the group


def e_norm(P):
    x, y, z = P
    g = gcd(gcd(abs(x), abs(y)), abs(z)); x, y, z = x // g, y // g, z // g
    if z < 0 or (z == 0 and x < 0): x, y, z = -x, -y, -z
    return (x, y, z)


def e_neg(P):
    return (P[1], P[0], P[2])


def e_add(P, Q, M):
    if P[2] == 0: return Q
    if Q[2] == 0: return P
    if P == e_neg(Q): return EO
    x1, y1, z1 = P; x2, y2, z2 = Q
    if P == Q:
        a, b = x1 ** 3, y1 ** 3
        T = (x1 * (a + 2 * b), -y1 * (2 * a + b), z1 * (a - b))
    else:
        T12 = x1 * x1 * x2 + y1 * y1 * y2 - M * z1 * z1 * z2
        T21 = x1 * x2 * x2 + y1 * y2 * y2 - M * z1 * z2 * z2
        T = (T21 * x1 - T12 * x2, T21 * y1 - T12 * y2, T21 * z1 - T12 * z2)
    return e_norm(e_neg(T))


def e_mul(P, k, M):
    if k < 0: return e_mul(e_neg(P), -k, M)
    R, Q = EO, P
    while k:
        if k & 1: R = e_add(R, Q, M)
        Q = e_add(Q, Q, M); k >>= 1
    return R


def biglog(v):
    v = abs(v); b = v.bit_length()
    return log(v) if b < 1000 else log(v >> (b - 900)) + (b - 900) * log(2)


def e_h(P, M, nd=4):
    """canonical height, from the size of 2^nd P"""
    if P[2] == 0: return 0.0
    for _ in range(nd): P = e_add(P, P, M)
    return max(biglog(P[0]), biglog(P[1]), biglog(P[2])) / 4 ** nd if P[2] else 0.0


def e_pair(P, Q, M):
    return (e_h(e_add(P, Q, M), M) - e_h(e_add(P, e_neg(Q), M), M)) / 4


def gram(M, basis):
    r = len(basis); G = [[0.0] * r for _ in range(r)]
    for i in range(r):
        G[i][i] = e_h(basis[i], M)
        for j in range(i + 1, r): G[i][j] = G[j][i] = e_pair(basis[i], basis[j], M)
    return G


def e_enum(G, H):
    """whole-number vectors c with c G c <= H, one of each pair +-c, each with its height"""
    r = len(G)
    d = [0.0] * r; u = [[0.0] * r for _ in range(r)]; A = [row[:] for row in G]
    for i in range(r):
        d[i] = A[i][i]
        for j in range(i + 1, r): u[i][j] = A[i][j] / d[i]
        for j in range(i + 1, r):
            for k in range(j, r): A[j][k] -= u[i][j] * A[i][k]; A[k][j] = A[j][k]
    out = []

    def rec(i, c, left):
        if i < 0:
            if any(c):
                first = next(t for t in c if t)
                if first > 0: out.append((H - left, tuple(c)))
            return
        ctr = -sum(u[i][j] * c[j] for j in range(i + 1, r)); rad = math.sqrt(max(left, 0.0) / d[i])
        for t in range(math.ceil(ctr - rad - 1e-9), math.floor(ctr + rad + 1e-9) + 1):
            c[i] = t; rec(i - 1, c, left - d[i] * (t - ctr) ** 2)
        c[i] = 0
    rec(r - 1, [0] * r, H)
    return out


def build(M, basis, c, cache):
    P = EO
    for i, t in enumerate(c):
        if t:
            if (i, t) not in cache: cache[(i, t)] = e_mul(basis[i], t, M)
            P = e_add(P, cache[(i, t)], M)
    return P


def primes_to(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def factor_small(z, primes):
    f = {}
    for p in primes:
        if z == 1: break
        if z % p == 0:
            e = 0
            while z % p == 0: z //= p; e += 1
            f[p] = e
    assert z == 1
    return f


# ------------------------------------------------------------------ step 4: minimum cuts and branch and bound
INF = 1 << 3000


class Dinic:
    """maximum flow with whole-number capacities"""
    def __init__(self, n):
        self.n = n; self.to = []; self.cap = []; self.adj = [[] for _ in range(n)]

    def add(self, u, v, c):
        self.adj[u].append(len(self.to)); self.to.append(v); self.cap.append(c)
        self.adj[v].append(len(self.to)); self.to.append(u); self.cap.append(0)

    def maxflow(self, s, t):
        to, cap, adj, n = self.to, self.cap, self.adj, self.n
        while True:
            level = [-1] * n; level[s] = 0; q = [s]
            for u in q:
                for e in adj[u]:
                    v = to[e]
                    if cap[e] > 0 and level[v] < 0: level[v] = level[u] + 1; q.append(v)
            if level[t] < 0: return
            it = [0] * n

            def dfs(u, f):
                if u == t: return f
                while it[u] < len(adj[u]):
                    e = adj[u][it[u]]; v = to[e]
                    if cap[e] > 0 and level[v] == level[u] + 1:
                        d = dfs(v, f if f < cap[e] else cap[e])
                        if d > 0:
                            cap[e] -= d; cap[e ^ 1] += d; return d
                    it[u] += 1
                return 0
            while dfs(s, INF): pass

    def source_side(self, s):
        seen = [False] * self.n; seen[s] = True; q = [s]
        for u in q:
            for e in self.adj[u]:
                v = self.to[e]
                if self.cap[e] > 0 and not seen[v]: seen[v] = True; q.append(v)
        return seen


class Problem:
    """points: for each kept point the factorization {prime: exponent} of its denominator.
    w[p]: the cost of one level of the prime p, a whole number.
    A purchase is a vector of exponents e; it serves the points whose exponents are all at most e; it costs
    sum e[p] w[p].  least(r) returns the cheapest purchase that serves at least r points."""
    def __init__(self, points, w):
        self.pl = sorted({p for f in points for p in f}); self.ix = {p: k for k, p in enumerate(self.pl)}
        self.A = [{self.ix[p]: e for p, e in f.items()} for f in points]
        self.w = [w[p] for p in self.pl]; self.m = len(self.pl)
        self.top = [max((a.get(k, 0) for a in self.A), default=0) for k in range(self.m)]
        self.cuts = 0; self.nodes = 0

    def count(self, e):
        return sum(1 for a in self.A if all(v <= e[k] for k, v in a.items()))

    def cost(self, e):
        return sum(self.w[k] * e[k] for k in range(self.m))

    def node(self, lo, hi):
        """a subproblem lo <= e <= hi: the points still possible, and what each needs above lo"""
        alive = [a for a in self.A if all(v <= hi[k] for k, v in a.items())]
        need = [{k: v for k, v in a.items() if v > lo[k]} for a in alive]
        free = sum(1 for nd in need if not nd)
        return free, [nd for nd in need if nd]

    def closure(self, lo, free, need, num, den):
        """the purchase above lo that maximizes (num/den) * (points served) - cost: one minimum cut.
        Network: source -> point (capacity num), point -> its top level of each prime (no limit),
        level -> the level below it (no limit), level -> sink (its cost times den).  The source side of the
        minimum cut is the least optimal purchase."""
        items = {}
        for nd in need:
            for k, v in nd.items():
                for lv in range(lo[k] + 1, v + 1): items.setdefault((k, lv), len(items))
        n = len(need); S, T = n + len(items), n + len(items) + 1
        g = Dinic(n + len(items) + 2)
        for i, nd in enumerate(need):
            g.add(S, i, num)
            for k, v in nd.items(): g.add(i, n + items[(k, v)], INF)
        for (k, lv), nodeid in items.items():
            g.add(n + nodeid, T, self.w[k] * den)
            if lv > lo[k] + 1: g.add(n + nodeid, n + items[(k, lv - 1)], INF)
        g.maxflow(S, T); side = g.source_side(S); self.cuts += 1
        e = list(lo)
        for (k, lv), nodeid in items.items():
            if side[n + nodeid] and lv > e[k]: e[k] = lv
        cnt = free + sum(1 for nd in need if all(v <= e[k] for k, v in nd.items()))
        cst = sum(self.w[k] * (e[k] - lo[k]) for k in range(self.m))
        return cnt, cst, e

    def bracket(self, lo, hi, r):
        """('none',) if fewer than r points are possible; ('exact', cost, e) if the cheapest purchase for r points
        is a hull vertex; else ('gap', A, B) with neighbouring hull vertices (count, cost, e), A.count < r < B.count.
        Costs are counted above lo."""
        free, need = self.node(lo, hi)
        if free + len(need) < r: return ("none",)
        if free >= r: return ("exact", 0, list(lo))
        eall = list(lo)
        for nd in need:
            for k, v in nd.items():
                if v > eall[k]: eall[k] = v
        A = (free, 0, list(lo))
        B = (free + len(need), sum(self.w[k] * (eall[k] - lo[k]) for k in range(self.m)), eall)
        while True:
            if B[0] == r: return ("exact", B[1], B[2])
            num = B[1] - A[1]; den = B[0] - A[0]
            cnt, cst, e = self.closure(lo, free, need, num, den)
            if num * cnt - cst * den > num * A[0] - A[1] * den:        # strictly above the chord from A to B
                if cnt == r: return ("exact", cst, e)
                if cnt < r: A = (cnt, cst, e)
                else: B = (cnt, cst, e)
            else:
                return ("gap", A, B)

    def least(self, r):
        """(cost, e) of the cheapest purchase serving at least r points, or (None, None) if there is none"""
        best = [None, None]
        heap = []; tick = itertools.count()

        def push(lo, hi):
            self.nodes += 1
            fixed = sum(self.w[k] * lo[k] for k in range(self.m))
            res = self.bracket(lo, hi, r)
            if res[0] == "none": return
            if res[0] == "exact":
                c = fixed + res[1]
                if best[0] is None or c < best[0]: best[0] = c; best[1] = res[2]
                return
            A, B = res[1], res[2]
            if best[0] is None or fixed + B[1] < best[0]: best[0] = fixed + B[1]; best[1] = B[2]
            # lower bound of the subproblem: the chord from A to B at r, kept as a fraction lbn / lbd
            lbd = B[0] - A[0]; lbn = (fixed + A[1]) * lbd + (B[1] - A[1]) * (r - A[0])
            if lbn >= best[0] * lbd: return
            heapq.heappush(heap, (lbn // lbd, next(tick), lbn, lbd, lo, hi, A[2], B[2]))
        push([0] * self.m, list(self.top))
        while heap:
            _, _, lbn, lbd, lo, hi, eA, eB = heapq.heappop(heap)
            if lbn >= best[0] * lbd: continue
            k = max((k for k in range(self.m) if eA[k] < eB[k]), key=lambda k: self.w[k])
            lv = eA[k] + 1
            lo2 = list(lo); lo2[k] = lv; push(lo2, hi)             # this level is bought
            hi2 = list(hi); hi2[k] = lv - 1; push(lo, hi2)          # this level is forbidden
        return best[0], best[1]


def selftest():
    random.seed(7)
    bad = cases = 0
    for trial in range(400):
        npts = random.randint(4, 11)
        ps = random.sample([2, 3, 5, 7, 11, 13, 17, 19], random.randint(3, 6))
        pts = [{p: random.randint(1, 3) for p in random.sample(ps, random.randint(0, min(3, len(ps))))} for _ in range(npts)]
        w = {p: int(Decimal(p).ln() * 10 ** DIGITS) for p in ps}
        pr = Problem(pts, w)
        bf = {}
        for e in itertools.product(*[range(t + 1) for t in pr.top]):
            c = pr.count(e); cs = pr.cost(e)
            for r in range(1, c + 1):
                if r not in bf or cs < bf[r]: bf[r] = cs
        for r in range(1, npts + 1):
            c, e = pr.least(r); cases += 1
            if (c is None) != (r not in bf) or (c is not None and (c != bf[r] or pr.count(e) < r or pr.cost(e) != c)): bad += 1
    print("self-test of the optimizer against brute force: %d cases, %d disagreements" % (cases, bad))
    return bad


def fact_str(f):
    return " ".join(("%d^%d" % (p, e)) if e > 1 else str(p) for p, e in sorted(f.items()))


def ranges(v):
    out = []; a = b = v[0]
    for x in v[1:]:
        if x == b + 1: b = x
        else: out.append((a, b)); a = b = x
    out.append((a, b))
    return ", ".join(str(a) if a == b else "%d to %d" % (a, b) for a, b in out)


def main():
    args = sys.argv[1:]
    getcontext().prec = DIGITS + 30
    if "--selftest" in args:
        sys.exit(1 if selftest() else 0)
    verify = "--verify" in args
    only = set(args[args.index("--curves") + 1].split(",")) if "--curves" in args else None
    t0 = time.time()
    EL = json.load(open(os.path.join(ROOT, "cabtaxi12", "insights", "insights1.json")))["elliptic"]
    PUB = json.load(open(os.path.join(HERE, "published_bounds.json")))
    primes = primes_to(P_MAX)
    JTEST = 1
    for p in primes: JTEST *= p ** max(1, int(30 / math.log2(p)))
    RAD = 1
    for p in primes: RAD *= p
    ncurves = len(EL["independent_points"]) if only is None else len(only)
    say("find_candidates.py : numbers with r ways as a sum of two integer cubes, r = %d to %d" % (R_LO, R_HI))
    say("curves: %d ; height bound %.0f ; primes in a denominator below %d" % (ncurves, H_MAX, P_MAX))
    say()
    say("curve M | independent points | points of height <= %.0f | kept | highest kept | largest prime kept" % H_MAX)
    curves = sorted(EL["independent_points"], key=lambda s: (-EL["rank_lower_bounds"][s], int(s)))
    D = {}; BEST = {}
    tot_pts = tot_kept = tot_cuts = tot_nodes = tot_over = 0; hmax_all = 0.0
    for Ms in curves:
        if only is not None and Ms not in only: continue
        M = int(Ms); basis = [tuple(b) for b in EL["independent_points"][Ms]]
        for X, Y, Zc in basis: assert X ** 3 + Y ** 3 == M * Zc ** 3
        G = gram(M, basis)
        out = e_enum(G, H_MAX)
        cache = {}; pts = []
        for h, c in out:
            P = build(M, basis, c, cache)
            if JTEST % P[2] == 0:
                assert P[0] ** 3 + P[1] ** 3 == M * P[2] ** 3
                pts.append((h, P))
            else:
                # is the denominator made of the primes below P_MAX all the same, with a power above the test number's?
                z = P[2]; g = math.gcd(z, RAD)
                while g > 1:
                    while z % g == 0: z //= g
                    g = math.gcd(z, RAD)
                if z == 1: tot_over += 1
        facs = [factor_small(P[2], primes) for h, P in pts]
        used = sorted({p for f in facs for p in f})
        w = {p: int(Decimal(p).ln() * 10 ** DIGITS) for p in used}
        pr = Problem(facs, w)
        best = {}
        for r in range(R_LO, min(R_HI, len(pts)) + 1):
            c, e = pr.least(r)
            j = 1
            for k, v in enumerate(e): j *= pr.pl[k] ** v
            assert sum(1 for h, P in pts if j % P[2] == 0) >= r
            best[r] = j
        D[M] = pts; BEST[M] = best
        hmax = max(h for h, P in pts); hmax_all = max(hmax_all, hmax)
        tot_pts += len(out); tot_kept += len(pts); tot_cuts += pr.cuts; tot_nodes += pr.nodes
        say("%d | %d | %d | %d | %.0f | %d" % (M, len(basis), len(out), len(pts), hmax, max(used)), "   [%.0f s]" % (time.time() - t0))
    say()
    say("points enumerated: %d ; kept: %d ; the highest kept point has height %.0f" % (tot_pts, tot_kept, hmax_all))
    say("enumerated points with a denominator made of primes below %d that the test number does not take: %d" % (P_MAX, tot_over))
    assert tot_over == 0, "the kept points are not all the points with such a denominator: change the test number"
    say("minimum cuts solved: %d ; subproblems of the branch and bound: %d" % (tot_cuts, tot_nodes))

    # ---- the published bounds
    pub = {int(r): int(v) for r, v in PUB["boyer_page"].items()}
    src = {r: "Boyer" for r in pub}
    for r in sorted(int(k) for k in PUB["su_2016_multipliers"]):
        pub[r] = PUB["su_2016_multipliers"][str(r)] ** 3 * pub[r - 1]; src[r] = "Su"

    # ---- step 5
    rows = []; ways_out = {}
    for r in range(R_LO, R_HI + 1):
        cands = sorted((M * BEST[M][r] ** 3, M) for M in BEST if r in BEST[M])
        n, M = cands[0]; j = BEST[M][r]
        # the comparison of costs is exact for j below 10^(DIGITS - 20); a curve whose least j is larger must lose clearly
        assert j < 10 ** (DIGITS - 20)
        assert all(BEST[M2][r] < 10 ** (DIGITS - 20) or n2 > 2 * n for n2, M2 in cands[1:])
        ws = set()
        for h, (X, Y, Zc) in D[M]:
            if j % Zc == 0:
                k = j // Zc; x, y = X * k, Y * k
                assert x ** 3 + y ** 3 == n
                ws.add((max(x, y), min(x, y)))
        ws = sorted(ws, key=lambda w_: w_[0] + w_[1])
        assert len(ws) >= r and n == M * j ** 3
        jf = factor_small(j, primes)
        if r in pub:
            who = "Boyer's page" if src[r] == "Boyer" else "Su 2016"
            if n == pub[r]: rel = "equal to " + who
            elif n < pub[r]: rel = "smaller than %s, by a factor %s" % (who, ratio(pub[r], n))
            else: rel = "LARGER than %s, by a factor %s" % (who, ratio(n, pub[r]))
        else:
            rel = "no published bound found"
        nxt = ("%s (M = %d)" % (ratio(cands[1][0], n), cands[1][1])) if len(cands) > 1 else "-"
        rows.append((r, n, M, j, jf, len(ws), rel, nxt))
        ways_out[str(r)] = {"n": str(n), "M": M, "j": str(j), "j_factors": fact_str(jf), "ways": [[str(a), str(b)] for a, b in ws]}

    eq_b = [r for r, n, M, j, jf, k, rel, nx in rows if rel == "equal to Boyer's page"]
    sm_b = [r for r, n, M, j, jf, k, rel, nx in rows if rel.startswith("smaller than Boyer")]
    eq_s = [r for r, n, M, j, jf, k, rel, nx in rows if rel == "equal to Su 2016"]
    sm_s = [r for r, n, M, j, jf, k, rel, nx in rows if rel.startswith("smaller than Su")]
    lg = [r for r, n, M, j, jf, k, rel, nx in rows if rel.startswith("LARGER")]
    none = [r for r, n, M, j, jf, k, rel, nx in rows if rel.startswith("no published")]
    say()
    say("against the published bounds (published_bounds.json)")
    say("  equal to Boyer's page (13 to 42 ways)  : %s" % (ranges(eq_b) if eq_b else "none"))
    say("  smaller than Boyer's page              : %s" % (", ".join("%d (x%s)" % (r, ratio(pub[r], n)) for r, n, M, j, jf, k, rel, nx in rows if r in sm_b) or "none"))
    say("  equal to Su 2016 (43 to 57 ways)       : %s" % (ranges(eq_s) if eq_s else "none"))
    say("  smaller than Su 2016                   : %s" % (", ".join("%d (x%s)" % (r, ratio(pub[r], n)) for r, n, M, j, jf, k, rel, nx in rows if r in sm_s) or "none"))
    say("  larger than a published bound          : %s" % (lg if lg else "none"))
    say("  no published bound found               : %s" % (ranges(none) if none else "none"))
    say()
    byM = {}
    for r, n, M, j, jf, k, rel, nx in rows: byM.setdefault(M, []).append(r)
    say("curves of the numbers found:")
    for M in sorted(byM, key=lambda m_: byM[m_][0]):
        say("  M = %d : %s" % (M, ranges(byM[M])))
    say()
    say("ways | digits | curve M | largest prime of j | ways listed | the next curve's least number is larger by | against the published bound")
    for r, n, M, j, jf, k, rel, nx in rows:
        say("%4d | %4d | %12d | %6d | %3d | %28s | %s" % (r, len(str(n)), M, max(jf), k, nx, rel))
    print("seconds: %.0f" % (time.time() - t0), flush=True)

    if verify:
        old = json.load(gzip.open(os.path.join(HERE, "candidates_13_to_100_ways.json.gz"), "rt"))
        diff = [r for r in ways_out if r not in old or old[r]["n"] != ways_out[r]["n"] or old[r]["ways"] != ways_out[r]["ways"]]
        print("numbers and ways equal to candidates_13_to_100_ways.json.gz: %s" % ("yes, all %d" % len(ways_out) if not diff else "NO, differences at r = %s" % diff))
        sys.exit(1 if diff else 0)

    lines = ["# Numbers with r ways as a sum of two integer cubes, r = %d to %d.  Each is an upper bound for Cabtaxi(r)." % (R_LO, R_HI),
             "# Each number is M * j^3.  Its ways are in candidates_13_to_100_ways.json.gz; check_candidates.py checks them all.",
             "# Written by find_candidates.py, which says how they were found.  The comparison is with the bounds on Christian",
             "# Boyer's page (13 to 42 ways) and in P.-C. Su, J. Integer Sequences 19 (2016), Article 16.4.3 (43 to 57 ways);",
             "# see published_bounds.json for how those were read.",
             "# ways | digits | M | j | ways listed | against the published bound | the number"]
    for r, n, M, j, jf, k, rel, nx in rows:
        lines.append("%d | %d | %d | %s | %d | %s | %d" % (r, len(str(n)), M, fact_str(jf), k, rel, n))
    open(os.path.join(HERE, "candidates_13_to_100.txt"), "w").write("\n".join(lines) + "\n")
    blob = json.dumps(ways_out, indent=0).encode()
    with open(os.path.join(HERE, "candidates_13_to_100_ways.json.gz"), "wb") as fh:
        with gzip.GzipFile(fileobj=fh, mode="wb", mtime=0, filename="") as f: f.write(blob)
    open(os.path.join(HERE, "find_candidates.txt"), "w").write("\n".join(OUT) + "\n")
    print("written: candidates_13_to_100.txt, candidates_13_to_100_ways.json.gz, find_candidates.txt")


if __name__ == "__main__":
    main()
