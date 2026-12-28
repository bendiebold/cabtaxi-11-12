#!/usr/bin/env python3
"""plan12.py TARGET HEAVY out.json : cut the table of rows of the Cabtaxi(12) search into jobs.

The table: all pairs (A, d) with 1 <= A <= K, 1 <= d <= min(K // A, DMAX).
A job is a rectangle [Alo, Ahi] x [dlo, dhi] and a number of parts.  parts > 1 only for a single heavy row
(Alo = Ahi, dlo = dhi): it is run in that many parts with rs18 (RS_PART=p/parts) and the parts are merged.
Rectangles of several A always take the whole range of d; rectangles of one A may take a piece of it.

The cost model only balances the jobs.  It has no effect on what is searched: the cover check at the end is exact.
  rows with (A + d) d <= X0: every live row was run dry (heavy_region.py); time from its own set-up time and
      expected points
  other rows: time per pair (A, d) on a grid of four cells per decade, from the importance sample (dry3.py).
      The grid is an average over all A of a cell.  A row exists only when A is a norm, so for one A up to A1 the grid
      value is divided by the share of norms in the cell when A is a norm, and is zero when it is not.
      (The first pilot showed why: jobs of a single A that is not a norm took no time, the others several times the estimate.)
  time of a row = ALPHA[decade of A] * dry set-up seconds + NS * 1e-9 * expected points,
                  NS = C0 + C1 * min(1, (B / A) / RHO1)        nanoseconds per lattice point, B = A + d
  (third version of the model.  The program tests a point fully only when it passes a quick screen on the three sums, and the
   share of points that pass grows with B / A, close to (B / A) / 1000: pass_frac.py, ns_by_shape.py.  A fully tested point costs
   about 15 ns, a screened one about 1.2 ns.  The second version used one number for all heavy rows, and the last jobs of the
   pilots showed jobs of small A and large d running several times longer than planned.  ALPHA is fitted, decade by decade, to
   10,000 light rows timed for real (time_sample.py).  Rows of more than WH_EXP points and B / A over WH_RHO get a further
   factor WH: run whole, they keep a large table of the solutions already seen.)

plan12.py TARGET HEAVY out.json rects.json : also print the model time of the rectangles [Alo, Ahi, dlo, dhi] in rects.json
"""
import sys, json, math, hashlib, numpy as np

K = 289433581691; DMAX = 1929578421; RAW = 6354356065503
TARGET = float(sys.argv[1]); HEAVY = float(sys.argv[2]); OUT = sys.argv[3]
fit = json.load(open("cost_fit12_v3.json")); ALPHA = np.array(fit["alpha"]); C0 = fit["c0"]; C1 = fit["c1"]; RHO1 = fit["rho1"]
WH = fit["whole_heavy"]; WH_EXP = fit["whole_heavy_exp"]; WH_RHO = fit["whole_heavy_rho"]
RECTS = sys.argv[4] if len(sys.argv) > 4 else None
G = 4                                                           # cells per decade

def row_time(Aarr, darr, dry, exp):
    Aarr = np.asarray(Aarr, dtype=float); darr = np.asarray(darr, dtype=float)
    dec = np.minimum(11, np.floor(np.log10(Aarr)).astype(int))
    rho = (Aarr + darr) / Aarr
    pt = (C0 + C1 * np.minimum(1.0, rho / RHO1)) * 1e-9 * exp
    return ALPHA[dec] * dry + np.where((exp > WH_EXP) & (rho > WH_RHO), WH * pt, pt)

# ---- exact region
hz = np.load("heavy_5e6.npz"); X0 = int(hz["X0"]); HR = hz["rows"]
hA = HR[:, 0].astype(np.int64); hd = HR[:, 1].astype(np.int64); ht = row_time(HR[:, 0], HR[:, 1], HR[:, 6], HR[:, 5])
order = np.lexsort((hd, hA)); hA = hA[order]; hd = hd[order]; ht = ht[order]; hexp = HR[order, 5]
A_EX = int(hA.max())                                            # no row of the exact region has a larger A
start = np.searchsorted(hA, np.arange(0, A_EX + 2))             # rows of A are start[A] .. start[A+1]
def dx(A):                                                      # largest d with (A + d) d <= X0
    v = (-A + math.isqrt(A * A + 4 * X0)) // 2
    while (A + v + 1) * (v + 1) <= X0: v += 1
    while v >= 1 and (A + v) * v > X0: v -= 1
    return max(v, 0)

# ---- grid model outside the exact region
z = np.load("dry3_s11.npz"); sA = z["A"]; sd = z["d"]; sw = z["w"]; slive = z["live"]; sv = z["vals"]
outside = (sA.astype(object) + sd.astype(object)) * sd.astype(object) > X0
outside = np.array(outside, dtype=bool)
ci = np.floor(G * np.log10(sA)).astype(int); cj = np.floor(G * np.log10(sd)).astype(int)
NI = int(G * math.log10(K)) + 1; NJ = int(G * math.log10(DMAX)) + 1
den = np.zeros((NI, NJ)); num = np.zeros((NI, NJ))
np.add.at(den, (ci[outside], cj[outside]), sw[outside])
li = np.flatnonzero(slive); t_s = row_time(sA[li].astype(float), sd[li].astype(float), sv[:, 4] + sv[:, 5], sv[:, 3]); m = outside[li]
np.add.at(num, (ci[li][m], cj[li][m]), sw[li][m] * t_s[m])
DENS = np.where(den > 0, num / np.maximum(den, 1e-300), 0.0)   # seconds per pair (A, d) in the cell
edge = [int(math.ceil(10 ** (j / G) - 1e-9)) for j in range(NJ + 2)]          # cell j of d: edge[j] <= d < edge[j+1]
for j in range(1, len(edge)):                                   # integer edges must increase
    if edge[j] <= edge[j - 1]: edge[j] = edge[j - 1] + 1
def cell_of_d(d):
    j = int(G * math.log10(d))
    while j + 1 < len(edge) and d >= edge[j + 1]: j += 1
    while j > 0 and d < edge[j]: j -= 1
    return j
def model_cost(A, d1, d2, f=1.0):                               # sum of the grid density over d1 .. d2 for one A, times f
    if d2 < d1 or f == 0.0: return 0.0
    i = min(NI - 1, int(G * math.log10(A))); tot = 0.0; d = d1
    while d <= d2:
        j = min(NJ - 1, cell_of_d(d)); top = min(d2, edge[j + 1] - 1) if j + 1 < len(edge) else d2
        tot += (top - d + 1) * DENS[i, j] * f; d = top + 1
    return tot
def model_cut(A, d1, d2, budget, f=1.0):                        # largest e <= d2 with model_cost(A, d1, e, f) <= budget (at least d1)
    if f == 0.0: return d2
    i = min(NI - 1, int(G * math.log10(A))); d = d1; left = budget
    while d <= d2:
        j = min(NJ - 1, cell_of_d(d)); top = min(d2, edge[j + 1] - 1) if j + 1 < len(edge) else d2
        c = (top - d + 1) * DENS[i, j] * f
        if c > left:
            k = int(left / (DENS[i, j] * f)); return max(d1, d + k - 1)
        left -= c; d = top + 1
    return d2

jobs = []                                                       # [Alo, Ahi, dlo, dhi, est, parts]
gs, gc = None, 0.0
def close(upto):
    global gs, gc
    if gs is not None: jobs.append([gs, upto, 1, DMAX, round(gc, 1), 1]); gs, gc = None, 0.0

A1 = A_EX                                                       # one A at a time up to here
# which A up to A1 are norms x^2 - x y + y^2: every prime p = 2 (mod 3) divides A to an even power
bad = np.zeros(A1 + 1, dtype=bool); sieve = np.ones(A1 + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(math.isqrt(A1)) + 1):
    if sieve[p]: sieve[p * p::p] = False
for p in np.flatnonzero(sieve):
    p = int(p)
    if p % 3 != 2: continue
    if p * p > A1: bad[p::p] = True; continue
    idx = np.arange(p, A1 + 1, p); par = np.zeros(len(idx), dtype=bool); q = p
    while q <= A1:
        par[q // p - 1::q // p] ^= True; q *= p
    bad[idx[par]] = True
isnorm = ~bad; isnorm[0] = False
PN = np.ones(NI)                                                # share of norms among the A of each cell (cells up to A1)
for i in range(NI):
    a = int(math.ceil(10 ** (i / G) - 1e-9)); b = min(A1, int(math.ceil(10 ** ((i + 1) / G) - 1e-9)) - 1)
    if a <= b and b <= A1: PN[i] = max(isnorm[a:b + 1].mean(), 1e-9)
for A in range(1, A1 + 1):
    dlim = min(K // A, DMAX); de = min(dx(A), dlim)
    fA = (1.0 / PN[min(NI - 1, int(G * math.log10(A)))]) if isnorm[A] else 0.0
    s0, s1 = int(start[A]), int(start[A + 1])
    rd = hd[s0:s1]; rt = ht[s0:s1]
    if len(rd) and rd.max() > de: raise SystemExit("exact row outside its region")
    if len(rd) and not isnorm[A]: raise SystemExit("a live row with A not a norm")
    tail = model_cost(A, de + 1, dlim, fA)
    cA = float(rt.sum()) + tail
    heavy = len(rt) and float(rt.max()) > HEAVY
    if not heavy and cA <= TARGET:
        if gs is None: gs = A
        gc += cA
        if gc >= TARGET: close(A)
        continue
    close(A - 1)
    d = 1; k = 0; acc = 0.0; lo = 1
    while k < len(rd):                                          # the exact part: d = 1 .. de
        dk, tk = int(rd[k]), float(rt[k])
        if tk > HEAVY:
            if dk > lo: jobs.append([A, A, lo, dk - 1, round(acc, 1), 1])
            jobs.append([A, A, dk, dk, round(tk, 1), int(math.ceil(tk / TARGET))]); lo = dk + 1; acc = 0.0
        elif acc + tk > TARGET and acc > 0:
            jobs.append([A, A, lo, dk - 1, round(acc, 1), 1]); lo = dk; acc = tk
        else: acc += tk
        k += 1
    d = lo                                                      # the rest: from lo (exact rows already counted in acc) to dlim
    pos = de + 1
    while True:
        if pos > dlim:
            if lo <= dlim: jobs.append([A, A, lo, dlim, round(acc, 1), 1])
            break
        e = model_cut(A, pos, dlim, max(TARGET - acc, 0.0), fA)
        if e >= dlim:
            jobs.append([A, A, lo, dlim, round(acc + model_cost(A, pos, dlim, fA), 1), 1]); break
        jobs.append([A, A, lo, e, round(acc + model_cost(A, pos, e, fA), 1), 1]); lo = e + 1; pos = e + 1; acc = 0.0
A = A1 + 1
while A <= K:                                                   # blocks of equal K // A
    q = K // A; A3 = K // q; dlim = min(q, DMAX)
    while A <= A3:
        iA = int(G * math.log10(A)); Acell_end = min(A3, int(math.ceil(10 ** ((iA + 1) / G) - 1e-9)) - 1)
        if Acell_end < A: Acell_end = A
        per = model_cost(A, 1, dlim)
        n = Acell_end - A + 1
        while n > 0:
            if gs is None: gs = A
            take = n if per <= 0 else max(1, min(n, int((TARGET - gc) / per) + 1))
            gc += take * per; A += take; n -= take
            if gc >= TARGET: close(A - 1)
    A = A3 + 1
close(K)

if RECTS:                                                       # model time of given rectangles (single A up to A1, or a range of A above A1 with all d)
    out = []
    for alo, ahi, dlo, dhi in json.load(open(RECTS)):
        if alo == ahi and alo <= A1:
            A = alo; dlim = min(K // A, DMAX); de = min(dx(A), dlim)
            fA = (1.0 / PN[min(NI - 1, int(G * math.log10(A)))]) if isnorm[A] else 0.0
            s0, s1 = int(start[A]), int(start[A + 1]); rd = hd[s0:s1]; rt = ht[s0:s1]
            m = (rd >= dlo) & (rd <= dhi)
            out.append(float(rt[m].sum()) + model_cost(A, max(dlo, de + 1), min(dhi, dlim), fA))
        elif alo > A1:
            tot = 0.0; A = alo
            while A <= ahi:
                q = K // A; A3 = min(ahi, K // q); dlim = min(q, DMAX)
                while A <= A3:
                    iA = int(G * math.log10(A)); ce = min(A3, int(math.ceil(10 ** ((iA + 1) / G) - 1e-9)) - 1)
                    if ce < A: ce = A
                    tot += (ce - A + 1) * model_cost(A, 1, dlim); A = ce + 1
            out.append(tot)
        else: out.append(-1.0)
    json.dump(out, open(RECTS + ".model", "w")); print("wrote", RECTS + ".model")

# ---- exact cover check (no model in it)
groups = {}
for alo, ahi, dlo, dhi, est, parts in jobs: groups.setdefault((alo, ahi), []).append((dlo, dhi))
ok, nextA, raw = True, 1, 0
for (alo, ahi), ds in sorted(groups.items()):
    ok &= alo == nextA and ahi >= alo; nextA = ahi + 1; nd = 1
    for dlo, dhi in sorted(ds): ok &= dlo == nd and dhi >= dlo; nd = dhi + 1
    ok &= (len(ds) == 1 or alo == ahi)
    if alo == ahi: ok &= nd - 1 == min(K // alo, DMAX) or (len(ds) == 1 and nd - 1 == DMAX)
    else: ok &= nd - 1 == DMAX
    a = alo
    while a <= ahi:                                             # pairs of the table in this group
        q = K // a; a3 = min(ahi, K // q); raw += (a3 - a + 1) * min(q, DMAX); a = a3 + 1
ok &= nextA - 1 == K
est = np.array([j[4] * 1.0 for j in jobs]); parts = np.array([j[5] for j in jobs])
print("jobs %d  (split rows %d with %d parts in all)  estimated hours %.0f  largest job %.0f s  cover %s  pairs %d %s" % (
    len(jobs), int((parts > 1).sum()), int(parts[parts > 1].sum()), est.sum() / 3600, (est / parts).max(), "EXACT" if ok else "BROKEN", raw, "= table" if raw == RAW else "DIFFERS"))
print("single jobs over 2 x target: %d   under target/10: %d" % (int(((est / parts) > 2 * TARGET).sum()), int((est < TARGET / 10).sum())))
s = json.dumps({"N": "1796086752557922708257372544", "K": K, "Dmax": DMAX, "target_s": TARGET, "heavy_s": HEAVY, "jobs": [j[:4] + [j[5]] for j in jobs], "est": [j[4] for j in jobs]}, separators=(",", ":"))
open(OUT, "w").write(s); print("wrote", OUT, len(s), "bytes sha256", hashlib.sha256(s.encode()).hexdigest())
