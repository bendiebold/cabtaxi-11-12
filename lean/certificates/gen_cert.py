#!/usr/bin/env python3
"""gen_cert.py : box certificate for the cap theorem with given class edges, at a given budget F.

Usage: gen_cert.py N K edges_json_or_r out.json [Dr_digits]
       gen_cert.py C=<fraction> - edges_json_or_r out.json [Dr_digits]
  N, K   : search limit and row cap.  The budget is the largest F = q / 10^14 with 4 F^3 N^4 <= K^9.
  C=...  : scale-free form, for every n: the budget is the largest F = q / 10^14 with 4 F^3 <= C^9.
  edges  : "r=9" takes the edges of that r from Cr_certificates.json; otherwise a JSON list of fractions.
Every test is exact rational arithmetic (Python fractions).  The output is checked again by verify_cert.py.
"""
import json, sys, math, os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))

def icbrt(x):          # floor cube root of a non-negative integer
    if x < 8: return 0 if x < 1 else 1
    r = int(round(x ** (1.0/3))) if x < 1 << 900 else 1 << ((x.bit_length() + 2)//3)
    while r*r*r > x: r = (2*r + x//(r*r))//3
    while (r+1)**3 <= x: r += 1
    while r*r*r > x: r -= 1
    return r

def floor_frac(x, D):  # largest p/D <= x, x a Fraction
    return Fr((x.numerator * D) // x.denominator, D)

def cbrt_floor(x, D):  # largest p/D with (p/D)^3 <= x, x a Fraction >= 0
    p = icbrt((x.numerator * D**3) // x.denominator)
    while Fr(p+1, D)**3 <= x: p += 1
    while Fr(p, D)**3 > x: p -= 1
    return Fr(p, D)

def sqrt_floor(x, D):  # largest p/D with (p/D)^2 <= x
    p = math.isqrt((x.numerator * D*D) // x.denominator)
    while Fr(p+1, D)**2 <= x: p += 1
    while Fr(p, D)**2 > x: p -= 1
    return Fr(p, D)

def main():
    Cmode = sys.argv[1].startswith("C=")
    if Cmode:
        Cc = Fr(sys.argv[1][2:]); N = None; K = None
    else:
        N = int(sys.argv[1]); K = int(sys.argv[2])
    espec = sys.argv[3]; out = sys.argv[4]
    DR = 10 ** (int(sys.argv[5]) if len(sys.argv) > 5 else 12)
    DB = 10 ** 15
    if espec.startswith("r="):
        c = json.load(open(os.path.join(HERE, 'Cr_certificates.json')))[espec[2:]]
        E = [Fr(e) for e in c['edges']]
    else:
        E = [Fr(e) for e in json.loads(espec)]
    DF = 10 ** 14
    if Cmode:        # scale-free statement: (A d)^9 <= C^9 n^4 for every n, so the budget is 4 F^3 <= C^9
        tgt = Cc**9 / 4
        q = icbrt((tgt.numerator * DF**3) // tgt.denominator)
        while Fr(q+1, DF)**3 <= tgt: q += 1
        while Fr(q, DF)**3 > tgt: q -= 1
        Fb = Fr(q, DF)
        assert 4 * Fb**3 <= Cc**9
    else:
        q = icbrt((K**9 * DF**3) // (4 * N**4))
        while 4 * Fr(q+1, DF)**3 * N**4 <= K**9: q += 1
        while 4 * Fr(q, DF)**3 * N**4 > K**9: q -= 1
        Fb = Fr(q, DF)
        assert 4 * Fb**3 * N**4 <= K**9
    assert E[0] == 0 and E[-1] == 1 and all(E[i] < E[i+1] for i in range(len(E)-1))
    assert E[1] <= 3 * Fb, "first class edge above 3 F"
    RHS = 27 * Fb**3
    def test(l, r0, r1, b0):
        u0 = 1 + 3*r0*r0
        if not (0 <= b0 < 1 and b0**3 <= l**3 * u0): return False
        W = max((b0 - r0)**2, (b0 - r1)**2)
        return ((3*W + (1 - b0)**2) * (1 - b0)**2)**3 <= RHS * u0**4
    classes = []; total = 0
    for k in range(2, len(E)):
        l = E[k-1]; h = E[k]
        umin = 1 / h**3; umax = 1 / l**3
        r = sqrt_floor((umin - 1) / 3, DR)
        assert r >= 0 and (1 + 3*r*r) * h**3 <= 1
        rend = sqrt_floor((umax - 1) / 3, 1000) + Fr(1, 1000)      # a short number just above the largest rho
        assert (1 + 3*rend*rend) * l**3 >= 1
        boxes = []
        while (1 + 3*r*r) * l**3 < 1:
            u0 = 1 + 3*r*r
            bbest = cbrt_floor(l**3 * u0, DB)
            if bbest >= 1: bbest = Fr(DB - 1, DB)
            # largest step on the DR grid, by doubling then bisection
            lo = Fr(1, DR)
            if not test(l, r, r + lo, bbest):
                print("FAIL: class", k, "no box at rho =", float(r)); sys.exit(1)
            if test(l, r, rend, bbest):
                r1max = rend
            else:
                hi = lo * 2
                while r + hi < rend and test(l, r, r + hi, bbest):
                    lo = hi; hi = hi * 2
                if r + hi > rend: hi = rend - r
                # invariant: lo passes, hi fails (or is the end, which failed)
                for _ in range(200):
                    mid = floor_frac((lo + hi) / 2, DR)
                    if mid <= lo or mid >= hi: break
                    if test(l, r, r + mid, bbest): lo = mid
                    else: hi = mid
                r1max = r + lo
            # shorten the right end: fewest decimals that keep at least 80% of the step
            r1 = r1max
            for d in range(0, 13):
                cand = floor_frac(r1max, 10**d)
                if cand > r and (cand - r) * 5 >= (r1max - r) * 4:
                    r1 = cand; break
            assert test(l, r, r1, bbest)
            # shorten b0: fewest decimals that still pass
            b0 = bbest
            for d in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14):
                cand = floor_frac(bbest, 10**d)
                if test(l, r, r1, cand):
                    b0 = cand; break
            assert test(l, r, r1, b0)
            boxes.append((str(r), str(r1), str(b0)))
            r = r1
        total += len(boxes)
        classes.append({"class": k, "l": str(l), "h": str(h), "boxes": boxes})
        print("class", k, "(%.9f, %.9f]" % (l, h), "boxes", len(boxes), flush=True)
    print("F =", Fb, "=", float(Fb), "| classes", len(E) - 1, "| total boxes", total)
    hdr = {"C": str(Cc)} if Cmode else {"N": str(N), "K": K}
    hdr.update({"Fb": str(Fb), "edges": [str(e) for e in E], "classes": classes})
    json.dump(hdr, open(out, "w"))

main()
