#!/usr/bin/env python3
# winrow_check.py key_file... : every pair of ways that the plain window search (win.c) found near N12 must come out of
# rs15 when rs15 is given the pair's own row.  win.c uses no rows and no lattices, so this is an independent test of
# rs15 at the Cabtaxi(12) size.  Rows whose expected number of lattice points is above LIMIT are not run here.
import sys, math, subprocess, os, json
N = 1796086752557922708257372544; K = 289433581691
LIMIT = float(os.environ.get("LIMIT", "3e9"))
RS = os.environ.get("RS", "./rs15")

def own_row(n, s1, s2):
    def t_of(sv):
        w = 4 * n // sv - sv * sv
        t = math.isqrt(w // 3)
        if 4 * n % sv or w % 3 or 3 * t * t != w: raise ValueError("not a way")
        return t
    t1, t2 = t_of(s1), t_of(s2)
    x1, y1, x2, y2 = (s1 + t1) // 2, (s1 - t1) // 2, (s2 + t2) // 2, (s2 - t2) // 2
    assert x1 ** 3 + y1 ** 3 == n and x2 ** 3 + y2 ** 3 == n
    best = None
    for p, q in ((s1, -s2), (x1 - x2, y1 - y2), (x1 - y2, y1 - x2)):
        p, q = abs(p), abs(q)
        if p == 0 or q == 0 or p == q: continue
        g = math.gcd(p, q)
        a, b = min(p, q) // g, max(p, q) // g
        key = (a * (b - a), a, b - a)
        if best is None or key < best: best = key
    return best

pairs = []
for kf in sys.argv[1:]:
    for ln in open(kf):
        v = ln.split()
        if len(v) >= 5: pairs.append((int(v[0]), int(v[1]), int(v[3])))
assert all(1 <= n <= N for n, _, _ in pairs)
under, over = {}, 0
for n, sb, sa in pairs:
    prod, A, d = own_row(n, sb, sa)
    if prod <= K: under[(n, sb, sa)] = (A, d)
    else: over += 1
rows = sorted(set(under.values()))
open("/tmp/wr_rows.txt", "w").write("".join("%d %d\n" % r for r in rows))
p = subprocess.run([RS, "dry", str(N), "/tmp/wr_dry.txt", str(K), "/tmp/wr_rows.txt", "22"], capture_output=True, text=True, check=True)
exp = {}
for ln in p.stdout.splitlines():
    if ln.startswith("row "):
        v = ln.split(); exp[(int(v[1]), int(v[2]))] = float(v[12])
notlive = [r for r in rows if r not in exp]
run_rows = [r for r in rows if r in exp and exp[r] <= LIMIT]
heavy = [r for r in rows if r in exp and exp[r] > LIMIT]
open("/tmp/wr_run.txt", "w").write("".join("%d %d\n" % r for r in run_rows))
env = dict(os.environ, RS_CANON="1")
p = subprocess.run([RS, "rows", str(N), "/tmp/wr_out.txt", str(K), "/tmp/wr_run.txt", "22"], capture_output=True, text=True, env=env)
assert p.returncode == 0, p.stderr[-300:]
got = set()
for ln in open("/tmp/wr_out.txt"):
    v = ln.split()
    if len(v) == 5: got.add((int(v[0]), int(v[1]), int(v[3])))
runset = set(run_rows)
tested = {k: r for k, r in under.items() if r in runset}
missing = [k for k in tested if k not in got]
prods = sorted(r[0] * r[1] for r in under.values())
conds = sorted((r[0] + r[1]) / r[1] for r in tested.values())
rep = dict(pairs=len(pairs), under_cap=len(under), over_cap=over, own_rows=len(rows), rows_not_live=len(notlive),
           rows_run=len(run_rows), rows_too_heavy=len(heavy), pairs_tested=len(tested), pairs_found=len(tested) - len(missing),
           missing=[list(map(str, k)) for k in missing[:5]], records_from_those_rows=len(got),
           largest_own_row_product=prods[-1] if prods else 0, median_own_row_product=prods[len(prods) // 2] if prods else 0,
           largest_B_over_d_tested=conds[-1] if conds else 0)
print(json.dumps(rep, indent=1))
print("RESULT", "PASSED" if not missing and not notlive else "FAILED")
