#!/usr/bin/env python3
# check_split_rows.py : the 810 rows of the search for 12 that ran in parts.
#
# A heavy row was run in k parts.  Part p visits the lattice rows j = p (mod k), counted in the reduced basis of each
# lattice, so the parts cover the row only if every part reduces every lattice to the same basis.  The parts ran on
# machines with different processors, each with its own build of rs18.c, and the reduction decides its steps in
# floating point.  This script checks two things for all 810 rows.
#
#  1. Bases.  It builds a copy of prep12/scan/rs18.c that writes down every reduction (what went in, what came out)
#     and visits no point, runs it on the 810 rows, and does every reduction again in whole numbers.  The program's
#     basis must be the same every time.  Every comparison of two lengths and every rounded quotient on the way must
#     be exact, or further from its boundary than rounding can move it.  Then every build that rounds to nearest,
#     with 53-bit doubles and 64-bit long doubles, with or without fused multiply-add, takes the same steps and
#     reaches the same basis.  The copy is also built with several compiler settings, and each must write the same
#     file (a setting this machine cannot compile or run is skipped and named).  The lattices visited are checked
#     against the divisors of D, and the two forms against their definitions.
#  2. Points.  It builds a second copy that sets the rows and ranges of every lattice exactly as released and counts
#     the points instead of visiting them, runs each of the 810 rows whole, with one basis, and compares the count
#     with the total over the parts in the ledger of the run (cabtaxi12/results/ledger_1.csv.gz, ledger_2.csv.gz).
#
# Usage:  python3 checks/check_split_rows.py [--quick] [--jobs N] [--write]
#   --quick   step 1, and step 2 for the 12 lightest rows only: about half a minute
#   default   step 1, and step 2 for all 810 rows: a minute or two on two cores (--jobs N runs N rows at a time)
#   --write   after a full run, write cabtaxi12/results/split_rows_check.json
# Needs gcc on x86-64 Linux.  rs18.c is read, never changed; its checksum is checked first, and both copies are
# built in a temporary folder that is removed at the end.  Python standard library only.
import collections, csv, gzip, hashlib, json, os, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
N12 = 1796086752557922708257372544
K12 = 289433581691
CMAX = 24468256664218
RS18 = "1f45590859209611ff8d5c7ffdebaa362639040a2a1e58698fdd2637e1d4ff99"
BAR = 16                                   # a decision must clear this many units of (rounding unit x sum of absolute terms)
QUICK = "--quick" in sys.argv
WRITE = "--write" in sys.argv
JOBS = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else min(8, os.cpu_count() or 1)
bad = []


def rep1(s, target, new):
    assert s.count(target) == 1, "rs18.c is not the released file: " + target[:50]
    return s.replace(target, new)


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


# ---------------------------------------------------------------- the rows, from the plan and the ledger
src = open(os.path.join(ROOT, "prep12", "scan", "rs18.c"), "rb").read()
assert hashlib.sha256(src).hexdigest() == RS18, "prep12/scan/rs18.c has another checksum"
src = src.decode()
plan = json.loads(gzip.decompress(open(os.path.join(ROOT, "prep12", "scan", "plan12_modal_v3.json.gz"), "rb").read()))
assert int(plan["N"]) == N12 and int(plan["K"]) == K12
split = {i: j for i, j in enumerate(plan["jobs"]) if j[-1] > 1}          # job: Alo, Ahi, dlo, dhi, parts
assert all(j[0] == j[1] and j[2] == j[3] for j in split.values()), "a split job is more than one row"
led = {}
for part in (1, 2):
    with gzip.open(os.path.join(ROOT, "cabtaxi12", "results", "ledger_%d.csv.gz" % part), "rt") as f:
        for row in csv.DictReader(f):
            if int(row["parts"]) > 1:
                assert int(row["idx"]) not in led
                led[int(row["idx"])] = row
assert set(led) == set(split), "plan and ledger name different split rows"
NPARTS = sum(j[-1] for j in split.values())
print("rows run in parts: %d ; parts: %d ; points in the ledger: %d" % (len(split), NPARTS, sum(int(r["points"]) for r in led.values())))

# ---------------------------------------------------------------- the two copies of rs18.c
dump = rep1(src, "static void red_pair(LB*b, const Form*f){\n", r'''static FILE*DUMPF;
static void p128(FILE*o,i128 v){ if(v<0){ fputc('-',o); v=-v; } char s[48]; int n=0; do{ s[n++]=(char)('0'+(int)(v%10)); v/=10; }while(v); while(n) fputc(s[--n],o); }
static void red_pair_rel(LB*b, const Form*f);
static void red_pair(LB*b, const Form*f){ LB in=*b; red_pair_rel(b,f);          /* check: the released routine, then one line with what went in and what came out */
  fprintf(DUMPF,"R %.0Lf %.0Lf %.0Lf",f->a,f->b,f->c);
  { const i128 v[16]={in.g1[0],in.g1[1],in.g2[0],in.g2[1],in.q1[0],in.q1[1],in.q2[0],in.q2[1],b->g1[0],b->g1[1],b->g2[0],b->g2[1],b->q1[0],b->q1[1],b->q2[0],b->q2[1]};
    for(int k=0;k<16;k++){ fputc(' ',DUMPF); p128(DUMPF,v[k]); } }
  fputc('\n',DUMPF); }
static void red_pair_rel(LB*b, const Form*f){
''')
dump = rep1(dump, "  if(b->n1*(1-SLK)>T*(1+SLK)){ c_empty++; return; }\n",
            '  fprintf(DUMPF,"V %d ",kind); p128(DUMPF,(i128)m); fprintf(DUMPF," %d\\n",(int)(b->n1*(1-SLK)>T*(1+SLK)));\n  if(b->n1*(1-SLK)>T*(1+SLK)){ c_empty++; return; }\n')
dump = rep1(dump, "      LB rt; int ex[64]; for(int q=0;q<NPR;q++) ex[q]=0;\n",
            '      fprintf(DUMPF,"S %lld %lld %lld %lld %lld %lld %d\\n",A,B,c.ax,c.ay,c.bx,c.by,eps);\n      LB rt; int ex[64]; for(int q=0;q<NPR;q++) ex[q]=0;\n')
dump = rep1(dump, "static void process_row(ll A, ll B){\n  pq_reset();\n",
            'static void process_row(ll A, ll B){\n  pq_reset();\n  if(!DUMPF){ DUMPF=fopen(getenv("CHECK_DUMP"),"w"); if(!DUMPF){ perror("dump"); exit(2); } }\n')
dump = rep1(dump, "static void lat_enum(i128 *g1, i128 *g2, const Form*f, ld T, Ctx *ctx){\n  ld G11=",
            "static void lat_enum(i128 *g1, i128 *g2, const Form*f, ld T, Ctx *ctx){\n  return;   /* check: setup only, no point is visited */\n  ld G11=")
dump = rep1(dump, '  if(fclose(fout)){ perror("close out"); return 21; }\n', '  if(DUMPF) fclose(DUMPF);\n  if(fclose(fout)){ perror("close out"); return 21; }\n')
count = rep1(src, "    if(ihi<ilo) continue;\n", "    if(ihi<ilo) continue;\n    c_pts+=(ull)(ihi-ilo+1); continue;   /* check: count only */\n")

# ---------------------------------------------------------------- whole-number arithmetic for step 1
U = {0: 1 << 53, 1: 1 << 64}               # pass 0 decides in double, pass 1 in long double
st = collections.Counter(); minrat = {}; mx = collections.Counter()


def note_min(key, num, den):
    r = num / den
    if key not in minrat or r < minrat[key]: minrat[key] = r


def quad(a, b, c, v):                      # the form at a vector: its value, and the sum of the absolute values of its terms
    x, y = v; t1 = a * x * x; t2 = b * x * y; t3 = c * y * y
    return t1 + t2 + t3, abs(t1) + abs(t2) + abs(t3)


def dot(a, b, c, v, w):                    # twice the inner product of two vectors, and the same sum for it
    x1, y1 = v; x2, y2 = w
    t1 = 2 * a * x1 * x2; t2 = b * x1 * y2; t3 = b * x2 * y1; t4 = 2 * c * y1 * y2
    return t1 + t2 + t3 + t4, abs(t1) + abs(t2) + abs(t3) + abs(t4)


def less(e1, e2, ph):
    # Is the first length smaller?  Decided in whole numbers.  The program decides the same if both values are exact
    # in its precision (every term and partial sum is a whole number below 2^53 or 2^64), or if they differ by more
    # than the rounding of both: a length is at most four rounded operations, so its error is below 5 units of
    # (rounding unit x sum of absolute terms); the bar asks for 16 units of both sums together.
    (F1, A1), (F2, A2) = e1, e2
    st["comparisons", ph] += 1
    if A1 <= U[ph] and A2 <= U[ph]:
        st["exact comparisons", ph] += 1
        if F1 == F2: st["equal lengths, exact", ph] += 1
    else:
        st["comparisons needing the bound", ph] += 1
        num = abs(F1 - F2) * U[ph]; den = A1 + A2
        note_min(("comparison", ph), num, den)
        if not num > BAR * den: bad.append(("comparison too close to call", ph, F1, F2))
    return F1 < F2


def nearest(Pe, Fe, ph):
    # The whole number nearest to P / (2 F): ties to even in pass 0 (nearbyint), away from zero in pass 1 (roundl).
    # At an exact tie both operands must be exact in the program's precision.  Otherwise the distance to the nearer
    # half-way point, F - |P - 2 q F| in units of the division, must exceed the rounding of P, of F and of the division.
    (P, AP), (F, AF) = Pe, Fe
    st["quotients", ph] += 1
    a = abs(P); b2 = 2 * F
    q, r = divmod(a, b2)
    if 2 * r > b2 or (2 * r == b2 and (ph == 1 or (q & 1))): q += 1
    gap = F - abs(a - b2 * q)
    if gap == 0:
        st["exact half-way quotients", ph] += 1
        if not (AP <= U[ph] and AF <= U[ph]): bad.append(("half-way quotient with rounded operands", ph, P, F))
    else:
        num = gap * U[ph]; den = AP + (2 * q + 1) * AF
        note_min(("quotient", ph), num, den)
        if not num > BAR * den: bad.append(("quotient too close to call", ph, P, F, q))
    if q > mx["multiplier"]: mx["multiplier"] = q
    return -q if P < 0 else q


def reduce_exact(a, b, c, g1, g2, q1, q2, ph):
    # One pass of red_pair() in whole numbers: order the pair, subtract the nearest multiple, stop when that is zero
    # or does not shorten the second vector.  The quotients q = M g / m follow every step.
    e1 = quad(a, b, c, g1); e2 = quad(a, b, c, g2)
    for it in range(300 if ph == 0 else 200000):
        if less(e2, e1, ph):
            g1, g2 = g2, g1; q1, q2 = q2, q1; e1, e2 = e2, e1
        q = nearest(dot(a, b, c, g1, g2), e1, ph)
        if q == 0: return g1, g2, q1, q2
        h = (g2[0] - q * g1[0], g2[1] - q * g1[1])
        for t in h:
            if abs(t) > mx["coordinate"]: mx["coordinate"] = abs(t)
        eh = quad(a, b, c, h)
        if not less(eh, e2, ph): return g1, g2, q1, q2
        g2 = h; e2 = eh; q2 = (q2[0] - q * q1[0], q2[1] - q * q1[1]); st["accepted steps", ph] += 1
    bad.append(("no end of the reduction", ph)); return g1, g2, q1, q2


def emul(p, q): return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0] - p[1] * q[1])       # Eisenstein integers u + v w
def econj(p): return (p[0] - p[1], -p[1])
def enorm(p): return p[0] * p[0] - p[0] * p[1] + p[1] * p[1]
def etrace(p): return 2 * p[0] - p[1]


def form_from(fn):                         # the three coefficients of a quadratic form from three of its values
    a = fn((1, 0)); c = fn((0, 1)); return a, fn((1, 1)) - a - c, c


def divisors(D):
    ds = [1]; n = D; p = 2
    while p * p <= n:
        if n % p == 0:
            k = 0
            while n % p == 0: n //= p; k += 1
            ds = [d * p ** j for d in ds for j in range(k + 1)]
        p += 1 if p == 2 else 2
    if n > 1: ds = [d * j for d in ds for j in (1, n)]
    return ds


def check_dump(path):
    cur = None; vis = None; last = None
    tot = collections.Counter(); rows = set(); maxFT = 0.0

    def close_system():
        if cur is None: return
        D = cur["D"]; ds = divisors(D)
        if sorted(vis[0]) == sorted(m for m in ds if m * m <= D) and sorted(vis[1]) == sorted(m for m in ds if m * m < D): tot["systems with exactly the divisors of D"] += 1
        else: bad.append(("lattices are not the divisors of D", cur["A"], cur["B"]))

    with open(path) as f:
        for line in f:
            w = line.split()
            if w[0] == "S":                                               # a system: A, B, a, b, sign
                close_system()
                A, B, ax, ay, bx, by, eps = map(int, w[1:]); tot["systems"] += 1; rows.add((A, B))
                ww = emul(econj((ax, ay)), (bx, by)); ww = (eps * ww[0], eps * ww[1])
                fE = form_from(lambda e: 2 * B * B * enorm(e) + A * etrace(emul(ww, emul(e, e))))      # 2 B^2 n(e) + A Tr(eps conj(a) b e^2)
                cur = dict(A=A, B=B, D=3 * (B ** 3 - A ** 3), fE=fE, fC=None, adj=None, nC=0, stage=None); vis = {0: [], 1: []}
                if enorm((ax, ay)) != A or enorm((bx, by)) != B or not (0 <= ay < ax and 0 <= by < bx): bad.append(("system", A, B))
            elif w[0] == "R":                                             # a reduction: the form, then what went in and what came out
                tot["reductions"] += 1
                a, b, c = int(w[1]), int(w[2]), int(w[3]); v = list(map(int, w[4:]))
                ig1, ig2, iq1, iq2 = (v[0], v[1]), (v[2], v[3]), (v[4], v[5]), (v[6], v[7])
                og1, og2, oq1, oq2 = (v[8], v[9]), (v[10], v[11]), (v[12], v[13]), (v[14], v[15])
                mx["form coefficient"] = max(mx["form coefficient"], abs(a), abs(b), abs(c))
                mx["coordinate"] = max([mx["coordinate"]] + [abs(t) for t in v[0:4] + v[8:12]])
                mx["quotient coordinate"] = max([mx["quotient coordinate"]] + [abs(t) for t in v[4:8] + v[12:16]])
                if cur["fC"] is None:                                     # the first reduction of a system: the whole plane, for the E form
                    if not (ig1 == (1, 0) and ig2 == (0, 1) and (a, b, c) == cur["fE"]): bad.append(("E root", cur["A"], cur["B"]))
                    L11, L21 = iq1; L12, L22 = iq2; D = cur["D"]
                    if abs(L11 * L22 - L12 * L21) != D: bad.append(("determinant", cur["A"], cur["B"]))
                    cur["fC"] = form_from(lambda z: enorm((L22 * z[0] - L12 * z[1], -L21 * z[0] + L11 * z[1])) + D * enorm(z))   # n(adj(L) z) + D n(z)
                    cur["adj"] = ((L22, -L21), (-L12, L11))
                    if cur["fC"] == cur["fE"]: bad.append(("the two forms coincide", cur["A"], cur["B"]))
                if (a, b, c) == cur["fE"] and cur["nC"] == 0: cur["stage"] = "E"
                elif (a, b, c) == cur["fC"]:
                    if cur["nC"] == 0 and not (ig1 == (1, 0) and ig2 == (0, 1) and (iq1, iq2) == cur["adj"]): bad.append(("C root", cur["A"], cur["B"]))
                    cur["stage"] = "C"; cur["nC"] += 1
                else: bad.append(("form", cur["A"], cur["B"]))
                g1, g2, q1, q2 = reduce_exact(a, b, c, ig1, ig2, iq1, iq2, 0)
                g1, g2, q1, q2 = reduce_exact(a, b, c, g1, g2, q1, q2, 1)
                if (g1, g2, q1, q2) == (og1, og2, oq1, oq2): tot["bases equal to the whole-number reduction"] += 1
                else: bad.append(("basis differs", cur["A"], cur["B"], (g1, g2), (og1, og2)))
                last = (a, b, c, og1)
            elif w[0] == "V":                                             # a lattice visited: kind, modulus, the program's own empty test
                tot["lattices"] += 1; kind, m, flag = int(w[1]), int(w[2]), int(w[3]); vis[kind].append(m)
                if (kind == 0) != (cur["stage"] == "E"): bad.append(("kind", cur["A"], cur["B"]))
                tot["lattices the program called empty"] += flag
                a, b, c, og1 = last
                F, AF = quad(a, b, c, og1); T = (6 * cur["B"] if kind else 2) * CMAX * m
                if not 2 * F < T: bad.append(("first vector not far inside the bound", cur["A"], cur["B"], kind, m))
                maxFT = max(maxFT, F / T)
    close_system()
    return tot, len(rows), maxFT


t0 = time.time()
with tempfile.TemporaryDirectory() as td:
    open(os.path.join(td, "dump.c"), "w").write(dump); open(os.path.join(td, "count.c"), "w").write(count)
    order = sorted(split)
    open(os.path.join(td, "rows.txt"), "w").write("".join("%d %d\n" % (split[i][0], split[i][2]) for i in order))
    env = {k: v for k, v in os.environ.items() if not k.startswith("RS_")}
    gcc = run(["gcc", "--version"]).stdout.splitlines()[0]
    assert run(["gcc", "-dumpmachine"]).stdout.strip().startswith("x86_64"), "this check is for x86-64"

    # ---- step 1
    builds = [("-O3 -march=native", True), ("-O3 -march=native -ffp-contract=off", True), ("-O3 -march=x86-64", True), ("-O0", True)]
    builds += [("-O3 -march=" + t, False) for t in ("znver2", "znver4", "graniterapids", "skylake-avx512", "icelake-server", "sapphirerapids")]   # six processor types, as in review/roundoff/rebuild_ids.py
    digests = {}; skipped = []; kept = None
    for flags, must in builds:
        exe = os.path.join(td, "dump_exe"); out = os.path.join(td, "dump_%d.txt" % len(digests))
        r = run(["gcc", "-DCHECKID"] + flags.split() + ["-o", exe, os.path.join(td, "dump.c"), "-lm"])
        p = run([exe, "rows", str(N12), "/dev/null", str(K12), os.path.join(td, "rows.txt"), "8"], env=dict(env, CHECK_DUMP=out)) if r.returncode == 0 else r
        if r.returncode or p.returncode:
            assert not must, "build %s failed: %s" % (flags, (r.stderr or p.stderr)[-300:])
            skipped.append(flags)                                        # this compiler or this processor does not know the target
            if os.path.exists(out): os.remove(out)
            continue
        h = hashlib.sha256()
        with open(out, "rb") as f:
            for blk in iter(lambda: f.read(1 << 22), b""): h.update(blk)
        digests[flags] = h.hexdigest()
        if kept is None: kept = out
        else: os.remove(out)
    same = len(set(digests.values())) == 1
    if not same: bad.append(("builds wrote different bases", digests))
    print("step 1: %d builds wrote the same bases: %s%s" % (len(digests), same, (" ; not run here: " + ", ".join(s.split("=")[-1] for s in skipped)) if skipped else ""))
    tot, nrows, maxFT = check_dump(kept)
    print("  rows %d, systems %d, lattices %d, reductions %d" % (nrows, tot["systems"], tot["lattices"], tot["reductions"]))
    print("  bases equal to the whole-number reduction: %d of %d" % (tot["bases equal to the whole-number reduction"], tot["reductions"]))
    print("  systems whose lattices are exactly the divisors of D: %d of %d" % (tot["systems with exactly the divisors of D"], tot["systems"]))
    for ph, name in ((0, "double"), (1, "long double")):
        print("  %-11s: %d comparisons (%d exact, %d needing the bound), %d quotients (%d exactly half-way), %d accepted steps" % (
            name, st["comparisons", ph], st["exact comparisons", ph], st["comparisons needing the bound", ph], st["quotients", ph], st["exact half-way quotients", ph], st["accepted steps", ph]))
    print("  smallest margin, in units of rounding (the bar is %d): %s" % (BAR, ", ".join("%s %s %.3g" % (k[0], "double" if k[1] == 0 else "long double", v) for k, v in sorted(minrat.items()))))
    print("  largest coordinate %d, form coefficient %d, multiplier %d" % (mx["coordinate"], mx["form coefficient"], mx["multiplier"]))
    print("  largest first length over the bound of its lattice: %.3g ; lattices the program called empty: %d" % (maxFT, tot["lattices the program called empty"]))
    if not (nrows == len(split) and tot["lattices"] == tot["reductions"] == sum(int(r["lattices_E"]) + int(r["lattices_C"]) for r in led.values())
            and tot["systems"] == sum(int(r["systems"]) for r in led.values()) and tot["lattices the program called empty"] == 0
            and mx["coordinate"] < 1 << 16 and mx["form coefficient"] < 1 << 34):
        bad.append(("totals of step 1 differ from the ledger, or a number is larger than the check allows",))

    # ---- step 2
    r = run(["gcc", "-O3", "-march=native", "-o", os.path.join(td, "count_exe"), os.path.join(td, "count.c"), "-lm"])
    assert r.returncode == 0, r.stderr[-300:]
    todo = sorted(order, key=lambda i: int(led[i]["points"]))
    if QUICK: todo = todo[:12]
    procs = []
    for k in range(JOBS):
        rf = os.path.join(td, "rows_%d.txt" % k)
        open(rf, "w").write("".join("%d %d\n" % (split[i][0], split[i][2]) for i in todo[k::JOBS]))
        fo = open(os.path.join(td, "count_%d.out" % k), "w")
        procs.append((subprocess.Popen([os.path.join(td, "count_exe"), "rows", str(N12), "/dev/null", str(K12), rf, "8"], stdout=fo, stderr=subprocess.DEVNULL, env=env), fo))
    got = {}
    for p, fo in procs:
        p.wait(); fo.close()
        assert p.returncode == 0, "the count stopped with code %d" % p.returncode
        for line in open(fo.name):
            w = line.split()
            if w and w[0] == "row": got[(int(w[1]), int(w[2]))] = dict(zip(w[3::2], w[4::2]))
    equal = 0; here = ledger = 0
    for i in todo:
        o = got[(split[i][0], split[i][2])]; L = led[i]
        here += int(o["pts"]); ledger += int(L["points"])
        if int(o["pts"]) == int(L["points"]) and int(o["lat"]) == int(L["lattices_E"]) + int(L["lattices_C"]) and int(o["sys"]) == int(L["systems"]): equal += 1
        else: bad.append(("points differ", i, split[i][0], split[i][2], int(o["pts"]), int(L["points"])))
    print("step 2: rows counted whole %d ; equal to the ledger's total over the parts: %d ; points here %d, in the ledger %d" % (len(todo), equal, here, ledger))

print("seconds: %.0f" % (time.time() - t0))
if WRITE and not QUICK and not bad:
    res = {"rows": len(split), "parts": NPARTS, "systems": tot["systems"], "lattices": tot["lattices"],
           "bases_equal_to_the_whole_number_reduction": tot["bases equal to the whole-number reduction"],
           "systems_with_exactly_the_divisors_of_D": tot["systems with exactly the divisors of D"],
           "double": {k[0]: v for k, v in sorted(st.items()) if k[1] == 0}, "long_double": {k[0]: v for k, v in sorted(st.items()) if k[1] == 1},
           "smallest_margin_in_rounding_units": {"%s, %s" % (k[0], "double" if k[1] == 0 else "long double"): float("%.4g" % v) for k, v in sorted(minrat.items())}, "bar": BAR,
           "largest": {"coordinate": mx["coordinate"], "form_coefficient": mx["form coefficient"], "multiplier": mx["multiplier"], "first_length_over_bound": float("%.4g" % maxFT)},
           "builds_with_the_same_bases": sorted(digests), "builds_not_run_here": skipped, "sha256_of_the_reductions_file": sorted(set(digests.values()))[0],
           "rows_counted_whole": len(todo), "rows_equal_to_the_ledger": equal, "points_here": here, "points_in_the_ledger": ledger, "compiler": gcc}
    with open(os.path.join(ROOT, "cabtaxi12", "results", "split_rows_check.json"), "w") as f:
        json.dump(res, f, indent=1); f.write("\n")
    print("wrote cabtaxi12/results/split_rows_check.json")
if bad:
    print("PROBLEMS: %d" % len(bad))
    for b in bad[:10]: print("  ", b)
    sys.exit(1)
print("ALL CHECKS PASS" + (" (quick: 12 rows counted)" if QUICK else ""))
