#!/usr/bin/env python3
# verify_plan.py plan.json : check, A by A, that the jobs of a plan tile the table of rows exactly.
# For a given A the scanner covers d from dlo to min(dhi, K // A, Dmax) in every job whose A range holds A.
# Every A at the edge of a job is tested, every A up to 50,000, and 300,000 random A.  Independent of plan12.py.
import sys, json, random, bisect
P = json.load(open(sys.argv[1])); K = P["K"]; DMAX = P["Dmax"]; jobs = P["jobs"]
byA = {}
for j in jobs: byA.setdefault((j[0], j[1]), []).append((j[2], j[3]))
groups = sorted(byA)
los = [g[0] for g in groups]
bad = 0
# groups must tile 1..K in A
nxt = 1
for a, b in groups:
    if a != nxt or b < a: bad += 1
    nxt = b + 1
if nxt - 1 != K: bad += 1
def check(A):
    global bad
    g = groups[bisect.bisect_right(los, A) - 1]
    if not (g[0] <= A <= g[1]): bad += 1; return
    dlim = min(K // A, DMAX); pos = 1
    for dlo, dhi in sorted(byA[g]):
        if dlo > dlim: continue                      # nothing of this piece exists for this A
        if dlo != pos: bad += 1
        pos = min(dhi, dlim) + 1
    if pos != dlim + 1: bad += 1
tested = set(range(1, 50001))
for a, b in groups: tested.update((a, b, (a + b) // 2))
random.seed(12)
tested.update(random.randint(1, K) for _ in range(300000))
tested.update(int(10 ** random.uniform(0, 11.46)) for _ in range(200000))
tested = [A for A in tested if 1 <= A <= K]
for A in tested: check(A)
multi = sum(1 for g in groups if g[0] != g[1] and len(byA[g]) != 1)
parts = [j[4] for j in jobs]
badsplit = sum(1 for j in jobs if j[4] > 1 and not (j[0] == j[1] and j[2] == j[3]))
print("jobs %d, A groups %d, A values tested %d, faults %d, groups of several A with more than one piece %d, split jobs that are not single rows %d" % (len(jobs), len(groups), len(tested), bad, multi, badsplit))
print("RESULT", "PASSED" if bad == 0 and multi == 0 and badsplit == 0 else "FAILED")
