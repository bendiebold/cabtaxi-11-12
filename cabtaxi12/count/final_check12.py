#!/usr/bin/env python3
"""final_check12.py TOTAL.json TOTAL2.json TOP.json [M N] : reads the totals of the count and says, check by check, whether the
count is complete and what it found.  M = the number of ways asked about (default 12), N = the expected smallest number
(default the candidate for Cabtaxi(12)).  It decides nothing by itself that the files do not say; third_count.py checks the
listed ways again in plain Python."""
import sys, json, re, ast
T = json.load(open(sys.argv[1]))
T2 = json.load(open(sys.argv[2]))
TOP = json.load(open(sys.argv[3]))
M = int(sys.argv[4]) if len(sys.argv) > 4 else 12
N = int(sys.argv[5]) if len(sys.argv) > 5 else 1796086752557922708257372544
KNOWN = {9: 424910390480793000, 10: 933528127886302221000, 11: 261858398098545372249216}
ok = []
def check(name, cond, extra=""):
    ok.append(bool(cond))
    print("%-96s %s %s" % (name, "ok" if cond else "NOT OK", extra))
A, B = T["stage_a"], T["stage_b"]
H = B["hist"]
print("tag %s, totals of %s; second count of %s" % (T["tag"], T["time"], T2["time"]))
check("first count complete: %d of %d units, %d of %d ranges" % (T["units_done"], T["units"], T["ranges_done"], T["ranges"]),
      T["complete"] and T["units_done"] == T["units"] and T["ranges_done"] == T["ranges"] and not T["jobs_missing_in_plan"] and not T["ranges_partial"])
check("stage A read every file of the plan (%d) with the fingerprint of its job" % A["files_in_plan"],
      A["files_read"] == A["files_in_plan"] and A["jobs_with_another_fingerprint"] == 0 and A["in_equals_plan"] and A["fp_in"] == A["plan_fp"])
if T.get("scan_total_present"):
    check("records into the count = the scan's total (%d records, same fingerprint)" % A["records_in"], T.get("a_in_equals_scan") is True)
else:
    print("%-96s %s" % ("the scan's own total file was not there to compare (rehearsal)", "--"))
check("stage A out = stage B in (records and fingerprint); repeats A %d, B %d" % (A["repeats"], B["repeats"]),
      T["a_out_equals_b_in"] and B["fp_in"] == A["fp_out"] and B["unique_records"] == B["records_in"] - B["repeats"])
check("no unresolved number, no bad record, no group too big", B["unresolved"] == 0 and B["bad_records"] == 0 and B["big_groups"] == 0 and not T["unresolved"],
      "(unresolved %d, bad %d, big groups %d)" % (B["unresolved"], B["bad_records"], B["big_groups"]))
# kcount.c (the first count) files every number with 64 or more pair records under "64" in its table of pair records per
# number (line "hp[g<64?g:64]++"); the second count's table has no such top.  A number with 12 ways has 66 pair records, so on
# its range the two tables differ in that one label.  Such a difference is accepted here ONLY if it is the single difference
# of the range and the two tables are equal once the second count's entries of 64 or more are put under 64 as well.
CAP = 64
def fold(d):
    out = {}
    for k, v in d.items():
        kk = str(min(int(k), CAP))
        out[kk] = out.get(kk, 0) + v
    return out
explained, unexplained = [], []
for j, lst in T2["differences"]:
    okj = bool(lst)
    for st_ in lst:
        m = re.match(r"^pairs per number: second count (\{.*?\}), first count (\{.*\})$", st_)
        if not m:
            okj = False
            break
        a, b = ast.literal_eval(m.group(1)), ast.literal_eval(m.group(2))
        if a == b or fold(a) != fold(b) or not any(int(k) > CAP for k in a):
            okj = False
            break
    (explained if okj else unexplained).append(j)
check("second count complete; equal to the first in every compared item on %d of %d ranges" % (T2["ranges_same"], T2["ranges"]),
      T2["complete"] and T2["ranges_done"] == T2["ranges"] == T["ranges"] and T2["ranges_same"] + len(T2["differences"]) == T2["ranges"])
check("ranges with a difference: %d, each one only the first count's table top at 64 pair records (ranges %s)" % (len(T2["differences"]), explained),
      not unexplained, "" if not unexplained else "UNEXPLAINED: %s" % unexplained)
check("totals: pair records per number equal once 64 and more are filed alike; seen ways per number equal",
      fold(T2["hist"]["pairs_per_number"]) == fold(H["pairs_per_number"]) and T2["hist"]["seen_ways_per_number"] == H["seen_ways_per_number"])
check("second count: records, numbers, candidates, fingerprint, digests = first count",
      T2["records_in"] == B["records_in"] and T2["numbers"] == B["numbers"] and T2["candidates"] == B["candidates"] and T2["fp"] == B["fp"]
      and T2["digest_all"] == B["digest_all"] and T2["digest_tau3"] == B["digest_tau3"] and T2["bad_records"] == 0)
w = dict(H["ways_tau3"])
for k, v in H["ways_tau2"].items():
    w[k] = w.get(k, 0) + v
check("second count: the table of exact ways = first count's", T2["hist"]["ways_all"] == w and T2["hist"]["ways_tau3"] == H["ways_tau3"])
top = TOP["top"]
rows = [ln.split() for ln in top]
ways = {}
for r in rows:
    ways.setdefault(int(r[1]), []).append(int(r[0]))
by = {str(k): len(v) for k, v in ways.items()}
check("list of numbers with 9 or more ways: %d lines = both counts" % len(top),
      len(top) == TOP["count"] == T["with_9_or_more_ways"] == T2["with_9_or_more_ways"] and by == T["top_by_ways"]
      and all(by.get(k, 0) == H["ways_tau3"].get(k, 0) + H["ways_tau2"].get(k, 0) for k in set(by) | {k for k in w if int(k) >= 9}))
check("most ways of any number: counted %d, seen %d, second count seen %d" % (B["max_ways"], B["max_seen_ways"], T2["max_seen_ways"]),
      B["max_ways"] == max(ways) and T2["max_seen_ways"] == B["max_seen_ways"])
print()
print("records %d, numbers %d, candidates %d" % (B["records_in"], B["numbers"], B["candidates"]))
print("numbers by exact ways (all candidates):", {int(k): w[k] for k in sorted(w, key=int)})
for k in sorted(ways):
    v = sorted(ways[k])
    print("  %2d ways: %d numbers; smallest %d%s" % (k, len(v), v[0], ("; largest %d" % v[-1]) if len(v) > 1 else ""))
print()
for k in sorted(KNOWN):
    have = sorted(n for kk, v in ways.items() if kk >= k for n in v)
    if have and k <= M:
        check("smallest listed number with %d or more ways is the known Cabtaxi(%d) = %d" % (k, k, KNOWN[k]), have[0] == KNOWN[k])
atleast = sorted(n for k, v in ways.items() if k >= M for n in v)
print()
print("NUMBERS WITH %d OR MORE WAYS: %d" % (M, len(atleast)))
for n in atleast[:20]:
    r = [x for x in rows if int(x[0]) == n][0]
    print("   %d  ways %s  cover number %s  seen %s  pair records %s" % (n, r[1], r[2], r[3], r[4]))
check("exactly one number with %d or more ways, it is N = %d and it has exactly %d" % (M, N, M), atleast == [N] and ways.get(M) == [N])
print()
print("RESULT:", "ALL %d CHECKS OK" % len(ok) if all(ok) else "%d of %d NOT OK" % (len(ok) - sum(ok), len(ok)))
sys.exit(0 if all(ok) else 1)
