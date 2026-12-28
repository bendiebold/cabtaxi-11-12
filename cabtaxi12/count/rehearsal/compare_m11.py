#!/usr/bin/env python3
"""compare_m11.py TOTAL.json [TOTAL2.json] : the rehearsal's count of the Cabtaxi(11) records against the published count
(release results/m11/count_result.json)."""
import sys, json
PUB = json.load(open("/home/claude/release/cabtaxi11/results/m11/count_result.json"))
T = json.load(open(sys.argv[1]))
B = T["stage_b"]
H = B["hist"]
ok = []
def check(name, cond):
    ok.append(bool(cond))
    print("%-88s %s" % (name, "ok" if cond else "DIFFERENT"))
fp = [PUB["fp"][k] for k in ("n", "s1", "s2", "x")]
check("complete (every unit, every range, every job's fingerprint)", T["complete"])
check("records and fingerprint through stage A = published %d" % PUB["records"], T["stage_a"]["fp_in"] == fp and T["stage_a"]["fp_out"] == fp)
check("records and fingerprint through stage B", B["fp"] == fp and B["repeats"] == 0 and T["a_out_equals_b_in"])
check("numbers = %d" % PUB["numbers_seen"], B["numbers"] == PUB["numbers_seen"])
check("candidates = %d" % PUB["candidates"], B["candidates"] == PUB["candidates"])
check("no unresolved number, no bad record, no big group", B["unresolved"] == 0 and B["bad_records"] == 0 and B["big_groups"] == 0)
check("pairs per number", H["pairs_per_number"] == PUB["pairs_per_number"])
check("seen ways per number", H["seen_ways_per_number"] == PUB["seen_ways_per_number"])
cv = dict(H["cover_number"])
cv["1"] -= PUB["pairs_per_number"]["1"]
check("cover numbers", cv == PUB["cover_number_histogram"])
w = dict(H["ways_tau3"])
for k, v in H["ways_tau2"].items():
    w[k] = w.get(k, 0) + v
check("exact ways of all candidates", w == PUB["exact_way_histogram"])
check("exact ways of the candidates with cover number >= 3 (%d of them)" % PUB["candidates_tau3"], H["ways_tau3"] == PUB["exact_way_histogram_tau3"] and sum(H["ways_tau3"].values()) == PUB["candidates_tau3"])
check("numbers with 9 or more ways = %d" % PUB["nine_plus"], T["with_9_or_more_ways"] == PUB["nine_plus"])
check("most ways = 11, seen and counted", B["max_seen_ways"] == 11 and B["max_ways"] == 11)
top = T.get("top") or T.get("top_first") or []
first = top[0].split() if top else []
check("the one number with 11 ways is %s" % PUB["N"], bool(first) and first[0] == PUB["N"] and first[1] == "11" and T.get("top_by_ways", {}).get("11") == 1)
if len(sys.argv) > 2:
    T2 = json.load(open(sys.argv[2]))
    check("second count: complete and every range equal to the first", T2["complete"] and T2["all_same"] and T2["ranges_same"] == T2["ranges"])
    check("second count: numbers, candidates, cover >= 3, fingerprint", T2["numbers"] == PUB["numbers_seen"] and T2["candidates"] == PUB["candidates"] and T2["candidates_tau3"] == PUB["candidates_tau3"] and T2["fp"] == fp)
    check("second count: ways histograms", T2["hist"]["ways_all"] == PUB["exact_way_histogram"] and T2["hist"]["ways_tau3"] == PUB["exact_way_histogram_tau3"])
    check("second count: digests equal to the first count's", T2["digest_all"] == B["digest_all"] and T2["digest_tau3"] == B["digest_tau3"])
    check("second count: 9 or more ways = %d, most seen 11" % PUB["nine_plus"], T2["with_9_or_more_ways"] == PUB["nine_plus"] and T2["max_seen_ways"] == 11)
print("RESULT:", "ALL %d EQUAL" % len(ok) if all(ok) else "%d of %d DIFFERENT" % (len(ok) - sum(ok), len(ok)))
sys.exit(0 if all(ok) else 1)
