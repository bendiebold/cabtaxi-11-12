#!/usr/bin/env python3
"""compare_cb.py DIR : the rehearsal of count_both.  DIR holds b/ (first count by stage B, run earlier), bc/ (first count inside count_both)
and b2c/ (second count inside count_both, from the first count's local copy)."""
import json, os, sys
D = sys.argv[1]
timing = ("copy_s", "count_s", "user_s", "t_end")
n = same = diff = 0
second_same = second_diff = shared = 0
missing_bc, missing_b2c = [], []
for j in range(256):
    f = "%04d.json" % j
    if not os.path.exists("%s/bc/%s" % (D, f)):
        missing_bc.append(j)
    else:
        b0 = json.load(open("%s/b/%s" % (D, f)))
        bc = json.load(open("%s/bc/%s" % (D, f)))
        n += 1
        if {k: v for k, v in b0.items() if k not in timing} == {k: v for k, v in bc.items() if k not in timing}:
            same += 1
        else:
            diff += 1
            print("FIRST COUNT DIFFERS in range", j, [k for k in b0 if k not in timing and b0.get(k) != bc.get(k)])
    if not os.path.exists("%s/b2c/%s" % (D, f)):
        missing_b2c.append(j)
    else:
        b2 = json.load(open("%s/b2c/%s" % (D, f)))
        if b2["same"]:
            second_same += 1
        else:
            second_diff += 1
            print("SECOND COUNT DIFFERS in range", j, b2["diff"][:3])
        shared += bool(b2.get("shared_local_copy"))
print("first count inside count_both against stage B's earlier result: %d ranges compared, %d equal in every field but the timings, %d different; not there yet: %s" % (n, same, diff, missing_bc))
print("second count inside count_both: %d equal to the first, %d different, %d read the shared local copy; not there yet: %s" % (second_same, second_diff, shared, missing_b2c))
sys.exit(1 if diff or second_diff else 0)
