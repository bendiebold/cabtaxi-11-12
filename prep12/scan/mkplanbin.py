#!/usr/bin/env python3
# mkplanbin.py plan.json plan.bin est.bin : pack a job list for the Modal driver.  One job = five little-endian
# 64-bit integers Alo, Ahi, dlo, dhi, parts.  est.bin holds the model time of each job as a 32-bit float.
import sys, json, struct, hashlib, numpy as np
P = json.load(open(sys.argv[1]))
b = b"".join(struct.pack("<5q", *j) for j in P["jobs"])
open(sys.argv[2], "wb").write(b); np.array(P["est"], dtype="<f4").tofile(sys.argv[3])
print(sys.argv[2], len(P["jobs"]), "jobs", len(b), "bytes sha256", hashlib.sha256(b).hexdigest())
