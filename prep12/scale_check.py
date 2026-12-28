#!/usr/bin/env python3
# scale_check.py Alo Ahi Dlo Dhi : run rs14 with N11, K11 and rs15 with N12, K12 on the same rectangle of the 11 table.
# Every row of the rectangle must have A*d <= K11. In job mode a pair is written by its own row only, so the
# records of the N12 run with n <= N11 must be exactly the records of the N11 run.
import subprocess, sys, os, time
N11 = 261858398098545372249216; K11 = 6162136409
N12 = 1796086752557922708257372544; K12 = 289433581691
BM = os.environ.get("BM", "norms.bin")   # the table of norms of the Cabtaxi(11) run (search/mkbitmap.c)
Alo, Ahi, Dlo, Dhi = map(int, sys.argv[1:5])
assert Ahi * Dhi <= K11, "rectangle leaves the 11 table"
tag = "%d_%d_%d_%d" % (Alo, Ahi, Dlo, Dhi)
def run(binname, N, K):
    out = "/tmp/sc_%s_%s.bin" % (binname, tag)
    t0 = time.time()
    p = subprocess.run(["./" + binname, "job", str(N), out, str(K), BM, str(Alo), str(Ahi), str(Dlo), str(Dhi), "22"], capture_output=True, text=True)
    if p.returncode != 0:
        print("FAILED", binname, p.returncode, p.stderr[-300:]); sys.exit(1)
    recs = set()
    with open(out, "rb") as f:
        data = f.read()
    for i in range(0, len(data), 24):
        lo = int.from_bytes(data[i:i + 8], "little"); hi = int.from_bytes(data[i + 8:i + 16], "little")
        s1 = int.from_bytes(data[i + 16:i + 20], "little"); s2 = int.from_bytes(data[i + 20:i + 24], "little")
        recs.add(((hi << 64) | lo, s1, s2))
    assert len(recs) == len(data) // 24, "duplicate records"
    os.remove(out)
    return recs, time.time() - t0
r11, t11 = run("rs14", N11, K11)
r12, t12 = run("rs15", N12, K12)
low = {r for r in r12 if r[0] <= N11}
bad = [r for r in r12 if r[0] > N12 or r[0] < 1]
print("A %d..%d d %d..%d | N11 run %d records (%.1fs) | N12 run %d records (%.1fs), of them with n <= N11: %d | %s%s" % (
    Alo, Ahi, Dlo, Dhi, len(r11), t11, len(r12), t12, len(low),
    "SAME SET" if low == r11 else "DIFFERENT (only 11: %d, only 12: %d)" % (len(r11 - low), len(low - r11)),
    "" if not bad else " | %d records out of range" % len(bad)))
