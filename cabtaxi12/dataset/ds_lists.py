#!/usr/bin/env python3
"""ds_lists.py DIR OUT_PREFIX : from the range files of the dataset pass (DIR/JJJJ.txt.gz with DIR/index.json) make
  OUT_PREFIX_ways4plus.txt.gz            every line (the range files joined in order, no repacking)
  OUT_PREFIX_ways5plus.txt.gz            the lines with five or more ways
  OUT_PREFIX_ways5plus_primitive.txt.gz  of these, the lines with g = 1 (not a smaller number scaled by a cube)
and check on the way: the checksum of every range file against the index, the numbers strictly increasing through all files,
the lines by number of ways and the lines with g = 1 against the index."""
import sys, os, json, gzip, hashlib


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 22)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def main():
    d, pre = sys.argv[1], sys.argv[2]
    idx = json.load(open(os.path.join(d, "index.json")))
    files = idx["files"]                        # [j, lines, gz_bytes, gz_sha256, text_sha256, lo]
    by, prim = {}, {}
    last = -1
    lines = 0
    with open(pre + "_ways4plus.txt.gz", "wb") as fall, gzip.open(pre + "_ways5plus.txt.gz", "wb", compresslevel=6) as f5, \
            gzip.open(pre + "_ways5plus_primitive.txt.gz", "wb", compresslevel=9) as fp:
        for j, nl, gzb, gsha, tsha, lo in files:
            p = os.path.join(d, "%04d.txt.gz" % j)
            if os.path.getsize(p) != gzb or sha(p) != gsha:
                raise SystemExit("range %d: the file does not match the index" % j)
            with open(p, "rb") as f:
                while True:
                    b = f.read(1 << 22)
                    if not b:
                        break
                    fall.write(b)
            n_here = 0
            with gzip.open(p, "rb") as f:
                for ln in f:
                    w = ln.split(None, 3)
                    n, k, g = int(w[0]), int(w[1]), int(w[2])
                    if n <= last:
                        raise SystemExit("not increasing at %d" % n)
                    last = n
                    n_here += 1
                    by[k] = by.get(k, 0) + 1
                    if g == 1:
                        prim[k] = prim.get(k, 0) + 1
                    if k >= 5:
                        f5.write(ln)
                        if g == 1:
                            fp.write(ln)
            if n_here != nl:
                raise SystemExit("range %d: %d lines, the index says %d" % (j, n_here, nl))
            lines += n_here
    okb = {str(k): v for k, v in by.items()} == idx["by_ways"]
    okp = {str(k): v for k, v in prim.items()} == idx["primitive_by_ways"]
    print("lines", lines, "(index %d)" % idx["lines"], "largest number", last)
    print("by ways", dict(sorted(by.items())), "equals the index:", okb)
    print("with g = 1", dict(sorted(prim.items())), "equals the index:", okp)
    n5 = sum(v for k, v in by.items() if k >= 5)
    p5 = sum(v for k, v in prim.items() if k >= 5)
    print("five or more ways:", n5, "; of these with g = 1:", p5)
    for name in ("_ways4plus.txt.gz", "_ways5plus.txt.gz", "_ways5plus_primitive.txt.gz"):
        print("%s  %d bytes  sha256 %s" % (os.path.basename(pre + name), os.path.getsize(pre + name), sha(pre + name)))
    if not (okb and okp and lines == idx["lines"]):
        raise SystemExit("DIFFERENCES")
    print("RESULT: the lists agree with the index")


if __name__ == "__main__":
    main()
