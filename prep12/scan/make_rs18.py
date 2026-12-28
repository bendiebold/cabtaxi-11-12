#!/usr/bin/env python3
"""make_rs18.py rs17.c rs18.c : write rs18.c from rs17.c.

rs18 can do one part of a job.  With RS_PART=p/k in the environment it walks, in every lattice, only the lattice rows
j with j = p (mod k).  (lat_enum walks the points i*g1 + j*g2 of a lattice row by row, j = 0 .. jmax.)
Everything else is as in rs17: the same rows of the table, the same systems, the same lattices, the same test of every point.

So the k parts of a job, p = 0 .. k-1, together visit exactly the lattice points the whole job visits, each point once.
A solution is written by the part that meets it.  The same solution is met at several points of a row (the same four
numbers in another order or sign, from another system or lattice), so different parts can write the same record.
The union of the k record sets is the record set of the whole job; the parts have to be merged and repeats removed.
Without RS_PART the program is rs17.
Every replacement below must match exactly once.
"""
import sys

src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()


def rep(old, new, count=1):
    global s
    assert s.count(old) == count, (s.count(old), old[:90])
    s = s.replace(old, new)


rep("// rs17.c = rs15.c + the lattices of a system are built divisor by divisor",
    "// rs18.c = rs17.c + RS_PART=p/k: one part of a job, the lattice rows j = p (mod k) of every lattice (see make_rs18.py).\n"
    "//        The k parts together visit every lattice point once; their record sets have to be merged, repeats removed.\n"
    "// rs17.c = rs15.c + the lattices of a system are built divisor by divisor")
rep("static int NOSUM;\n", "static int NOSUM;\nstatic ull PARTK=0, PARTP=0;      /* rs18: only lattice rows j = PARTP (mod PARTK), when PARTK > 0 */\n")
rep("  for(ll j=0;j<=jmax;j++){\n    ll ilo, ihi;\n",
    "  for(ll j=0;j<=jmax;j++){\n    if(PARTK && (ull)j%PARTK!=PARTP) continue;\n    ll ilo, ihi;\n")
rep("  if(getenv(\"RS_OLDLAT\")) OLDLAT=1;\n",
    "  if(getenv(\"RS_OLDLAT\")) OLDLAT=1;\n"
    "  { const char*e=getenv(\"RS_PART\"); if(e){ unsigned long long p_=0,k_=0; if(sscanf(e,\"%llu/%llu\",&p_,&k_)!=2||k_<1||p_>=k_){ fprintf(stderr,\"RS_PART must be p/k with 0 <= p < k\\n\"); return 2; } PARTK=k_; PARTP=p_; } }\n")
open(dst, "w").write(s)
print("wrote", dst, len(s.splitlines()), "lines")
