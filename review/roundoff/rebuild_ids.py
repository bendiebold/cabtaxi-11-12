#!/usr/bin/env python3
"""Rebuild rs14 for six example CPU targets. The binaries are never executed."""
from pathlib import Path
from collections import Counter
from tempfile import TemporaryDirectory
import csv,sys,subprocess,hashlib,re
root=Path(sys.argv[1]).resolve()
src=root/'search/rs14.c'
if hashlib.sha256(src.read_bytes()).hexdigest()!='b0866a4b8b05f573b5370a57747f42a67e2f59196e36d187c90fda359c95fc0a':
    raise ValueError('Unexpected source')
with (root/'results/m11/chunks_m11.csv').open() as stream:
    jobs=Counter(r['rs14_bin'] for r in csv.DictReader(stream))
if len(jobs)!=6 or sum(jobs.values())!=16279: raise ValueError('Unexpected ledger')
def run(*a):
    return subprocess.check_output(a,text=True)
print(run('gcc','--version').splitlines()[0],run('gcc','-dumpmachine').strip())
print('target,chunk_count,fldt,fmul_or_fmulp,fsqrt,sha256')
seen=set()
with TemporaryDirectory() as d:
    out=Path(d)/'rs14'
    for cpu in 'znver2 znver4 graniterapids skylake-avx512 icelake-server sapphirerapids'.split():
        subprocess.run(['gcc','-O3','-march='+cpu,'-o',out,src,'-lm'],check=True)
        full=hashlib.sha256(out.read_bytes()).hexdigest()
        prefix=full[:16]
        disasm=run('objdump','-d','--no-show-raw-insn',out)
        c=Counter(re.findall(r'^\s*[0-9a-f]+:\s+(\w+)',disasm,flags=re.M))
        print(cpu,jobs[prefix],c['fldt'],c['fmul']+c['fmulp'],c['fsqrt'],full,sep=',')
        if jobs[prefix]>0: seen.add(prefix)
print('Coverage',sum(jobs[p] for p in seen),'of',sum(jobs.values()),'chunks by 16-hex-digit prefix.')
if set(jobs)!=seen:
    print('Unmatched prefixes',sorted(set(jobs)-seen))
    print('Exact reproduction depends on GCC, linker, system libraries and local defaults.')
