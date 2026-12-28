#!/usr/bin/env python3
"""Reconstruct the 810 Cabtaxi(12) split-row setups, stopping before point enumeration.
Usage: python3 split_audit.py ../cabtaxi-11-12
Only run with a trusted copy. Requires GCC on x86-64 Linux. See SPLIT.md.
"""
import argparse
import csv
import struct
from math import isqrt
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

SOURCE = 'prep12/scan/rs18.c'
PLAN = 'prep12/scan/plan12_modal_v3.json.gz'
N = 1796086752557922708257372544
K = 289433581691

# Insert a second, exact integer reduction next to the released one. The two
# passes have different tie conventions. Neither may rely on an inexact tie.
CHECKER = r"""
#include <fenv.h>
#include <float.h>
#include <assert.h>
_Static_assert(FLT_RADIX==2 && DBL_MANT_DIG==53 && LDBL_MANT_DIG==64 && FLT_EVAL_METHOD==0, "need IEEE binary64 and extended precision");
typedef struct {i128 a,b,c;} QForm;
typedef struct {i128 val, mag;} Eval;
typedef struct {ull comparisons, separated, divisions, halves, updates, ties;} Stats;
static Stats stats[2];
static ull calls, checked, nsys_exact, max_coord, max_factor, max_coeff, max_quot;
static ll expected[65536], used[65536], nd, nu;
static i128 ab(i128 x){return x<0?-x:x;}
static void bound(i128 x, int bits, ull *hi){
  assert(ab(x)<((i128)1<<bits));
  if((ull)ab(x)>*hi)*hi=(ull)ab(x);
}
static QForm exact_form(const Form *f){
  assert(f->a>0 && f->c>0 && fabsl(f->a)<0x1p34L && fabsl(f->b)<0x1p34L && fabsl(f->c)<0x1p34L);
  QForm z={(i128)f->a,(i128)f->b,(i128)f->c};
  assert(z.a==f->a && z.b==f->b && z.c==f->c);
  bound(z.a,34,&max_coeff);bound(z.b,34,&max_coeff);bound(z.c,34,&max_coeff);
  return z;
}
static Eval quad(QForm f, const i128*v){
  i128 x=v[0],y=v[1];
  bound(x,16,&max_coord);bound(y,16,&max_coord);
  i128 a=f.a*x*x,b=f.b*x*y,c=f.c*y*y;
  Eval e={a+b+c,a+ab(b)+c};
  assert(e.val>0 && e.val>16*e.mag/((i128)1<<53));
  return e;
}
static Eval dot(QForm f, const i128*v,const i128*w){
  i128 x=v[0],y=v[1],z=w[0],t=w[1];
  i128 a=2*f.a*x*z,b=f.b*x*t,c=f.b*y*z,d=2*f.c*y*t;
  return (Eval){a+b+c+d,ab(a)+ab(b)+ab(c)+ab(d)};
}
static int less(Eval a, Eval b,int phase){
  i128 U=(i128)1<<(phase?64:53);
  Stats*s=stats+phase; s->comparisons++;
  if(a.mag>U || b.mag>U){
    assert(ab(a.val-b.val)>16*(a.mag+b.mag)/U);
    s->separated++;
  }
  if(a.val==b.val)s->ties++;
  return a.val<b.val;
}
static i128 nearest(Eval prod, Eval d,int phase){
  i128 U=(i128)1<<(phase?64:53);
  i128 a=ab(prod.val),b=2*d.val,q=a/b,r=a%b;
  Stats*s=stats+phase; s->divisions++;
  if(2*r>b || (2*r==b && (phase || (q&1))))q++;
  bound(q,20,&max_factor);
  i128 gap=d.val-ab(a-b*q);
  if(!gap){
    assert(prod.mag<=U && d.mag<=U);
    s->halves++;
  }else{
    assert(gap>16*(prod.mag+(2*q+1)*d.mag)/U);
  }
  return prod.val<0?-q:q;
}
static void swap2(i128 *a,i128 *b){
  for(int k=0;k<2;k++){i128 v=a[k];a[k]=b[k];b[k]=v;}
}
static void mirror(LB *b,QForm f,int phase){
  for(int it=0;it<(phase?200000:300);it++){
    Eval d=quad(f,b->g1),g=quad(f,b->g2);
    if(less(g,d,phase)){
      swap2(b->g1,b->g2); swap2(b->q1,b->q2);
      Eval h=d;d=g;g=h;
    }
    i128 q=nearest(dot(f,b->g1,b->g2),d,phase);
    if(!q)return;
    i128 h[2]={b->g2[0]-q*b->g1[0],b->g2[1]-q*b->g1[1]};
    if(!less(quad(f,h),g,phase))return;
    stats[phase].updates++;
    for(int k=0;k<2;k++){
      b->g2[k]=h[k];b->q2[k]-=q*b->q1[k];
      bound(b->q2[k],48,&max_quot);
    }
  }
  assert(0);
}
static void released_reduction(LB*,const Form*);
static void red_pair(LB*b, const Form*f){
  QForm F=exact_form(f); LB exact=*b; calls++;
  assert(fegetround()==FE_TONEAREST);
  for(int k=0;k<2;k++){
    bound(b->q1[k],48,&max_quot); bound(b->q2[k],48,&max_quot);
  }
  mirror(&exact,F,0);mirror(&exact,F,1);
  released_reduction(b,f);
  for(int k=0;k<2;k++){
    assert(b->g1[k]==exact.g1[k] && b->g2[k]==exact.g2[k]);
    assert(b->q1[k]==exact.q1[k] && b->q2[k]==exact.q2[k]);
  }
}
static int llcmp(const void*x,const void*y){
  ll a=*(const ll*)x,b=*(const ll*)y;return (a>b)-(a<b);
}
static void begin_system(Ctx*c, Form*fe,Form*fc){
  assert(c->D>0 && c->D<=7697179224ULL && c->A<=679 && c->B<=1369);
  assert(CMAX==24468256664218LL && DMAXL==1929578421LL);
  assert(c->D==3*((i128)c->B*c->B*c->B-(i128)c->A*c->A*c->A));
  printf("system %lld %lld %lld %lld %lld %lld %d\n",c->A,c->B,c->ax,c->ay,c->bx,c->by,(int)c->eps);
  QForm E=exact_form(fe), C=exact_form(fc);
  assert(E.a==c->qa && E.b==c->qb && E.c==c->qc);
  i128 u=c->L22,v=-c->L12,w=-c->L21,z=c->L11,D=c->D;
  assert(ab(u)<1<<20 && ab(v)<1<<20 && ab(w)<1<<20 && ab(z)<1<<20);
  assert(C.a==u*u-u*w+w*w+D && C.b==2*u*v-u*z-v*w+2*w*z-D && C.c==v*v-v*z+z*z+D);
  nsys_exact++;nu=nd=0;
  for(ll m=1;m*m<=D;m++)if(D%m==0){
    assert(nd+2<65536);expected[nd++]=m;if(m*m!=D)expected[nd++]=(ll)(D/m);
  }
}
static void end_system(void){
  assert(nu==nd);qsort(used,nu,sizeof(ll),llcmp);qsort(expected,nd,sizeof(ll),llcmp);
  for(int k=0;k<nu;k++)assert(expected[k]==used[k]);
}
static void visit_exact(Ctx*c,int kind,const Form*f,LB*b,u128 m){
  assert(m>=1 && m*m<=c->D && (!kind || m*m<c->D) && c->D%m==0);
  assert(nu<65536);used[nu++]=(ll)(kind?c->D/m:m);
  i128 T=(kind?6*c->B:2)*(i128)CMAX*(i128)m;
  Eval d=quad(exact_form(f),b->g1);
  assert(2*d.val<T && d.mag<((i128)1<<30)*d.val);
  checked++;
}
static void report(void){
  assert(calls==checked && checked==639632 && c_idx==checked && nsys_exact==7240);
  assert(!c_empty && !c_pruned && c_live==810 && !c_pts);
  printf("Split rows %llu, systems %llu, exact bases %llu, pruned %llu, empty %llu\n",c_live,nsys_exact,checked,c_pruned,c_empty);
  printf("Max absolute coordinate %llu, quotient coordinate %llu, form coefficient %llu, reduction multiplier %llu\n",max_coord,max_quot,max_coeff,max_factor);
  for(int t=0;t<2;t++){
    Stats s=stats[t];
    printf("p=%d   comparisons %llu   requiring error bound %llu   exact equalities %llu   divisions %llu   exact half ties %llu   accepted steps %llu\n",
      t?64:53,s.comparisons,s.separated,s.ties,s.divisions,s.halves,s.updates);
  }
}
"""

def replace(src, target, new):
    if src.count(target) != 1:
        raise RuntimeError("Unexpected scanner source")
    return src.replace(target, new)

def instrument(s):
    s = replace(s, 'static void red_pair(LB*b, const Form*f){',
                CHECKER + '\nstatic void released_reduction(LB*b, const Form*f){')
    s = replace(s, '  ld T;\n  if(kind==0)', '  visit_exact(c,kind,f,b,m);\n  ld T;\n  if(kind==0)')
    s = replace(s, '      LB rt;', '      begin_system(&c,&fE,&fC);\n      LB rt;')
    s = replace(s, '      continue; }\n    for(int k=0;k<ndiv;', '      end_system();continue; }\n    for(int k=0;k<ndiv;')
    start = s.index('  ld G11=fval(f,g1[0],g1[1])')
    end = s.index('\n#define MAXEL ',start)
    s = s[:start] + '  return; /* Setup only. */\n}\n' + s[end:]
    return replace(s, '  if(fclose(fout))', '  report();\n  if(fclose(fout))')

def inventory(root, jobs):
    # Independent sector enumeration and divisor counts for every split system.
    def sector(n):
        return [(x,y) for x in range(1,isqrt(4*n//3)+1) for y in range(x)
                if x*x-x*y+y*y==n]
    expected=[]
    ledger={}
    for part in [1,2]:
        with gzip.open(root/f'cabtaxi12/results/ledger_{part}.csv.gz','rt') as f:
            for row in csv.DictReader(f):
                idx=int(row['idx'])
                if int(row['parts'])>1:
                    if idx in ledger: raise ValueError("Repeated split row")
                    ledger[idx]=row
    if set(jobs)!=set(ledger): raise ValueError("Different split jobs")
    for idx,(a,ahi,d,dhi,k) in jobs.items():
        b=a+d
        systems=[(a,b,x,y,z,w,eps) for x,y in sector(a) for z,w in sector(b) for eps in (1,-1)]
        expected.extend(systems)
        D=3*(b**3-a**3)
        E=sum(1 for m in range(1,isqrt(D)+1) if D%m==0)
        C=E-int(isqrt(D)**2==D)
        counts=[a,ahi,d,dhi,k,1,1,1,len(systems),E*len(systems),C*len(systems),0,0]
        names='Alo Ahi Dlo Dhi parts raw_pairs rows live_rows systems lattices_E lattices_C empty pruned'
        if counts!=[int(ledger[idx][key]) for key in names.split()]:
            raise ValueError(f"Ledger disagreement at job {idx}")
    print('PASS  Split jobs match ledger geometry and exact system, E, C, empty and pruned counts')
    return sorted(expected)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('release',type=Path)
    root = parser.parse_args().release
    src = (root / SOURCE).read_bytes()
    if hashlib.sha256(src).hexdigest() != '1f45590859209611ff8d5c7ffdebaa362639040a2a1e58698fdd2637e1d4ff99':
        raise RuntimeError('Unrecognized rs18.c')
    plan = gzip.decompress((root / PLAN).read_bytes())
    if hashlib.sha256(plan).hexdigest() != '81afdbd4ee5c8c18dc94b9f5a0fca223ff6895214ef6dbeaffd8996107a59c4c':
        raise RuntimeError('Unrecognized plan')
    jobs = {i: j for i,j in enumerate(json.loads(plan)['jobs']) if j[-1]>1}
    if len(jobs)!=810 or sum(j[-1] for j in jobs.values())!=5598 or any(a!=b or d!=e for a,b,d,e,_ in jobs.values()):
        raise RuntimeError('Unexpected split geometry')
    binary=b''.join(struct.pack('<5q',*j) for j in json.loads(plan)['jobs'])
    if hashlib.sha256(binary).hexdigest()!='6bbfac2b4755fd5543c864f29e025ae4811ab076dfc41b12b4da41bef843857e':
        raise ValueError("Packed plan hash differs from driver")
    systems=inventory(root,jobs)
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp)
        (wd/'rows').write_text(''.join(f'{a} {d}\n' for a,b,d,e,p in jobs.values()))
        (wd/'audit.c').write_text(instrument(src.decode()))
        env={k:v for k,v in os.environ.items() if not k.startswith('RS_')}
        for flags in [['-march=native'],['-march=native','-ffp-contract=off'],['-march=x86-64']]:
            print('GCC -O3', *flags,flush=True)
            subprocess.run(['gcc','-O3','-DCHECKID','-ftrapv',*flags,'audit.c','-o','audit','-lm'],cwd=wd,check=True)
            result=subprocess.run([str(wd/'audit'),'rows',str(N),'/dev/null',str(K),'rows','8'],
                cwd=wd,env=env,check=True,text=True,stdout=subprocess.PIPE)
            actual=sorted(tuple(map(int,s.split()[1:])) for s in result.stdout.splitlines() if s.startswith('system '))
            if actual!=systems: raise ValueError("Different systems")
            print('\n'.join(s for s in result.stdout.splitlines() if not s.startswith(('row ','rows ','system '))))
    print('All split setups agree. No point scan or production part merge was performed.')

if __name__=='__main__':
    main()
