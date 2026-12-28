#!/usr/bin/env python3
"""make_rs17.py rs15.c rs17.c : write rs17.c from rs15.c.

rs17 finds the same set of records as rs15.  Their order inside a job can differ.  What changes is how the lattices
of one system (one choice of a, b and the sign) are built.

rs15, for every divisor H of D: builds a basis of { z : M z = 0 (mod m) } from scratch (two extended gcds on 128-bit
numbers), reduces it, and tests whether the shortest vector is inside the ellipse.  M is L with m = H when H <= D/H,
and the adjugate of L with m = D/H otherwise.

rs17 walks the divisors m <= sqrt(D) as a tree, one prime at a time, and carries with each lattice
    a reduced basis g1, g2   and   the exact quotients q1 = M g1 / m, q2 = M g2 / m      (integer vectors).
Going from m to m p:  z = x g1 + y g2 lies in the new lattice exactly when  x q1 + y q2 = 0 (mod p),
because M z = m (x q1 + y q2).  That is a 2 by 2 system modulo the prime p:
    rank 0: the same lattice, and both quotients are divided by p;
    rank 2: p times the lattice, quotients unchanged;
    rank 1: x t1 + y t2 = 0 (mod p) for one row (t1, t2) of (q1 q2):
            t1 = 0:  basis (g1, p g2), quotients (q1 / p, q2);
            else:    basis (p g1, g2 + s g1) with s = -t2 / t1 (mod p), quotients (q1, (q2 + s q1) / p).
Every division by p is checked to be exact, so M g = m q holds at every node by induction: each basis vector is in
its lattice, with its quotient, without any further test.  The basis generates the whole lattice because the index
grows by exactly the size of the image of z -> x q1 + y q2 (mod p), which is p^rank.
The new basis is then reduced with the same Lagrange-Gauss steps as before (decisions in long double, exact integer
updates), applied to the quotients as well.  Only a few steps are needed, since the parent was reduced.
The quotients are what emit() needs anyway: for M = L they are c0 = L e / H, for the adjugate they are +-e.

Pruning.  Every lattice below a node is contained in the node's lattice, so its shortest vector is at least as long.
Its ellipse bound is at most TMAX = (bound per unit of m) * (largest m allowed).  If the node's shortest vector is
already outside TMAX, no lattice below it has a point, and the whole branch is counted as empty without being built.

RS_OLDLAT=1 runs the loop of rs15 instead (for comparison).  RS_STAT=1 prints the number of pruned lattices.
-DCHECKID adds, at every lattice, the exact index test of rs6 and the test M g = m q.
Every replacement below must match exactly once.
"""
import sys

src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()


def rep(old, new, count=1):
    global s
    assert s.count(old) == count, (s.count(old), old[:90])
    s = s.replace(old, new)


rep("// rs15.c = rs14.c made safe for the Cabtaxi(12) size",
    "// rs17.c = rs15.c + the lattices of a system are built divisor by divisor, each from its parent, with exact quotients,\n"
    "//        and a branch of divisors is skipped when its parent lattice already has no vector inside the largest ellipse\n"
    "//        of the branch (see make_rs17.py).  Same set of records as rs15; their order inside a job can differ.\n"
    "// rs15.c = rs14.c made safe for the Cabtaxi(12) size")

# fval / fdot2: the same values, with a cheap conversion when the coordinate fits in 64 bits
rep("static inline ld fval(const Form*f,i128 x,i128 y){ ld X=(ld)x,Y=(ld)y; return f->a*X*X+f->b*X*Y+f->c*Y*Y; }",
    "static inline ld ldc(i128 x){ ll v=(ll)x; return (i128)v==x? (ld)v : (ld)x; }          /* rs17: same value as (ld)x */\n"
    "static inline ld fval(const Form*f,i128 x,i128 y){ ld X=ldc(x),Y=ldc(y); return f->a*X*X+f->b*X*Y+f->c*Y*Y; }")
rep("static inline ld fdot2(const Form*f,const i128*u,const i128*v){ ld x1=(ld)u[0],y1=(ld)u[1],x2=(ld)v[0],y2=(ld)v[1];",
    "static inline ld fdot2(const Form*f,const i128*u,const i128*v){ ld x1=ldc(u[0]),y1=ldc(u[1]),x2=ldc(v[0]),y2=ldc(v[1]);")

helpers = r'''/* ---- rs17: the lattices of one system, divisor by divisor ---- */
typedef struct { i128 g1[2], g2[2], q1[2], q2[2]; ld n1; } LB;   /* basis of { z : M z = 0 (mod m) }, the exact quotients q = M g / m, and f(g1) */
static u128 SUF[65];                                      /* SUF[i] = product of the prime powers of D from index i on */
static unsigned char INV8[128][128];                      /* inverses modulo the primes below 128 */
static void init17(void){ for(int p=2;p<128;p++) for(int a=1;a<p;a++) for(int b=1;b<p;b++) if(a*b%p==1){ INV8[p][a]=(unsigned char)b; break; } }
static u128 PRM[64]; static int PEX[64], NPR=0;           /* the primes of D, largest first, and their exponents */
static u128 LIM_E=0, LIM_C=0;                             /* E lattices: m*m <= D.  C lattices: m*m < D */
static int OLDLAT=0; static ull c_pruned=0;
static inline i128 mulck(i128 a, i128 b){ i128 r; ll x=(ll)a, y=(ll)b; if((i128)x==a && (i128)y==b) return (i128)x*(i128)y;
  if(__builtin_mul_overflow(a,b,&r)){ fprintf(stderr,"rs17: product beyond 128 bits\n"); exit(30); } return r; }
static inline i128 addck(i128 a, i128 b){ i128 r; if(__builtin_add_overflow(a,b,&r)){ fprintf(stderr,"rs17: sum beyond 128 bits\n"); exit(30); } return r; }
static inline ull modp128(i128 x, ull p){ int ng=x<0; u128 y=ng? (u128)(-x) : (u128)x; ull r=(y>>64)==0? (ull)y%p : (ull)(y%p); return (ng && r)? p-r : r; }
static ull invmod64(ull a, ull p){ ll t=0, nt=1; ull r=p, nr=a; while(nr){ ull q=r/nr; ll tt=t-(ll)q*nt; t=nt; nt=tt; ull rr=r-q*nr; r=nr; nr=rr; }
  if(r!=1){ fprintf(stderr,"rs17: no inverse modulo %llu\n",p); exit(29); } if(t<0) t+=(ll)p; return (ull)t; }
static inline void divex(i128 *x, ull p){ ll v=(ll)*x; i128 q; if((i128)v==*x){ ll w=v/(ll)p; q=w; if(w*(ll)p!=v) goto bad; } else { q=*x/(i128)p; if(q*(i128)p!=*x) goto bad; }
  *x=q; return; bad: fprintf(stderr,"rs17: quotient not exact\n"); exit(29); }
/* from the lattice modulo m to the lattice modulo m p (p prime) */
static void child17(const LB*par, ull p, LB*ch, int cyc){
  ull a0=modp128(par->q1[0],p), b0=modp128(par->q2[0],p), a1, b1, t1, t2;
  *ch=*par;
  if(cyc && (a0|b0)){ t1=a0; t2=b0; }                      /* cyclic case: the rank is 1, one row is enough (the exact divisions below check it) */
  else {
    a1=modp128(par->q1[1],p); b1=modp128(par->q2[1],p);
    if(!(a0|a1|b0|b1)){ divex(&ch->q1[0],p); divex(&ch->q1[1],p); divex(&ch->q2[0],p); divex(&ch->q2[1],p); return; }        /* rank 0 */
    if((ull)((u128)a0*b1%p)!=(ull)((u128)a1*b0%p)){                                                                           /* rank 2 */
      for(int k=0;k<2;k++){ ch->g1[k]=mulck(par->g1[k],(i128)p); ch->g2[k]=mulck(par->g2[k],(i128)p); } return; }
    if(a0|b0){ t1=a0; t2=b0; } else { t1=a1; t2=b1; }      /* x g1 + y g2 stays exactly when x t1 + y t2 = 0 (mod p) */
  }
  if(t1==0){ for(int k=0;k<2;k++) ch->g2[k]=mulck(par->g2[k],(i128)p); divex(&ch->q1[0],p); divex(&ch->q1[1],p); return; }
  ull inv= p<128? INV8[p][t1] : invmod64(t1,p), su= p<128? (ull)((unsigned)t2*(unsigned)inv%(unsigned)p) : (ull)((u128)t2*inv%p); if(su) su=p-su;   /* s = -t2/t1 */
  i128 sg=(i128)su; if(su>p/2) sg-=(i128)p;
  for(int k=0;k<2;k++){ ch->g1[k]=mulck(par->g1[k],(i128)p); ch->g2[k]=addck(par->g2[k],mulck(sg,par->g1[k])); ch->q2[k]=addck(par->q2[k],mulck(sg,par->q1[k])); }
  divex(&ch->q2[0],p); divex(&ch->q2[1],p);
}
/* Lagrange-Gauss reduction for f, as lat_reduce(); every step is applied to the quotients too */
static void red_pair(LB*b, const Form*f){
  { const i128 LIM=(i128)1<<62;                             /* first pass as lat_prereduce(): decisions in double, exact integer updates */
    if(b->g1[0]<LIM&&b->g1[0]>-LIM&&b->g1[1]<LIM&&b->g1[1]>-LIM&&b->g2[0]<LIM&&b->g2[0]>-LIM&&b->g2[1]<LIM&&b->g2[1]>-LIM){
      double a=(double)f->a, bb=(double)f->b, cc=(double)f->c;
      ll X1=(ll)b->g1[0], Y1=(ll)b->g1[1], X2=(ll)b->g2[0], Y2=(ll)b->g2[1];
      double x1=(double)X1, y1=(double)Y1, x2=(double)X2, y2=(double)Y2;
      double d1=a*x1*x1+bb*x1*y1+cc*y1*y1, d2=a*x2*x2+bb*x2*y2+cc*y2*y2;
      for(int it=0; it<300; it++){
        if(d2<d1){ ll t=X1; X1=X2; X2=t; t=Y1; Y1=Y2; Y2=t; double u=x1; x1=x2; x2=u; u=y1; y1=y2; y2=u; u=d1; d1=d2; d2=u;
          for(int k=0;k<2;k++){ i128 w=b->q1[k]; b->q1[k]=b->q2[k]; b->q2[k]=w; } }
        if(!(d1>0)) break;
        double mu=nearbyint((2*a*x1*x2+bb*(x1*y2+x2*y1)+2*cc*y1*y2)/(2*d1));
        if(mu==0 || !(fabs(mu)<4e18)) break;
        ll q=(ll)mu; i128 H0=(i128)X2-(i128)q*X1, H1=(i128)Y2-(i128)q*Y1;
        if(!(H0<LIM&&H0>-LIM&&H1<LIM&&H1>-LIM)) break;
        double h0=(double)(ll)H0, h1=(double)(ll)H1, dh=a*h0*h0+bb*h0*h1+cc*h1*h1;
        if(!(dh<d2)) break;
        X2=(ll)H0; Y2=(ll)H1; x2=h0; y2=h1; d2=dh;
        b->q2[0]=addck(b->q2[0],-mulck((i128)q,b->q1[0])); b->q2[1]=addck(b->q2[1],-mulck((i128)q,b->q1[1]));
      }
      b->g1[0]=X1; b->g1[1]=Y1; b->g2[0]=X2; b->g2[1]=Y2;
    } }
  ld n1=fval(f,b->g1[0],b->g1[1]), n2=fval(f,b->g2[0],b->g2[1]);
  for(int it=0; it<200000; it++){
    if(n2<n1){ for(int k=0;k<2;k++){ i128 t=b->g1[k]; b->g1[k]=b->g2[k]; b->g2[k]=t; t=b->q1[k]; b->q1[k]=b->q2[k]; b->q2[k]=t; } ld t=n1; n1=n2; n2=t; }
    if(!(n1>0)){ fprintf(stderr,"red_pair: zero vector\n"); exit(3); }
    b->n1=n1;
    ld mu=roundl(fdot2(f,b->g1,b->g2)/(2*n1));
    if(mu==0) return;
    if(!(mu<1e30L && mu>-1e30L)){ fprintf(stderr,"red_pair: step too large\n"); exit(30); }
    i128 q=(i128)mu; i128 h0=addck(b->g2[0],-mulck(q,b->g1[0])), h1=addck(b->g2[1],-mulck(q,b->g1[1]));
    ld nh=fval(f,h0,h1);                                   /* the value lat_reduce() would compute again on the next round */
    if(!(nh<n2)) return;
    b->g2[0]=h0; b->g2[1]=h1; b->q2[0]=addck(b->q2[0],-mulck(q,b->q1[0])); b->q2[1]=addck(b->q2[1],-mulck(q,b->q1[1])); n2=nh;
  }
  fprintf(stderr,"red_pair: no convergence\n"); exit(3);
}
static void lat_enum(i128 *g1, i128 *g2, const Form*f, ld T, Ctx *ctx);
/* one lattice: kind 0 is an E lattice (M = L, m = H), kind 1 a C lattice (M = adjugate of L, m = K = D/H).  Same steps as rs15. */
static void visit17(Ctx*c, int kind, const Form*f, LB*b, u128 m, i128 cL, const i128*M){
  i128 *g1=b->g1, *g2=b->g2;
#ifdef CHECKID
  { i128 det=g1[0]*g2[1]-g1[1]*g2[0]; if(det<0) det=-det; i128 mi=(i128)m; i128 idx=(mi/gcd128(cL,mi))*(mi/gcd128((i128)c->D/cL,mi));
    if(det!=idx){ fprintf(stderr,"lattice %c: index mismatch A=%lld B=%lld\n",kind?'C':'E',c->A,c->B); exit(19); }
    for(int v=0;v<2;v++){ const i128*g=v?g2:g1; const i128*q=v?b->q2:b->q1;
      if(M[0]*g[0]+M[1]*g[1]!=mi*q[0] || M[2]*g[0]+M[3]*g[1]!=mi*q[1]){ fprintf(stderr,"lattice %c: quotient mismatch A=%lld B=%lld\n",kind?'C':'E',c->A,c->B); exit(19); } }
    c_idx++; }
#else
  (void)cL; (void)M;
#endif
  ld T;
  if(kind==0){ c_latE++; T=2*CMAXL*(ld)m; } else { c_latC++; T=6*(ld)c->B*CMAXL*(ld)m; }
  if(b->n1*(1-SLK)>T*(1+SLK)){ c_empty++; return; }
  if(kind==0){ c->H=m; c->K=c->D/m; } else { c->K=m; c->H=c->D/m; }
  if(dry){ lat_enum(g1,g2,f,T,c); return; }
  if(kind==0){ for(int k=0;k<2;k++){ c->eg1[k]=g1[k]; c->eg2[k]=g2[k]; c->cg1[k]=b->q1[k]; c->cg2[k]=b->q2[k]; } }
  else { int sg=c->det<0? -1:1; for(int k=0;k<2;k++){ c->cg1[k]=g1[k]; c->cg2[k]=g2[k]; c->eg1[k]=sg*b->q1[k]; c->eg2[k]=sg*b->q2[k]; } }
  c->small=1; for(int q=0;q<2;q++){ i128 v[4]={c->eg1[q],c->eg2[q],c->cg1[q],c->cg2[q]}; for(int w=0;w<4;w++) if(!(v[w]<((i128)1<<30)&&v[w]>-((i128)1<<30))) c->small=0; }
  if(c->small) for(int q=0;q<2;q++){ c->se1[q]=(ll)c->eg1[q]; c->se2[q]=(ll)c->eg2[q]; c->sc1[q]=(ll)c->cg1[q]; c->sc2[q]=(ll)c->cg2[q]; }
  lat_enum(g1,g2,f,T,c);
}
static ull count17(u128 m, int i0, int *ex, u128 lim){ ull n=0;
  for(int j=i0;j<NPR;j++){ if(ex[j]>=PEX[j]) continue; u128 mm=m*PRM[j]; if(mm>lim) continue; ex[j]++; n+=1+count17(mm,j,ex,lim); ex[j]--; } return n; }
/* all divisors m' = m * (primes from index i0 on) within the limit, below the node (b, m) */
static void walk17(Ctx*c, int kind, const Form*f, const LB*b, u128 m, int i0, int *ex, i128 cL, const i128*M, u128 rem){
  u128 lim=kind? LIM_C : LIM_E;
  ld coef=kind? 6*(ld)c->B*CMAXL : 2*CMAXL;                 /* ellipse bound per unit of the modulus */
  { u128 top=m*rem; if(top>lim) top=lim;                    /* no modulus below this node exceeds top (rem = what is left to multiply by) */
    ld tmax=coef*(ld)top;                                    /* so no ellipse bound below exceeds tmax */
    if(b->n1*(1-SLK)>tmax*(1+SLK)){ ull n=count17(m,i0,ex,lim); if(kind) c_latC+=n; else c_latE+=n; c_empty+=n; c_pruned+=n; return; } }
  int cyc=(cL==1);
  for(int j=i0;j<NPR;j++){
    if(ex[j]>=PEX[j]) continue;
    u128 mm=m*PRM[j]; if(mm>lim) continue;
    ex[j]++; u128 r2=SUF[j+1]; for(int t=ex[j];t<PEX[j];t++) r2*=PRM[j];
    { u128 top=mm*r2; if(top>lim) top=lim;                  /* the child's lattices lie inside this one: same argument, smaller bound */
      if(b->n1*(1-SLK)>coef*(ld)top*(1+SLK)){ ull n=1+count17(mm,j,ex,lim); if(kind) c_latC+=n; else c_latE+=n; c_empty+=n; c_pruned+=n; ex[j]--; continue; } }
    LB ch; child17(b,(ull)PRM[j],&ch,cyc); red_pair(&ch,f);
    visit17(c,kind,f,&ch,mm,cL,M); walk17(c,kind,f,&ch,mm,j,ex,cL,M,r2); ex[j]--;
  }
}
'''
rep("/* all lattice points i*g1+j*g2 (half plane) with f <= T ; (g1,g2) reduced for f */",
    helpers + "/* all lattice points i*g1+j*g2 (half plane) with f <= T ; (g1,g2) reduced for f */")

# the primes of D and the two limits, once per row
rep("  gen_divs(pf,np);\n  double t1=now(); t_prep+=t1-t0;\n",
    "  gen_divs(pf,np);\n"
    "  { NPR=0; for(int i=np-1;i>=0;){ int j=i; while(j>=0&&pf[j]==pf[i]) j--; if(NPR>=64){ fprintf(stderr,\"too many primes\\n\"); exit(31); } PRM[NPR]=pf[i]; PEX[NPR]=i-j; NPR++; i=j; }\n"
    "    SUF[NPR]=1; for(int i=NPR-1;i>=0;i--){ u128 v=SUF[i+1]; for(int t=0;t<PEX[i];t++) v*=PRM[i]; SUF[i]=v; }\n"
    "    u128 r=(u128)sqrtl((ld)D); while(r*r>D) r--; while((r+1)*(r+1)<=D) r++; LIM_E=r; LIM_C=(r*r==D)? r-1 : r; }\n"
    "  double t1=now(); t_prep+=t1-t0;\n")

# the loop over divisors: keep the old one under RS_OLDLAT, add the walk
a = s.index("    for(int k=0;k<ndiv;k++){\n")
b = s.index("  double t2=now(); t_lat+=t2-t1;")
old = s[a:b]
assert old.endswith("      }\n    }\n  }\n"), repr(old[-40:])
old_loop = old[:-len("  }\n")]
new = ("    if(!OLDLAT){                                            /* rs17: the walk over the divisors */\n"
       "      LB rt; int ex[64]; for(int q=0;q<NPR;q++) ex[q]=0;\n"
       "      i128 ME[4]={c.L11,c.L12,c.L21,c.L22}, MC[4]={m11,m12,m21,m22};\n"
       "      rt.g1[0]=1; rt.g1[1]=0; rt.g2[0]=0; rt.g2[1]=1; rt.q1[0]=c.L11; rt.q1[1]=c.L21; rt.q2[0]=c.L12; rt.q2[1]=c.L22;\n"
       "      red_pair(&rt,&fE); visit17(&c,0,&fE,&rt,1,cL,ME); walk17(&c,0,&fE,&rt,1,0,ex,cL,ME,SUF[0]);\n"
       "      if(LIM_C>=1){ rt.g1[0]=1; rt.g1[1]=0; rt.g2[0]=0; rt.g2[1]=1; rt.q1[0]=m11; rt.q1[1]=m21; rt.q2[0]=m12; rt.q2[1]=m22;\n"
       "        red_pair(&rt,&fC); visit17(&c,1,&fC,&rt,1,cL,MC); walk17(&c,1,&fC,&rt,1,0,ex,cL,MC,SUF[0]); }\n"
       "      continue; }\n" + old_loop + "  }\n")
s = s[:a] + new + s[b:]

rep("  DSUM=(ull)DMAXL; DSUM2=2*DSUM; if(getenv(\"RS_NOSUM\")) NOSUM=1;",
    "  DSUM=(ull)DMAXL; DSUM2=2*DSUM; if(getenv(\"RS_NOSUM\")) NOSUM=1;\n"
    "  if(getenv(\"RS_OLDLAT\")) OLDLAT=1;\n  init17();")
rep("c_pnew,c_pdup,c_pflush,c_pgrow,c_sum);",
    "c_pnew,c_pdup,c_pflush,c_pgrow,c_sum);\n  if(getenv(\"RS_STAT\")) fprintf(stderr,\"pruned_lattices %llu\\n\",c_pruned);")
open(dst, "w").write(s)
print("wrote", dst, len(s.splitlines()), "lines")
