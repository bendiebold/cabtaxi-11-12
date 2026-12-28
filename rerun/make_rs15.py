#!/usr/bin/env python3
"""make_rs15.py rs14.c rs15.c : write rs15.c from rs14.c.

rs15 finds the same records as rs14 and writes them in the same order.  What changes:
  1. emit(): the cube sums are computed from the pair sum and difference, so nothing overflows 128 bits when the
     coordinates reach 2.4e13 (the size needed for Cabtaxi(12)).  A pairing whose pair sum exceeds Dmax is dropped
     at once: its n is above N.  The zero-sum-of-cubes test is exact for coordinates below 2^62.
  2. Factoring: Montgomery arithmetic and Brent's cycle finding.  Same prime factors, found faster.
     The primality test (first twelve primes as bases) is proven below 3.18e23 and the program stops above that.
  3. elems(): the elements of norm n come from the factorisation of n, not from a loop over x.  Same list, same order.
  4. The slack of the floating-point region tests grows with the condition number of the row.  It stays at 1e-6
     for every row of the Cabtaxi(11) table, so nothing changes there.
  5. The table of norms may be a window: RS_BMOFF = index of the first bit of the file.
Every replacement below must match exactly once.
"""
import sys

src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()


def rep(old, new, count=1):
    global s
    assert s.count(old) == count, (s.count(old), old[:90])
    s = s.replace(old, new)


def between(start, end, new):
    """Replace everything from the line starting with `start` up to (not including) the line starting with `end`."""
    global s
    i = s.index(start)
    j = s.index(end, i)
    s = s[:i] + new + s[j:]


# ---- header
rep("// rs14.c = rs13.c + a first pass",
    "// rs15.c = rs14.c made safe for the Cabtaxi(12) size (see make_rs15.py): overflow-free emit(), fast factoring,\n"
    "//        norm elements from the factorisation, slack that grows with the row's condition number, windowed table of norms.\n"
    "//        Same records in the same order as rs14.\n"
    "// rs14.c = rs13.c + a first pass")

# ---- table of norms with an offset
rep("static int canon=0; static ull c_noncanon=0, c_raw=0; static const unsigned char *NORMBITS=NULL; static ull NORMMAX=0;\n"
    "static inline int nbit(ll i){ if((ull)i>NORMMAX){ fprintf(stderr,\"bitmap too short for %lld\\n\",i); exit(22); } return (NORMBITS[i>>3]>>(i&7))&1; }",
    "static int canon=0; static ull c_noncanon=0, c_raw=0; static const unsigned char *NORMBITS=NULL; static ull NORMMAX=0, NORMOFF=0;\n"
    "static inline int nbit(ll i){ ull k=(ull)i-NORMOFF; if((ull)i<NORMOFF||k>NORMMAX){ fprintf(stderr,\"bitmap does not cover %lld\\n\",i); exit(22); } return (NORMBITS[k>>3]>>(k&7))&1; }\n"
    "static ld SLK=1e-6L;                                  /* rs15: slack of the region tests, set for each row */")

# ---- factoring
FACT = r'''/* ---- factoring (rs15: Montgomery arithmetic and Brent's cycle finding; the prime factors are the same) ---- */
static ull mulmod(ull a, ull b, ull m){ return (ull)((u128)a*b % m); }
static ull powmod(ull a, ull e, ull m){ ull r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static const ull MRB[12]={2,3,5,7,11,13,17,19,23,29,31,37};
/* Strong pseudoprime tests to the first twelve primes prove primality below psi_12 = 318665857834031151167461. */
#define PSI12 ((((u128)17274)<<64)|(u128)16800704772356552677ULL)
typedef struct { u128 n; ull nneg; u128 one, r2; } Mont;        /* odd n < 2^126; one = 2^128 mod n, r2 = 2^256 mod n */
static inline u128 mont_mul(u128 a, u128 b, const Mont*M){      /* a b 2^-128 mod n, for a, b < n */
  ull a0=(ull)a, a1=(ull)(a>>64), b0=(ull)b, b1=(ull)(b>>64), n0=(ull)M->n, n1=(ull)(M->n>>64);
  u128 p00=(u128)a0*b0, p01=(u128)a0*b1, p10=(u128)a1*b0, p11=(u128)a1*b1;
  ull t0=(ull)p00;
  u128 mid=(p00>>64)+(ull)p01+(ull)p10;
  ull t1=(ull)mid;
  u128 hi=(mid>>64)+(p01>>64)+(p10>>64)+p11;
  ull t2=(ull)hi, t3=(ull)(hi>>64);
  ull m=t0*M->nneg;
  u128 c=(u128)m*n0+t0;
  c=(c>>64)+(u128)m*n1+t1; t1=(ull)c;
  c=(c>>64)+t2; t2=(ull)c;
  t3+=(ull)(c>>64);
  m=t1*M->nneg;
  c=(u128)m*n0+t1;
  c=(c>>64)+(u128)m*n1+t2; t2=(ull)c;
  c=(c>>64)+t3; t3=(ull)c;
  u128 r=((u128)t3<<64)|t2; if(r>=M->n) r-=M->n; return r; }
static void mont_init(Mont*M, u128 n){
  if(!(n&1) || (n>>126)){ fprintf(stderr,"mont_init: modulus out of range\n"); exit(25); }
  M->n=n; ull n0=(ull)n, x=n0; for(int i=0;i<6;i++) x*=2-n0*x; M->nneg=0-x;
  u128 r=((u128)0-n)%n; M->one=r;
  for(int i=0;i<128;i++){ r+=r; if(r>=n) r-=n; } M->r2=r; }
static inline u128 to_mont(u128 a, const Mont*M){ return mont_mul(a%M->n, M->r2, M); }
static u128 mont_pow(u128 a, u128 e, const Mont*M){ u128 r=M->one; while(e){ if(e&1) r=mont_mul(r,a,M); a=mont_mul(a,a,M); e>>=1; } return r; }
static int isprime128(u128 n){
  if(n<2) return 0;
  for(int i=0;i<12;i++){ if(n%MRB[i]==0) return n==MRB[i]; }
  if(n>=PSI12){ fprintf(stderr,"isprime128: number beyond the proven range of the test\n"); exit(24); }
  Mont M; mont_init(&M,n);
  u128 d=n-1; int s=0; while((d&1)==0){d>>=1;s++;}
  u128 mone=n-M.one;
  for(int i=0;i<12;i++){ u128 x=mont_pow(to_mont(MRB[i],&M),d,&M); if(x==M.one||x==mone) continue; int comp=1; for(int r=1;r<s;r++){ x=mont_mul(x,x,&M); if(x==mone){comp=0;break;} } if(comp) return 0; }
  return 1; }
static int isprime(ull n){ return isprime128((u128)n); }
static u128 gcdu128(u128 a,u128 b);
static u128 rho128(u128 n){                                    /* a proper factor of the composite n */
  if((n&1)==0) return 2;
  for(ull p=3;p<50;p+=2) if(n%p==0) return p;
  Mont M; mont_init(&M,n);
  for(u128 c0=1;;c0++){
    u128 c=to_mont(c0,&M), y=to_mont(2,&M), x=y, ys=y, q=M.one, g=1; ull r=1;
    do { x=y;
      for(ull i=0;i<r;i++){ y=mont_mul(y,y,&M)+c; if(y>=n) y-=n; }
      ull k=0;
      do { ys=y; ull lim=r-k<128?r-k:128;
        for(ull i=0;i<lim;i++){ y=mont_mul(y,y,&M)+c; if(y>=n) y-=n; q=mont_mul(q,x>y?x-y:y-x,&M); }
        g=gcdu128(q,n); k+=lim;
      } while(k<r && g==1);
      r*=2;
    } while(g==1);
    if(g==n){ do { ys=mont_mul(ys,ys,&M)+c; if(ys>=n) ys-=n; g=gcdu128(x>ys?x-ys:ys-x,n); } while(g==1); }
    if(g!=n) return g;
  }
}
static void factor128(u128 n, u128 *pf, int *np){ if(n==1) return; if(isprime128(n)){ pf[(*np)++]=n; return; } u128 d=rho128(n); factor128(d,pf,np); factor128(n/d,pf,np); }
static void factor_rec(ull n, u128 *pf, int *np){ factor128((u128)n,pf,np); }
'''
between("/* ---- factoring ---- */", "static int cmpu128(", FACT)
# gcdu128 is defined above the factoring block already; drop the forward declaration's duplicate definition problem
rep("static u128 gcdu128(u128 a,u128 b);\n", "")
rep("#define MAXDIV 400000", "#define MAXDIV 2000000")

# ---- emit(): overflow-free
rep('''  if(p*c->B+r*c->A!=0 || Y[0]*Y[0]*Y[0]+Y[1]*Y[1]*Y[1]+Y[2]*Y[2]*Y[2]+Y[3]*Y[3]*Y[3]!=0){ fprintf(stderr,"emit: identity failed A=%lld B=%lld\\n",c->A,c->B); exit(4); }
  c_quad++;
  i128 n0[3], nmin=0;
  for(int m=0;m<3;m++){ i128 a_=Y[PI_[m][0]], b_=Y[PI_[m][1]]; i128 v=a_*a_*a_+b_*b_*b_; n0[m]=v; i128 av=v<0?-v:v; if(av>0&&(nmin==0||av<nmin)) nmin=av; }
  if(nmin==0) return;''',
    '''  if(p*c->B+r*c->A!=0 || !cubes_zero(Y)){ fprintf(stderr,"emit: identity failed A=%lld B=%lld\\n",c->A,c->B); exit(4); }
  c_quad++;
  i128 n0[3], nmin=0; int ok[3];
  for(int m=0;m<3;m++){ i128 v=0; ok[m]=pair_cubes(Y[PI_[m][0]],Y[PI_[m][1]],&v); n0[m]=v; i128 av=v<0?-v:v; if(ok[m]&&av>0&&(nmin==0||av<nmin)) nmin=av; }
  if(nmin==0) return;''')
rep('''    nmin=0; for(int m=0;m<3;m++){ i128 a_=Y[PI_[m][0]], b_=Y[PI_[m][1]]; i128 v=a_*a_*a_+b_*b_*b_; n0[m]=v; i128 av=v<0?-v:v; if(av>0&&(nmin==0||av<nmin)) nmin=av; } }''',
    '''    nmin=0; for(int m=0;m<3;m++){ i128 v=0; ok[m]=pair_cubes(Y[PI_[m][0]],Y[PI_[m][1]],&v); n0[m]=v; i128 av=v<0?-v:v; if(ok[m]&&av>0&&(nmin==0||av<nmin)) nmin=av; }
    if(nmin==0) return; }''')
rep('''  for(ll j=1;;j++){
    if((i128)j*mx>CMAX) break;
    i128 j3=(i128)j*j*j; if(j3*nmin>NLIM) break;
    for(int m=0;m<3;m++){
      i128 v=n0[m]; if(v==0) continue; i128 n=(v<0?-v:v)*j3; if(n>NLIM) continue;''',
    '''  /* rs15: jm[m] = the largest j with |n0[m]| j^3 <= N, found once, so the loop multiplies only when the product fits */
  ll jm[3], jtop=0;
  for(int m=0;m<3;m++){ jm[m]=0; i128 av_=n0[m]<0?-n0[m]:n0[m]; if(!ok[m]||av_==0||av_>NLIM) continue;
    i128 q=NLIM/av_; ll r_=(ll)cbrtl((ld)q); while((i128)(r_+1)*(r_+1)*(r_+1)<=q) r_++; while((i128)r_*r_*r_>q) r_--; jm[m]=r_; if(r_>jtop) jtop=r_; }
  for(ll j=1;;j++){
    if((i128)j*mx>CMAX) break;
    if(j>jtop) break;
    i128 j3=(i128)j*j*j;
    for(int m=0;m<3;m++){
      i128 v=n0[m]; if(j>jm[m]) continue; i128 n=(v<0?-v:v)*j3;''')
rep('''      if(s2<=0 || (i128)s1*((i128)s1*s1+3*(i128)t1*t1)!=4*n || (i128)s2*((i128)s2*s2+3*(i128)t2*t2)!=4*n){ fprintf(stderr,"emit: bad record\\n"); exit(8); }''',
    '''      if(s2<=0 || s1>DMAXL || (i128)s1*((i128)s1*s1+3*(i128)t1*t1)!=4*n || (i128)s2*((i128)s2*s2+3*(i128)t2*t2)!=4*n){ fprintf(stderr,"emit: bad record\\n"); exit(8); }''')
HELP = r'''/* rs15: exact tests that cannot overflow.  Coordinates are at most CMAX < 2^62 in absolute value here.
   cubes_zero: the sum S of the four cubes has |S| < 2^188, and S = 0 exactly when S = 0 modulo 2^128 and modulo the prime 2^61 - 1.
   pair_cubes: a^3 + b^3 = s (s^2 + 3 t^2) / 4 with s = a + b, t = a - b.  If |s| > Dmax then |a^3 + b^3| >= |s|^3 / 4 > N and the
   pairing gives no record: return 0.  Otherwise |s| < 2^31 and s^2 + 3 t^2 < 2^95, so the product fits in 127 bits. */
#define P61 2305843009213693951ULL
static inline ull m61(u128 x){ ull v=(ull)(x&P61)+(ull)(x>>61); v=(v&P61)+(v>>61); if(v>=P61) v-=P61; return v; }   /* x mod 2^61 - 1, for x < 2^122 */
static inline ull cube61(i128 y){ ll v=(ll)y; ull a=v<0? P61-((ull)(-v))%P61 : ((ull)v)%P61; if(a==P61) a=0; return m61((u128)m61((u128)a*a)*a); }
static int cubes_zero(const i128*Y){
  u128 w=0; ull z=0;
  for(int i=0;i<4;i++){ u128 u=(u128)Y[i]; w+=u*u*u; z+=cube61(Y[i]); if(z>=P61) z-=P61; }
  return w==0 && z==0; }
static inline int pair_cubes(i128 a, i128 b, i128 *v){
  i128 s=a+b, as_=s<0?-s:s; if(as_>DMAXL) return 0;
  i128 t=a-b; *v=s*(s*s+3*t*t)/4; return 1; }
'''
rep("static void emit(Ctx*c, i128 e1, i128 e2, i128 c1, i128 c2){", HELP + "static void emit(Ctx*c, i128 e1, i128 e2, i128 c1, i128 c2){")

# ---- slack of the region tests
rep("  ld Tm=T*(1+1e-6L);\n  if(G11*(1-1e-6L)>Tm) return;", "  ld Tm=T*(1+SLK);\n  if(G11*(1-SLK)>Tm) return;")
rep("        if(fval(&fE,g1[0],g1[1])*(1-1e-6L)>TE*(1+1e-6L)){ c_empty++; continue; }", "        if(fval(&fE,g1[0],g1[1])*(1-SLK)>TE*(1+SLK)){ c_empty++; continue; }")
rep("        if(fval(&fC,g1[0],g1[1])*(1-1e-6L)>TC*(1+1e-6L)){ c_empty++; continue; }", "        if(fval(&fC,g1[0],g1[1])*(1-SLK)>TC*(1+SLK)){ c_empty++; continue; }")
rep("static void process_row(ll A, ll B){\n  pq_reset();",
    "static void process_row(ll A, ll B){\n  pq_reset();\n"
    "  /* rs15: the two forms have condition number at most 1.34 B/(B-A) + 1.  Long double keeps 64 bits, so the region tests\n"
    "     carry a relative error of a few 1e-18 times that number.  The slack is more than twenty times that, and never below 1e-6. */\n"
    "  { ld cond=1.34L*(ld)B/(ld)(B-A)+1; SLK=4e-17L*cond; if(SLK<1e-6L) SLK=1e-6L; if(SLK>1e-3L){ fprintf(stderr,\"row too ill-conditioned\\n\"); exit(26); } }")

# ---- elems(): from the factorisation
ELEMS = r'''/* rs15: the elements x + y w of norm n with 0 <= y < x, one for each class up to units, in increasing (x, y).
   That is the list the loop of rs14 produced.  Here it is built from the prime factors of n:
   a prime p = 1 (mod 3) splits as pi * conj(pi), 3 = -w^2 (1 - w)^2, and a prime p = 2 (mod 3) must divide n to an even power. */
typedef struct { i128 x, y; } Ez;
static inline Ez ez_mul(Ez a, Ez b){ Ez r; r.x=a.x*b.x-a.y*b.y; r.y=a.x*b.y+a.y*b.x-a.y*b.y; return r; }
static inline Ez ez_conj(Ez a){ Ez r; r.x=a.x-a.y; r.y=-a.y; return r; }
static inline i128 ez_norm(Ez a){ return a.x*a.x-a.x*a.y+a.y*a.y; }
static inline i128 rdiv(i128 a, i128 b){ i128 q=a/b, r=a-q*b; if(2*(r<0?-r:r)>b){ if(r<0) q--; else q++; } return q; }   /* nearest integer to a/b, b > 0 */
static Ez ez_gcd(Ez a, Ez b){
  while(b.x!=0||b.y!=0){ Ez bc=ez_conj(b); Ez t=ez_mul(a,bc); i128 nb=ez_norm(b); Ez q; q.x=rdiv(t.x,nb); q.y=rdiv(t.y,nb); Ez qb=ez_mul(q,b); Ez r; r.x=a.x-qb.x; r.y=a.y-qb.y; a=b; b=r; }
  return a; }
static Ez prime_elem(ull p){                                   /* N = p for a prime p = 1 (mod 3) */
  ull r=1; for(ull g=2; g<1000; g++){ r=powmod(g,(p-1)/3,p); if(r!=1) break; }
  if(r==1 || (ull)(((u128)r*r+r+1)%p)!=0){ fprintf(stderr,"prime_elem: no cube root of unity mod %llu\n",p); exit(27); }
  Ez a={ (i128)p, 0 }, b={ (i128)r, -1 };                       /* N(r - w) = r^2 + r + 1 = 0 (mod p) */
  Ez g=ez_gcd(a,b); if(ez_norm(g)!=(i128)p){ fprintf(stderr,"prime_elem: gcd failed for %llu\n",p); exit(27); }
  return g; }
static int cmp_ez(const void*a,const void*b){ const Ez*u=a,*v=b; if(u->x!=v->x) return u->x<v->x?-1:1; if(u->y!=v->y) return u->y<v->y?-1:1; return 0; }
static int elems(ll n, ll *xs, ll *ys, int cap){
  if(est && n<=NB){ int k=0; for(int i=est[n]; i<est[n+1]; i++){ if(k>=cap){ fprintf(stderr,"elems: too many\n"); exit(15);} xs[k]=ex[i]; ys[k]=ey[i]; k++; } return k; }
  u128 pf[64]; int np=0; ull m=(ull)n;
  for(int i=0;i<nsmallp && smallp[i]<1000 && (ull)smallp[i]*smallp[i]<=m;i++){ ull p=smallp[i]; while(m%p==0){ pf[np++]=p; m/=p; } }
  if(m>1){ if(m<1000000ULL) pf[np++]=m; else factor128((u128)m,pf,&np); }
  qsort(pf,np,sizeof(u128),cmpu128);
  static Ez L[MAXEL], T[MAXEL]; int nl=1; L[0].x=1; L[0].y=0;
  for(int i=0;i<np;){ int j=i; while(j<np&&pf[j]==pf[i]) j++; int e=j-i; ull p=(ull)pf[i]; i=j;
    if(p==3){ Ez th={1,2}; for(int k=0;k<e;k++) for(int t=0;t<nl;t++) L[t]=ez_mul(L[t],th); continue; }
    if(p%3==2){ if(e&1) return 0; i128 f=1; for(int k=0;k<e/2;k++) f*=p; for(int t=0;t<nl;t++){ L[t].x*=f; L[t].y*=f; } continue; }
    Ez pi=prime_elem(p), pc=ez_conj(pi); Ez pw[64]; pw[0].x=1; pw[0].y=0;
    if((long)nl*(e+1)>cap || e>60){ fprintf(stderr,"elems: too many\n"); exit(15); }
    /* pi^u conj(pi)^(e-u), u = 0..e */
    for(int u=0;u<=e;u++){ Ez z={1,0}; for(int k=0;k<u;k++) z=ez_mul(z,pi); for(int k=0;k<e-u;k++) z=ez_mul(z,pc); pw[u]=z; }
    int nt=0; for(int t=0;t<nl;t++) for(int u=0;u<=e;u++) T[nt++]=ez_mul(L[t],pw[u]);
    memcpy(L,T,sizeof(Ez)*nt); nl=nt; }
  for(int t=0;t<nl;t++){ Ez z=L[t]; int it=0;
    while(!(z.y>=0 && z.y<z.x)){ Ez w; w.x=z.x-z.y; w.y=z.x; z=w;        /* times 1 + w, a sixth root of unity */ if(++it>6){ fprintf(stderr,"elems: no associate in the sector\n"); exit(27); } }
    if(ez_norm(z)!=(i128)n){ fprintf(stderr,"elems: wrong norm\n"); exit(27); }
    L[t]=z; }
  qsort(L,nl,sizeof(Ez),cmp_ez);
  for(int t=1;t<nl;t++) if(L[t].x==L[t-1].x&&L[t].y==L[t-1].y){ fprintf(stderr,"elems: repeated element\n"); exit(27); }
  if(nl>cap){ fprintf(stderr,"elems: too many\n"); exit(15); }
  for(int t=0;t<nl;t++){ xs[t]=(ll)L[t].x; ys[t]=(ll)L[t].y; }
  return nl;
}
#define MAXEL_DUMMY 0
'''
between("static int elems(ll n, ll *xs, ll *ys, int cap){", "#define MAXEL 8192", "#define MAXEL 8192\n" + ELEMS)
rep("#define MAXEL_DUMMY 0\n#define MAXEL 8192\n", "")

# ---- main(): the window offset
rep('''    NORMBITS=mmap(NULL,st.st_size,PROT_READ,MAP_SHARED,fd,0); if(NORMBITS==MAP_FAILED){ perror("mmap"); return 2; } NORMMAX=(ull)st.st_size*8-1;''',
    '''    NORMBITS=mmap(NULL,st.st_size,PROT_READ,MAP_SHARED,fd,0); if(NORMBITS==MAP_FAILED){ perror("mmap"); return 2; } NORMMAX=(ull)st.st_size*8-1;
    { const char*e=getenv("RS_BMOFF"); if(e){ NORMOFF=strtoull(e,0,10); if(NORMOFF&7){ fprintf(stderr,"RS_BMOFF must be a multiple of 8\\n"); return 2; } } }''')

open(dst, "w").write(s)
print("wrote", dst, len(s.splitlines()), "lines")
