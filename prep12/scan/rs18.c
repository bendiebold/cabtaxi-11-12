// rs18.c = rs17.c + RS_PART=p/k: one part of a job, the lattice rows j = p (mod k) of every lattice (see make_rs18.py).
//        The k parts together visit every lattice point once; their record sets have to be merged, repeats removed.
// rs17.c = rs15.c + the lattices of a system are built divisor by divisor, each from its parent, with exact quotients,
//        and a branch of divisors is skipped when its parent lattice already has no vector inside the largest ellipse
//        of the branch (see make_rs17.py).  Same set of records as rs15; their order inside a job can differ.
// rs15.c = rs14.c made safe for the Cabtaxi(12) size (see make_rs15.py): overflow-free emit(), fast factoring,
//        norm elements from the factorisation, slack that grows with the row's condition number, windowed table of norms.
//        Same records in the same order as rs14.
// rs14.c = rs13.c + a first pass of the lattice reduction in double precision (exact integer steps; the long-double routine still decides).
//        Same set of records; their order inside a job can differ.
// rs13.c = rs12.c + row ends in double precision for short rows (Tm/G11 < 1e14), with one more point of margin. Same records.
// rs12.c = rs11.c + the sum screen: a point is tested only if one of its three pair sums Y0+Yk is at most Dmax in absolute value
//        (followed along each lattice row by second differences modulo 2^64; RS_NOSUM=1 switches it off). Same records as rs11.
// rs11.c = rs10.c + the set of primitive quadruples is emptied at every new row and grows as the row needs (it doubles when 70% full,
//        every key is moved; RS_PBITS = starting size, default 12; RS_PMAXBITS = largest size, default 27, where it is emptied instead).
// rs10.c = rs9.c + each primitive solution is written out once per row: a set of the primitive quadruples already seen in the
//        current row (exact keys, cleared when 70% full) stops the same quadruple and all its multiples being written again.
//        Nothing else changes; a quadruple that is skipped was written in full, from the same row, earlier in the same run.
// rs9.c = rs8.c + raw_pairs: the number of (A, d) pairs a job covers, so that the jobs of a run can be shown to cover the plane exactly once
// rs8.c = rs7.c + job mode (rows generated from a bitmap of norms, with A and d ranges) + each pair written once, from its smallest row
//        (always in job mode; in other modes when the environment variable RS_CANON is set) + the norm elements of A are kept between rows
// rs7.c = rs6.c + binary pair records when the output name ends in .bin (24 bytes: n as two u64, s1, s2 as u32)
//        + the duplicate filter is now a cache that is cleared when 70% full (duplicates are removed again when collating)
// rs6.c = rs5.c + (test build) exact index check of every lattice basis, and counters for the two candidate paths
// rs5.c = rs4.c with one fix: the small-prime table now reaches sqrt(Dmax), so d is always factored completely in rows mode

// rs2.c : row scanner with elliptical regions, optional row cap, arithmetic safe for the 11-way size.
//   rs2 scan N outfile MROW Alo Ahi hash_bits      rows A<B=A+d, gcd(A,d)=1, A*d <= MROW (0 = 0.808826 N^(4/9) + 2), d <= (4N)^(1/3)
//   rs2 rows N outfile MROW rowsfile hash_bits     only the rows "A d" listed in rowsfile (timing mode; prints one line per live row)
// Mathematics as in rs.c (Proposition R).  New: the candidates e (or c0) are taken from an ELLIPSE instead of a disc:
//   |Y0-Y1| = |j| Qu(e)/H with Qu(e) = 2B^2 N(e) + A Tr(eps conj(a) b e^2) positive definite, and |Y0-Y1| <= 2 Cmax,
//   and H N(c0) + (D/H) N(e) = 3B Qu(e)/H.  So Qu(e) <= 2 Cmax H, or in c0:  N(adj(L)c0) + D N(c0) <= 6 B Cmax (D/H).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
typedef __int128 i128; typedef unsigned __int128 u128;
typedef long long ll; typedef unsigned long long ull; typedef long double ld;

static i128 NLIM; static ll CMAX, MROW, NB, DMAXL; static ld CMAXL;
static int *spf=NULL, *est=NULL, *ex=NULL, *ey=NULL;
static int *smallp=NULL, nsmallp=0;   /* primes up to max(10000, sqrt(Dmax)+2), so trial division factors every d <= Dmax completely */
static FILE *fout;
static ull c_rows=0,c_live=0,c_sys=0,c_latE=0,c_latC=0,c_empty=0,c_pts=0,c_quad=0,c_cand=0,c_rec=0;
static double t_prep=0,t_lat=0;
static double CMAXD=0, NLIMD=0; static int dry=0; static ld c_exp=0; static ull c_fpass=0, c_big=0;
static ull DSUM=0, DSUM2=0, c_sum=0;                          /* rs12: the sum screen (NOSUM is declared above lat_prereduce) */
static ull c_idx=0, c_es=0, c_eb=0, c_flush=0; static int binmode=0;
static int canon=0; static ull c_noncanon=0, c_raw=0; static const unsigned char *NORMBITS=NULL; static ull NORMMAX=0, NORMOFF=0;
static inline int nbit(ll i){ ull k=(ull)i-NORMOFF; if((ull)i<NORMOFF||k>NORMMAX){ fprintf(stderr,"bitmap does not cover %lld\n",i); exit(22); } return (NORMBITS[k>>3]>>(k&7))&1; }
static ld SLK=1e-6L;                                  /* rs15: slack of the region tests, set for each row */
static double now(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec+1e-9*ts.tv_nsec; }

static ll gcdll(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
static ull gcdull(ull a, ull b){ while(b){ull t=a%b;a=b;b=t;} return a; }
static i128 gcd128(i128 a, i128 b){ if(a<0)a=-a; if(b<0)b=-b; while(b){i128 t=a%b;a=b;b=t;} return a; }
static u128 gcdu128(u128 a,u128 b){ while(b){u128 t=a%b;a=b;b=t;} return a; }
static void pr128(FILE*f, i128 v){ char buf[64]; int i=62; buf[63]=0; if(v==0){fputs("0",f);return;} int neg=v<0; if(neg)v=-v; while(v>0){ buf[i--]='0'+(int)(v%10); v/=10; } if(neg)buf[i--]='-'; fputs(buf+i+1,f); }
static i128 parse128(const char*s){ i128 v=0; while(*s>='0'&&*s<='9'){ v=v*10+(*s-'0'); s++; } return v; }

/* ---- factoring (rs15: Montgomery arithmetic and Brent's cycle finding; the prime factors are the same) ---- */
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
static int cmpu128(const void*a,const void*b){ u128 x=*(const u128*)a,y=*(const u128*)b; return x<y?-1:(x>y); }
#define MAXDIV 2000000
static u128 divs[MAXDIV]; static int ndiv;
static void gen_divs(u128 *pf, int np){ ndiv=1; divs[0]=1; int i=0; while(i<np){ int j=i; while(j<np&&pf[j]==pf[i]) j++; int e=j-i, cur=ndiv; u128 pk=1;
    for(int k=1;k<=e;k++){ pk*=pf[i]; for(int t=0;t<cur;t++){ if(ndiv>=MAXDIV){ fprintf(stderr,"too many divisors\n"); exit(12);} divs[ndiv++]=divs[t]*pk; } } i=j; } }

/* ---- hash set of records ---- */
typedef struct { ull nlo, nhi; ll s1, s2; } Key;
static Key *HT; static ull HTmask, HTcount=0;
static int ht_insert(i128 n, ll s1, ll s2){ ull nlo=(ull)n, nhi=(ull)((u128)n>>64);
  ull h=nlo*0x9E3779B97F4A7C15ULL ^ (nhi+0x632BE59BD9B4E019ULL)*0xD6E8FEB86659FD93ULL ^ (ull)s1*0xC2B2AE3D27D4EB4FULL ^ (ull)s2*0x165667B19E3779F9ULL; h^=h>>29;
  ull i=h&HTmask; while(HT[i].s1!=0){ if(HT[i].nlo==nlo&&HT[i].nhi==nhi&&HT[i].s1==s1&&HT[i].s2==s2) return 0; i=(i+1)&HTmask; }
  HT[i].nlo=nlo; HT[i].nhi=nhi; HT[i].s1=s1; HT[i].s2=s2; HTcount++;
  if(HTcount*10>HTmask*7){ memset(HT,0,(size_t)(HTmask+1)*sizeof(Key)); HTcount=0; c_flush++; } return 1; }

/* ---- set of primitive quadruples already written from the current row (rs10) ---- */
typedef struct { ll y[4]; ll A, d; } PKey;               /* the quadruple divided by its gcd, sorted, sign fixed; and the row. A>=1 marks a used slot */
static PKey *PT=NULL; static ull PTmask=0, PTcount=0; static ull c_pdup=0, c_pflush=0, c_pnew=0, c_pgrow=0;
static int PTbits=0, PBITS0=12, PBITSMAX=27;
static void pq_alloc(int bits){ PT=calloc((size_t)1<<bits,sizeof(PKey)); if(!PT){ perror("pt"); exit(23); } PTbits=bits; PTmask=((ull)1<<bits)-1; PTcount=0; }
static inline ull pq_hash(const ll*s, ll A, ll d){
  ull h=(ull)s[0]*0x9E3779B97F4A7C15ULL ^ ((ull)s[1]+0x632BE59BD9B4E019ULL)*0xD6E8FEB86659FD93ULL ^ (ull)s[2]*0xC2B2AE3D27D4EB4FULL ^ (ull)s[3]*0x165667B19E3779F9ULL
        ^ (ull)A*0xA24BAED4963EE407ULL ^ (ull)d*0x9FB21C651E98DF25ULL; h^=h>>29; return h; }
/* at the start of a row: forget the row before; a table that has grown goes back to the starting size */
static void pq_reset(void){ if(!PT) return; if(PTbits!=PBITS0){ free(PT); pq_alloc(PBITS0); } else if(PTcount){ memset(PT,0,(size_t)(PTmask+1)*sizeof(PKey)); PTcount=0; } }
/* 70% full: double the table and move every key; at the largest size allowed, empty it instead (repeats may then be written again) */
static void pq_full(void){
  if(PTbits<PBITSMAX){ PKey*old=PT; ull om=PTmask; pq_alloc(PTbits+1);
    for(ull i=0;i<=om;i++) if(old[i].A){ ull j=pq_hash(old[i].y,old[i].A,old[i].d)&PTmask; while(PT[j].A!=0) j=(j+1)&PTmask; PT[j]=old[i]; PTcount++; }
    free(old); c_pgrow++; }
  else { memset(PT,0,(size_t)(PTmask+1)*sizeof(PKey)); PTcount=0; c_pflush++; } }
static ll gcd4(const i128*Y){ ull g=0; for(int i=0;i<4;i++){ ull v=(ull)(Y[i]<0?-Y[i]:Y[i]); while(v){ ull t=g%v; g=v; v=t; } } return (ll)g; }
/* returns 1 if (primitive quadruple, row) is already in the set; otherwise stores it and returns 0.  yp receives the primitive quadruple in the order of Y */
static int pq_seen(const i128*Y, ll A, ll d, i128*yp){
  ll g=gcd4(Y); if(g<1) g=1; ll s[4]; for(int i=0;i<4;i++){ yp[i]=Y[i]/g; s[i]=(ll)yp[i]; }
  for(int i=1;i<4;i++){ ll v=s[i]; int k=i-1; while(k>=0&&s[k]>v){ s[k+1]=s[k]; k--; } s[k+1]=v; }          /* ascending */
  ll m[4]={-s[3],-s[2],-s[1],-s[0]}; int neg=0; for(int i=0;i<4;i++){ if(m[i]<s[i]){ neg=1; break; } if(m[i]>s[i]) break; }
  if(neg) for(int i=0;i<4;i++) s[i]=m[i];                                                               /* the smaller of the tuple and its negative */
  ull i=pq_hash(s,A,d)&PTmask; while(PT[i].A!=0){ if(PT[i].A==A&&PT[i].d==d&&PT[i].y[0]==s[0]&&PT[i].y[1]==s[1]&&PT[i].y[2]==s[2]&&PT[i].y[3]==s[3]) return 1; i=(i+1)&PTmask; }
  PT[i].A=A; PT[i].d=d; for(int k=0;k<4;k++) PT[i].y[k]=s[k]; PTcount++; c_pnew++;
  if(PTcount*10>PTmask*7) pq_full();
  return 0; }

/* ---- lattices ---- */
static void egcd(i128 a, i128 b, i128 *g, i128 *s, i128 *t){ i128 s0=1,t0=0,s1=0,t1=1; while(b!=0){ i128 q=a/b, r=a-q*b; a=b; b=r; i128 s2=s0-q*s1; s0=s1; s1=s2; i128 t2=t0-q*t1; t0=t1; t1=t2; } if(a<0){a=-a;s0=-s0;t0=-t0;} *g=a; *s=s0; *t=t0; }
static inline i128 mod128(i128 a, i128 m){ i128 r=a%m; if(r<0) r+=m; return r; }
typedef struct { ld a,b,c; } Form;                       /* a x^2 + b x y + c y^2, positive definite */
static inline ld ldc(i128 x){ ll v=(ll)x; return (i128)v==x? (ld)v : (ld)x; }          /* rs17: same value as (ld)x */
static inline ld fval(const Form*f,i128 x,i128 y){ ld X=ldc(x),Y=ldc(y); return f->a*X*X+f->b*X*Y+f->c*Y*Y; }
static inline ld fdot2(const Form*f,const i128*u,const i128*v){ ld x1=ldc(u[0]),y1=ldc(u[1]),x2=ldc(v[0]),y2=ldc(v[1]); return 2*f->a*x1*x2+f->b*(x1*y2+x2*y1)+2*f->c*y1*y2; }
static int NOSUM;
static ull PARTK=0, PARTP=0;      /* rs18: only lattice rows j = PARTP (mod PARTK), when PARTK > 0 */
/* rs14: the same steps with decisions in double precision, while all four coordinates fit in 62 bits; exact integer updates */
static void lat_prereduce(i128 *g1, i128 *g2, const Form*f){
  const i128 LIM=(i128)1<<62;
  if(!(g1[0]<LIM&&g1[0]>-LIM&&g1[1]<LIM&&g1[1]>-LIM&&g2[0]<LIM&&g2[0]>-LIM&&g2[1]<LIM&&g2[1]>-LIM)) return;
  double a=(double)f->a, b=(double)f->b, c=(double)f->c;
  ll X1=(ll)g1[0], Y1=(ll)g1[1], X2=(ll)g2[0], Y2=(ll)g2[1];
  double x1=(double)X1, y1=(double)Y1, x2=(double)X2, y2=(double)Y2;
  for(int it=0; it<300; it++){
    double n1=a*x1*x1+b*x1*y1+c*y1*y1, n2=a*x2*x2+b*x2*y2+c*y2*y2;
    if(n2<n1){ ll t=X1; X1=X2; X2=t; t=Y1; Y1=Y2; Y2=t; double u=x1; x1=x2; x2=u; u=y1; y1=y2; y2=u; u=n1; n1=n2; n2=u; }
    if(!(n1>0)) break;
    double mu=nearbyint((2*a*x1*x2+b*(x1*y2+x2*y1)+2*c*y1*y2)/(2*n1));
    if(mu==0 || !(fabs(mu)<4e18)) break;
    ll q=(ll)mu; i128 H0=(i128)X2-(i128)q*X1, H1=(i128)Y2-(i128)q*Y1;
    if(!(H0<LIM&&H0>-LIM&&H1<LIM&&H1>-LIM)) break;
    double h0=(double)(ll)H0, h1=(double)(ll)H1;
    if(!(a*h0*h0+b*h0*h1+c*h1*h1<n2)) break;
    X2=(ll)H0; Y2=(ll)H1; x2=h0; y2=h1;
  }
  g1[0]=X1; g1[1]=Y1; g2[0]=X2; g2[1]=Y2;
}
/* Lagrange-Gauss reduction of the basis (g1,g2) for the form f: decisions in long double, exact integer updates */
static void lat_reduce(i128 *g1, i128 *g2, const Form*f){
  if(!NOSUM) lat_prereduce(g1,g2,f);
  for(int it=0; it<200000; it++){
    ld n1=fval(f,g1[0],g1[1]), n2=fval(f,g2[0],g2[1]);
    if(n2<n1){ i128 t0=g1[0],t1=g1[1]; g1[0]=g2[0]; g1[1]=g2[1]; g2[0]=t0; g2[1]=t1; ld t=n1; n1=n2; n2=t; }
    if(!(n1>0)){ fprintf(stderr,"lat_reduce: zero vector\n"); exit(3); }
    ld mu=roundl(fdot2(f,g1,g2)/(2*n1));
    if(mu==0) return;
    i128 q=(i128)mu; i128 h0=g2[0]-q*g1[0], h1=g2[1]-q*g1[1];
    if(!(fval(f,h0,h1)<n2)) return;
    g2[0]=h0; g2[1]=h1;
  }
  fprintf(stderr,"lat_reduce: no convergence\n"); exit(3);
}
/* basis of { z : M z == 0 (mod m) }, entries at most 2 m^2 in absolute value */
static void lat_basis(i128 M11,i128 M12,i128 M21,i128 M22,i128 m,i128 *g1,i128 *g2){
  if(m==1){ g1[0]=1;g1[1]=0;g2[0]=0;g2[1]=1; return; }
  i128 a11=mod128(M11,m),a12=mod128(M12,m),a21=mod128(M21,m),a22=mod128(M22,m);
  if(a11==0&&a12==0){ i128 t=a11;a11=a21;a21=t; t=a12;a12=a22;a22=t; }
  if(a11==0&&a12==0){ g1[0]=1;g1[1]=0;g2[0]=0;g2[1]=1; return; }
  i128 g,s,t; egcd(a11,a12,&g,&s,&t);
  i128 c1=a12/g, c2=a11/g;
  i128 x=mod128(a21*s+a22*t,m), y=mod128(a22*c2-a21*c1,m);
  i128 m1=m/gcd128(g,m);
  i128 g2v=(y==0)? m : gcd128(y,m);
  i128 xm=mod128(x*m1,g2v);
  i128 gg=(xm==0)? g2v : gcd128(g2v,xm);
  i128 t0=g2v/gg, Hq=m/g2v, f20=0;
  i128 mt=m1*t0;                                         /* divides m */
  if(Hq>1){ i128 Wv=(x*mt)/g2v; i128 yq=mod128(y/g2v,Hq); i128 gi,si,ti; egcd(yq,Hq,&gi,&si,&ti);
    if(gi!=1){ fprintf(stderr,"lat_basis: inverse failed\n"); exit(7); }
    f20=mod128(-(mod128(Wv,Hq)*mod128(si,Hq)),Hq); }
  g1[0]=s*mt-c1*f20; g1[1]=t*mt+c2*f20;
  g2[0]=-c1*Hq;      g2[1]=c2*Hq;
}

typedef struct { ll A,B; i128 L11,L12,L21,L22,det; u128 H,K,D; ll ax,ay,bx,by; int eps; i128 eg1[2],eg2[2],cg1[2],cg2[2]; i128 qa,qb,qc; int small; ll se1[2],se2[2],sc1[2],sc2[2]; } Ctx;
static const int PI_[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};

/* a pair of ways is written only from its smallest row: least product, then least A, then least d */
static int is_canon(ll A, ll d, ll s1, ll t1, ll s2, ll t2){
  ll x1=(s1+t1)/2, y1=(s1-t1)/2, x2=(s2+t2)/2, y2=(s2-t2)/2;
  ll P[3]={s1, x1-x2, x1-y2}, Q[3]={-s2, y1-y2, y1-x2};
  u128 bp=0; ll ba=0, bd=0; int have=0;
  for(int m=0;m<3;m++){ ll p=P[m]<0?-P[m]:P[m], q=Q[m]<0?-Q[m]:Q[m]; if(p==0||q==0) continue; ll g=gcdll(p,q); ll a=(p<q?p:q)/g, b=(p<q?q:p)/g; u128 pr=(u128)a*(u128)(b-a);
    if(!have || pr<bp || (pr==bp && (a<ba || (a==ba && b-a<bd)))){ have=1; bp=pr; ba=a; bd=b-a; } }
  return have && ba==A && bd==d;
}
/* rs15: exact tests that cannot overflow.  Coordinates are at most CMAX < 2^62 in absolute value here.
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
static void emit(Ctx*c, i128 e1, i128 e2, i128 c1, i128 c2){
  i128 t1x=c->bx*c1-c->by*c2, t1y=c->bx*c2+c->by*c1-c->by*c2;
  i128 alx=t1x*e1-t1y*e2,   aly=t1x*e2+t1y*e1-t1y*e2;
  i128 f1=e1-e2, f2=-e2;
  i128 t2x=c->ax*c1-c->ay*c2, t2y=c->ax*c2+c->ay*c1-c->ay*c2;
  i128 bex=t2x*f1-t2y*f2,   bey=t2x*f2+t2y*f1-t2y*f2;
  if(c->eps<0){ bex=-bex; bey=-bey; }
  i128 Y[4]={alx-aly, alx, bex-bey, bex};
#ifdef CHECKID
  { i128 qu=c->qa*e1*e1+c->qb*e1*e2+c->qc*e2*e2; i128 u=Y[0]-Y[1]; if(u<0)u=-u;
    i128 ne=e1*e1-e1*e2+e2*e2, ncc=c1*c1-c1*c2+c2*c2;
    if(qu<=0 || u*(i128)c->H!=qu || 3*(i128)c->B*qu!=(i128)c->H*(i128)c->H*ncc+(i128)c->D*ne){ fprintf(stderr,"emit: form identity failed A=%lld B=%lld\n",c->A,c->B); exit(14); } }
#endif
  i128 mx=0; for(int i=0;i<4;i++){ i128 v=Y[i]<0?-Y[i]:Y[i]; if(v>mx) mx=v; }
  if(mx>CMAX) return;
  i128 p=Y[0]+Y[1], r=Y[2]+Y[3];
  if(p==0) return;
  if(p*c->B+r*c->A!=0 || !cubes_zero(Y)){ fprintf(stderr,"emit: identity failed A=%lld B=%lld\n",c->A,c->B); exit(4); }
  c_quad++;
  i128 n0[3], nmin=0; int ok[3];
  for(int m=0;m<3;m++){ i128 v=0; ok[m]=pair_cubes(Y[PI_[m][0]],Y[PI_[m][1]],&v); n0[m]=v; i128 av=v<0?-v:v; if(ok[m]&&av>0&&(nmin==0||av<nmin)) nmin=av; }
  if(nmin==0) return;
  if(PT){ i128 yp[4]; if(pq_seen(Y, c->A, c->B - c->A, yp)){ c_pdup++; return; }
    for(int i=0;i<4;i++) Y[i]=yp[i]; mx=0; for(int i=0;i<4;i++){ i128 v=Y[i]<0?-Y[i]:Y[i]; if(v>mx) mx=v; }             /* go on with the primitive quadruple */
    nmin=0; for(int m=0;m<3;m++){ i128 v=0; ok[m]=pair_cubes(Y[PI_[m][0]],Y[PI_[m][1]],&v); n0[m]=v; i128 av=v<0?-v:v; if(ok[m]&&av>0&&(nmin==0||av<nmin)) nmin=av; }
    if(nmin==0) return; }
  /* rs15: jm[m] = the largest j with |n0[m]| j^3 <= N, found once, so the loop multiplies only when the product fits */
  ll jm[3], jtop=0;
  for(int m=0;m<3;m++){ jm[m]=0; i128 av_=n0[m]<0?-n0[m]:n0[m]; if(!ok[m]||av_==0||av_>NLIM) continue;
    i128 q=NLIM/av_; ll r_=(ll)cbrtl((ld)q); while((i128)(r_+1)*(r_+1)*(r_+1)<=q) r_++; while((i128)r_*r_*r_>q) r_--; jm[m]=r_; if(r_>jtop) jtop=r_; }
  for(ll j=1;;j++){
    if((i128)j*mx>CMAX) break;
    if(j>jtop) break;
    i128 j3=(i128)j*j*j;
    for(int m=0;m<3;m++){
      i128 v=n0[m]; if(j>jm[m]) continue; i128 n=(v<0?-v:v)*j3;
      int sg=v>0?1:-1;
      i128 w1a=sg*Y[PI_[m][0]]*j, w1b=sg*Y[PI_[m][1]]*j, w2a=-sg*Y[PI_[m][2]]*j, w2b=-sg*Y[PI_[m][3]]*j;
      ll s1=(ll)(w1a+w1b), t1=(ll)(w1a>w1b?w1a-w1b:w1b-w1a), s2=(ll)(w2a+w2b), t2=(ll)(w2a>w2b?w2a-w2b:w2b-w2a);
      if(s1==s2) continue;
      if(s1<s2){ ll q=s1;s1=s2;s2=q; q=t1;t1=t2;t2=q; }
      if(s2<=0 || s1>DMAXL || (i128)s1*((i128)s1*s1+3*(i128)t1*t1)!=4*n || (i128)s2*((i128)s2*s2+3*(i128)t2*t2)!=4*n){ fprintf(stderr,"emit: bad record\n"); exit(8); }
      c_cand++;
      if(canon && !is_canon(c->A, c->B - c->A, s1, t1, s2, t2)){ c_noncanon++; continue; }
      if(ht_insert(n,s1,s2)){ c_rec++; if(binmode){ struct { ull lo, hi; unsigned a, b; } rec={ (ull)n, (ull)((u128)n>>64), (unsigned)s1, (unsigned)s2 }; if(s1>0xFFFFFFFFLL||fwrite(&rec,24,1,fout)!=1){ fprintf(stderr,"record write failed\n"); exit(20); } } else { pr128(fout,n); fprintf(fout," %lld %lld %lld %lld\n",s1,t1,s2,t2); } }
    }
  }
}
static inline int fits62(i128 v){ return v<((i128)1<<62) && v>-((i128)1<<62); }
static void pt(ll i, ll j, Ctx*c){
  ll e1,e2,c1,c2;
  if(c->small){ e1=i*c->se1[0]+j*c->se2[0]; e2=i*c->se1[1]+j*c->se2[1]; c1=i*c->sc1[0]+j*c->sc2[0]; c2=i*c->sc1[1]+j*c->sc2[1]; }
  else {
    i128 x1=(i128)i*c->eg1[0]+(i128)j*c->eg2[0], x2=(i128)i*c->eg1[1]+(i128)j*c->eg2[1];
    i128 y1=(i128)i*c->cg1[0]+(i128)j*c->cg2[0], y2=(i128)i*c->cg1[1]+(i128)j*c->cg2[1];
    if(!fits62(x1)||!fits62(x2)||!fits62(y1)||!fits62(y2)){ c_big++; return; }   /* far too large for a solution */
    e1=(ll)x1; e2=(ll)x2; c1=(ll)y1; c2=(ll)y2;
  }
  /* double-precision screen.  For a true solution every integer below is smaller than 2^53 in absolute value
     (|alpha|,|beta| <= 1.2 Cmax), so the doubles are exact there; anything rejected here is not a solution. */
  double E1=(double)e1,E2=(double)e2,C1=(double)c1,C2=(double)c2;
  double bx=(double)c->bx,by=(double)c->by,ax=(double)c->ax,ay=(double)c->ay;
  double t1x=bx*C1-by*C2, t1y=bx*C2+by*C1-by*C2;
  double alx=t1x*E1-t1y*E2, aly=t1x*E2+t1y*E1-t1y*E2;
  double F1=E1-E2, F2=-E2;
  double t2x=ax*C1-ay*C2, t2y=ax*C2+ay*C1-ay*C2;
  double bex=t2x*F1-t2y*F2, bey=t2x*F2+t2y*F1-t2y*F2;
  double Y0=alx-aly, Y1=alx, Y2=bex-bey, Y3=bex;
  if(c->eps<0){ Y2=-Y2; Y3=-Y3; }
  if(fabs(Y0)>CMAXD||fabs(Y1)>CMAXD||fabs(Y2)>CMAXD||fabs(Y3)>CMAXD) return;
  double s,t,nn,nmin;
  s=fabs(Y0+Y1); t=Y0-Y1; nmin=s*(s*s+3*t*t);
  s=fabs(Y0+Y2); t=Y0-Y2; nn=s*(s*s+3*t*t); if(nn<nmin) nmin=nn;
  s=fabs(Y0+Y3); t=Y0-Y3; nn=s*(s*s+3*t*t); if(nn<nmin) nmin=nn;
  if(nmin>4*NLIMD*(1+1e-9)) return;
  c_fpass++;
  if(gcdll(e1,e2)!=1) return;
  if(gcdll(c1,c2)!=1) return;
  if(c->small) c_es++; else c_eb++;
  emit(c,(i128)e1,(i128)e2,(i128)c1,(i128)c2);
}
/* rs12: the three pair sums Y0+Y1, Y0+Y2, Y0+Y3 of the quadruple of (e, c), modulo 2^64; same formulas as emit() */
static inline void ysum_w(const Ctx*c, ull e1, ull e2, ull c1, ull c2, ull *S){
  ull bx=(ull)c->bx, by=(ull)c->by, ax=(ull)c->ax, ay=(ull)c->ay;
  ull t1x=bx*c1-by*c2, t1y=bx*c2+by*c1-by*c2;
  ull alx=t1x*e1-t1y*e2, aly=t1x*e2+t1y*e1-t1y*e2;
  ull f1=e1-e2, f2=0-e2;
  ull t2x=ax*c1-ay*c2, t2y=ax*c2+ay*c1-ay*c2;
  ull bex=t2x*f1-t2y*f2, bey=t2x*f2+t2y*f1-t2y*f2;
  if(c->eps<0){ bex=0-bex; bey=0-bey; }
  ull Y0=alx-aly, Y1=alx, Y2=bex-bey, Y3=bex;
  S[0]=Y0+Y1; S[1]=Y0+Y2; S[2]=Y0+Y3;
}
/* ---- rs17: the lattices of one system, divisor by divisor ---- */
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
/* all lattice points i*g1+j*g2 (half plane) with f <= T ; (g1,g2) reduced for f */
static void lat_enum(i128 *g1, i128 *g2, const Form*f, ld T, Ctx *ctx){
  ld G11=fval(f,g1[0],g1[1]), G22=fval(f,g2[0],g2[1]), T12=fdot2(f,g1,g2);
  ld Tm=T*(1+SLK);
  if(G11*(1-SLK)>Tm) return;                              /* shortest vector outside: nothing inside */
  ld DISC=4*G11*G22-T12*T12;
  if(!(DISC>0)){ fprintf(stderr,"lat_enum: bad discriminant\n"); exit(11); }
  if(dry){ c_exp+=3.14159265358979323846L*Tm/sqrtl(DISC); return; }
  if(4*G11*Tm/DISC>1e18L || Tm/G11>1e18L){ fprintf(stderr,"lat_enum: range too large\n"); exit(17); }
  ll jmax=(ll)floorl(sqrtl(4*G11*Tm/DISC))+1;
  ull P[3]={0,0,0},Q[3]={0,0,0},R[3]={0,0,0};       /* sum m at (i,j) = P[m] i^2 + Q[m] i j + R[m] j^2, modulo 2^64 */
  if(!NOSUM){ ull s11[3],s22[3],s12[3],s21[3];
    ull E1a=(ull)ctx->eg1[0],E1b=(ull)ctx->eg1[1],E2a=(ull)ctx->eg2[0],E2b=(ull)ctx->eg2[1],C1a=(ull)ctx->cg1[0],C1b=(ull)ctx->cg1[1],C2a=(ull)ctx->cg2[0],C2b=(ull)ctx->cg2[1];
    ysum_w(ctx,E1a,E1b,C1a,C1b,s11); ysum_w(ctx,E2a,E2b,C2a,C2b,s22); ysum_w(ctx,E1a,E1b,C2a,C2b,s12); ysum_w(ctx,E2a,E2b,C1a,C1b,s21);
    for(int m=0;m<3;m++){ P[m]=s11[m]; R[m]=s22[m]; Q[m]=s12[m]+s21[m]; } }
  int fastrow=(!NOSUM && Tm/G11<1e14L && jmax<1000000000000LL);      /* rs13: see make_rs13.py for why this is safe */
  double TmD=(double)Tm, a1D=(double)(DISC/(4*G11)), iGD=(double)(1/G11), cslD=(double)(-T12/(2*G11));
  for(ll j=0;j<=jmax;j++){
    if(PARTK && (ull)j%PARTK!=PARTP) continue;
    ll ilo, ihi;
    if(fastrow){ double jd=(double)j, remd=TmD-jd*jd*a1D; if(remd<0) remd=0; double cend=jd*cslD, hwd=sqrt(remd*iGD)+2; ilo=(ll)floor(cend-hwd); ihi=(ll)ceil(cend+hwd); }
    else { ld rem=Tm-(ld)j*(ld)j*DISC/(4*G11); if(rem<0) rem=0; ld cen=-(ld)j*T12/(2*G11), hw=sqrtl(rem/G11)+1; ilo=(ll)ceill(cen-hw); ihi=(ll)floorl(cen+hw); }
    if(j==0&&ilo<1) ilo=1;
    if(ihi<ilo) continue;
    if(NOSUM){
      for(ll i=ilo;i<=ihi;i++){
        ld q=G11*(ld)i*(ld)i+T12*(ld)i*(ld)j+G22*(ld)j*(ld)j;
        if(q>Tm) continue;
        c_pts++; c_sum++; pt(i,j,ctx);
      }
    } else {
      ull ui=(ull)ilo, uj=(ull)j, s0,s1,s2,d0,d1,d2;
      s0=P[0]*ui*ui+Q[0]*ui*uj+R[0]*uj*uj; d0=P[0]*(2*ui+1)+Q[0]*uj;
      s1=P[1]*ui*ui+Q[1]*ui*uj+R[1]*uj*uj; d1=P[1]*(2*ui+1)+Q[1]*uj;
      s2=P[2]*ui*ui+Q[2]*ui*uj+R[2]*uj*uj; d2=P[2]*(2*ui+1)+Q[2]*uj;
      ull e0=2*P[0], e1=2*P[1], e2=2*P[2];
      for(ll i=ilo;i<=ihi;i++){
        if(s0+DSUM<=DSUM2 || s1+DSUM<=DSUM2 || s2+DSUM<=DSUM2){
          ld q=G11*(ld)i*(ld)i+T12*(ld)i*(ld)j+G22*(ld)j*(ld)j;
          if(q<=Tm){ c_sum++; pt(i,j,ctx); }
        }
        s0+=d0; d0+=e0; s1+=d1; d1+=e1; s2+=d2; d2+=e2;
      }
      c_pts+=(ull)(ihi-ilo+1);
    }
  }
}

#define MAXEL 8192
/* rs15: the elements x + y w of norm n with 0 <= y < x, one for each class up to units, in increasing (x, y).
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
static ll eax[MAXEL],eay[MAXEL],ebx[MAXEL],eby[MAXEL];
static int rowsmode=0;

static void process_row(ll A, ll B){
  pq_reset();
  /* rs15: the two forms have condition number at most 1.34 B/(B-A) + 1.  Long double keeps 64 bits, so the region tests
     carry a relative error of a few 1e-18 times that number.  The slack is more than twenty times that, and never below 1e-6. */
  { ld cond=1.34L*(ld)B/(ld)(B-A)+1; SLK=4e-17L*cond; if(SLK<1e-6L) SLK=1e-6L; if(SLK>1e-3L){ fprintf(stderr,"row too ill-conditioned\n"); exit(26); } }
  double t0=now();
  static ll lastA=-1; static int lastna=0;
  if(A!=lastA){ lastna=elems(A,eax,eay,MAXEL); lastA=A; }
  int na=lastna; if(!na) return;
  int nb=elems(B,ebx,eby,MAXEL); if(!nb) return;
  c_live++;
  ll d=B-A; u128 pf[128]; int np=0;
  pf[np++]=3;
  { ll x=d; if(spf && d<=NB){ while(x>1){ int p=spf[x]; pf[np++]=p; x/=p; } }
    else { for(int i=0;i<nsmallp && (ll)smallp[i]*smallp[i]<=x;i++){ while(x%smallp[i]==0){ pf[np++]=smallp[i]; x/=smallp[i]; } } if(x>1){ if(!isprime((ull)x)){ fprintf(stderr,"d: cofactor %lld is not prime\n",x); exit(18); } pf[np++]=x; } } }
  u128 Q=(u128)A*A+(u128)A*B+(u128)B*B;
  { u128 q=Q; for(int i=0;i<nsmallp && smallp[i]<1000;i++){ ull p=smallp[i]; while(q%p==0){ pf[np++]=p; q/=p; } } if(q>1) factor128(q,pf,&np); }
  qsort(pf,np,sizeof(u128),cmpu128);
  u128 D=(u128)3*(u128)d*Q;
  gen_divs(pf,np);
  { NPR=0; for(int i=np-1;i>=0;){ int j=i; while(j>=0&&pf[j]==pf[i]) j--; if(NPR>=64){ fprintf(stderr,"too many primes\n"); exit(31); } PRM[NPR]=pf[i]; PEX[NPR]=i-j; NPR++; i=j; }
    SUF[NPR]=1; for(int i=NPR-1;i>=0;i--){ u128 v=SUF[i+1]; for(int t=0;t<PEX[i];t++) v*=PRM[i]; SUF[i]=v; }
    u128 r=(u128)sqrtl((ld)D); while(r*r>D) r--; while((r+1)*(r+1)<=D) r++; LIM_E=r; LIM_C=(r*r==D)? r-1 : r; }
  double t1=now(); t_prep+=t1-t0;
  ull pts0=c_pts, lat0=c_latE+c_latC; int nsys=0; ld exp0=c_exp;
  Ctx c; c.A=A; c.B=B; c.D=D;
  for(int ia=0; ia<na; ia++) for(int ib=0; ib<nb; ib++) for(int eps=1; eps>=-1; eps-=2){
    c.ax=eax[ia]; c.ay=eay[ia]; c.bx=ebx[ib]; c.by=eby[ib]; c.eps=eps; c_sys++; nsys++;
    i128 P1=(i128)B*c.bx, P2=(i128)B*c.by, Q1=(i128)eps*A*c.ax, Q2=(i128)eps*A*c.ay;
    i128 cP1=P1-P2, cP2=-P2, cQ1=Q1-Q2, cQ2=-Q2;
    i128 S11=cQ1+cP1, S12=-cQ2+(-cP1+cP2), S21=cQ2+cP2, S22=(cQ1-cQ2)+(-cP1);
    c.L11=S11-2*S21; c.L12=S12-2*S22; c.L21=2*S11-S21; c.L22=2*S12-S22;
    c.det=c.L11*c.L22-c.L12*c.L21;
    if((c.det<0?-c.det:c.det)!=(i128)D){ fprintf(stderr,"det mismatch A=%lld B=%lld\n",A,B); exit(10); }
    i128 cL=gcd128(gcd128(c.L11,c.L12),gcd128(c.L21,c.L22)); if(cL<1 || ((i128)D)%cL){ fprintf(stderr,"content failed\n"); exit(19); }
    /* w = eps * conj(a) * b ;  Tr(w e^2) = p e1^2 + q e1 e2 + r e2^2 */
    i128 ca1=c.ax-c.ay, ca2=-c.ay;
    i128 w1=eps*(ca1*c.bx-ca2*c.by), w2=eps*(ca1*c.by+ca2*c.bx-ca2*c.by);
    i128 fp=2*w1-w2, fq=-2*(w1+w2), fr=2*w2-w1;
    c.qa=2*(i128)B*B+(i128)A*fp; c.qb=-2*(i128)B*B+(i128)A*fq; c.qc=2*(i128)B*B+(i128)A*fr;
    Form fE={ (ld)c.qa, (ld)c.qb, (ld)c.qc };
    i128 m11=c.L22, m12=-c.L12, m21=-c.L21, m22=c.L11;
    Form fC={ (ld)(m11*m11-m11*m21+m21*m21)+(ld)D, (ld)(2*m11*m12-(m11*m22+m12*m21)+2*m21*m22)-(ld)D, (ld)(m12*m12-m12*m22+m22*m22)+(ld)D };
    if(!OLDLAT){                                            /* rs17: the walk over the divisors */
      LB rt; int ex[64]; for(int q=0;q<NPR;q++) ex[q]=0;
      i128 ME[4]={c.L11,c.L12,c.L21,c.L22}, MC[4]={m11,m12,m21,m22};
      rt.g1[0]=1; rt.g1[1]=0; rt.g2[0]=0; rt.g2[1]=1; rt.q1[0]=c.L11; rt.q1[1]=c.L21; rt.q2[0]=c.L12; rt.q2[1]=c.L22;
      red_pair(&rt,&fE); visit17(&c,0,&fE,&rt,1,cL,ME); walk17(&c,0,&fE,&rt,1,0,ex,cL,ME,SUF[0]);
      if(LIM_C>=1){ rt.g1[0]=1; rt.g1[1]=0; rt.g2[0]=0; rt.g2[1]=1; rt.q1[0]=m11; rt.q1[1]=m21; rt.q2[0]=m12; rt.q2[1]=m22;
        red_pair(&rt,&fC); visit17(&c,1,&fC,&rt,1,cL,MC); walk17(&c,1,&fC,&rt,1,0,ex,cL,MC,SUF[0]); }
      continue; }
    for(int k=0;k<ndiv;k++){
      u128 H=divs[k], K=D/H; c.H=H; c.K=K;
      i128 g1[2], g2[2];
      if(H<=K){
        c_latE++;
        lat_basis(c.L11,c.L12,c.L21,c.L22,(i128)H,g1,g2);
        lat_reduce(g1,g2,&fE);
#ifdef CHECKID
        { i128 det=g1[0]*g2[1]-g1[1]*g2[0]; if(det<0) det=-det; i128 Hi=(i128)H; i128 idx=(Hi/gcd128(cL,Hi))*(Hi/gcd128((i128)D/cL,Hi));
          if(det!=idx){ fprintf(stderr,"lattice E: index mismatch A=%lld B=%lld\n",A,B); exit(19); } c_idx++; }
#endif
        ld TE=2*CMAXL*(ld)H;
        if(fval(&fE,g1[0],g1[1])*(1-SLK)>TE*(1+SLK)){ c_empty++; continue; }
        if(dry){ lat_enum(g1,g2,&fE,TE,&c); continue; }
        i128 a1=c.L11*g1[0]+c.L12*g1[1], a2=c.L21*g1[0]+c.L22*g1[1], b1=c.L11*g2[0]+c.L12*g2[1], b2=c.L21*g2[0]+c.L22*g2[1];
        if(a1%(i128)H||a2%(i128)H||b1%(i128)H||b2%(i128)H){ fprintf(stderr,"lattice E: basis not in lattice\n"); exit(16); }
        c.eg1[0]=g1[0]; c.eg1[1]=g1[1]; c.eg2[0]=g2[0]; c.eg2[1]=g2[1];
        c.cg1[0]=a1/(i128)H; c.cg1[1]=a2/(i128)H; c.cg2[0]=b1/(i128)H; c.cg2[1]=b2/(i128)H;
        c.small=1; for(int q=0;q<2;q++){ i128 v[4]={c.eg1[q],c.eg2[q],c.cg1[q],c.cg2[q]}; for(int w=0;w<4;w++) if(!(v[w]<((i128)1<<30)&&v[w]>-((i128)1<<30))) c.small=0; }
        if(c.small) for(int q=0;q<2;q++){ c.se1[q]=(ll)c.eg1[q]; c.se2[q]=(ll)c.eg2[q]; c.sc1[q]=(ll)c.cg1[q]; c.sc2[q]=(ll)c.cg2[q]; }
        lat_enum(g1,g2,&fE,TE,&c);
      } else {
        c_latC++;
        lat_basis(m11,m12,m21,m22,(i128)K,g1,g2);
        lat_reduce(g1,g2,&fC);
#ifdef CHECKID
        { i128 det=g1[0]*g2[1]-g1[1]*g2[0]; if(det<0) det=-det; i128 Ki=(i128)K; i128 idx=(Ki/gcd128(cL,Ki))*(Ki/gcd128((i128)D/cL,Ki));
          if(det!=idx){ fprintf(stderr,"lattice C: index mismatch A=%lld B=%lld\n",A,B); exit(19); } c_idx++; }
#endif
        ld TC=6*(ld)B*CMAXL*(ld)K;
        if(fval(&fC,g1[0],g1[1])*(1-SLK)>TC*(1+SLK)){ c_empty++; continue; }
        if(dry){ lat_enum(g1,g2,&fC,TC,&c); continue; }
        i128 den=c.det/(i128)H;
        i128 a1=m11*g1[0]+m12*g1[1], a2=m21*g1[0]+m22*g1[1], b1=m11*g2[0]+m12*g2[1], b2=m21*g2[0]+m22*g2[1];
        if(a1%den||a2%den||b1%den||b2%den){ fprintf(stderr,"lattice C: basis not in lattice\n"); exit(16); }
        c.cg1[0]=g1[0]; c.cg1[1]=g1[1]; c.cg2[0]=g2[0]; c.cg2[1]=g2[1];
        c.eg1[0]=a1/den; c.eg1[1]=a2/den; c.eg2[0]=b1/den; c.eg2[1]=b2/den;
        c.small=1; for(int q=0;q<2;q++){ i128 v[4]={c.eg1[q],c.eg2[q],c.cg1[q],c.cg2[q]}; for(int w=0;w<4;w++) if(!(v[w]<((i128)1<<30)&&v[w]>-((i128)1<<30))) c.small=0; }
        if(c.small) for(int q=0;q<2;q++){ c.se1[q]=(ll)c.eg1[q]; c.se2[q]=(ll)c.eg2[q]; c.sc1[q]=(ll)c.cg1[q]; c.sc2[q]=(ll)c.cg2[q]; }
        lat_enum(g1,g2,&fC,TC,&c);
      }
    }
  }
  double t2=now(); t_lat+=t2-t1;
  if(rowsmode) printf("row %lld %lld sys %d div %d lat %llu pts %llu exp %.6Le prep %.6f lat_s %.6f\n",A,d,nsys,ndiv,(c_latE+c_latC)-lat0,c_pts-pts0,c_exp-exp0,t1-t0,t2-t1);
}

int main(int argc, char**argv){
  if(argc<7){ fprintf(stderr,"usage: rs2 scan N outfile MROW Alo Ahi hash_bits | rs2 rows N outfile MROW rowsfile hash_bits\n"); return 2; }
  rowsmode=!strcmp(argv[1],"rows")||!strcmp(argv[1],"dry"); dry=!strcmp(argv[1],"dry"); int jobmode=!strcmp(argv[1],"job"); canon=(getenv("RS_CANON")!=NULL)||jobmode;
  NLIM=parse128(argv[2]); fout=fopen(argv[3],"w"); if(!fout){perror("out");return 2;}
  { size_t L=strlen(argv[3]); binmode=(L>4 && !strcmp(argv[3]+L-4,".bin")); }
  ld Nl=(ld)NLIM;
  CMAX=(ll)floorl((1+sqrtl(4*Nl/3))/2)+2; CMAXL=(ld)CMAX; CMAXD=(double)CMAX; NLIMD=(double)NLIM;
  MROW=atoll(argv[4]); if(MROW<=0) MROW=(ll)floorl(0.808826L*powl(Nl,4.0L/9.0L))+2;
  DMAXL=(ll)floorl(cbrtl(4*Nl)); while((i128)(DMAXL+1)*(DMAXL+1)*(DMAXL+1)<=4*NLIM) DMAXL++; while((i128)DMAXL*DMAXL*DMAXL>4*NLIM) DMAXL--;
  DSUM=(ull)DMAXL; DSUM2=2*DSUM; if(getenv("RS_NOSUM")) NOSUM=1;
  if(getenv("RS_OLDLAT")) OLDLAT=1;
  { const char*e=getenv("RS_PART"); if(e){ unsigned long long p_=0,k_=0; if(sscanf(e,"%llu/%llu",&p_,&k_)!=2||k_<1||p_>=k_){ fprintf(stderr,"RS_PART must be p/k with 0 <= p < k\n"); return 2; } PARTK=k_; PARTP=p_; } }
  init17();      /* (DSUM+1)^3 > 4N by the two loops above */
  int hb=jobmode?(argc>10?atoi(argv[10]):20):(rowsmode?atoi(argv[6]):atoi(argv[7]));
  HT=calloc((size_t)1<<hb,sizeof(Key)); HTmask=((ull)1<<hb)-1; if(!HT){perror("ht");return 2;}
  { int pb=12; const char*e=getenv("RS_PBITS"); if(e) pb=atoi(e); e=getenv("RS_PMAXBITS"); if(e) PBITSMAX=atoi(e);
    if(pb>0){ if(pb>36) pb=36; PBITS0=pb; if(PBITSMAX<pb) PBITSMAX=pb; if(PBITSMAX>36) PBITSMAX=36; pq_alloc(pb); } }
  { ll SPL=(ll)floorl(sqrtl((ld)DMAXL))+2; if(SPL<10000) SPL=10000; char *sv=calloc(SPL+1,1); smallp=malloc(sizeof(int)*(SPL/2+16)); if(!sv||!smallp){perror("sieve");return 2;}
    for(ll i=2;i<=SPL;i++) if(!sv[i]){ smallp[nsmallp++]=(int)i; for(ll j=2*i;j<=SPL;j+=i) sv[j]=1; } free(sv); }
  if(jobmode){
    if(argc<11){ fprintf(stderr,"usage: rs8 job N outfile MROW bitmap Alo Ahi Dlo Dhi hash_bits\n"); return 2; }
    int fd=open(argv[5],O_RDONLY); struct stat st; if(fd<0||fstat(fd,&st)){ perror("bitmap"); return 2; }
    NORMBITS=mmap(NULL,st.st_size,PROT_READ,MAP_SHARED,fd,0); if(NORMBITS==MAP_FAILED){ perror("mmap"); return 2; } NORMMAX=(ull)st.st_size*8-1;
    { const char*e=getenv("RS_BMOFF"); if(e){ NORMOFF=strtoull(e,0,10); if(NORMOFF&7){ fprintf(stderr,"RS_BMOFF must be a multiple of 8\n"); return 2; } } }
    ll Alo=atoll(argv[6]), Ahi=atoll(argv[7]), Dlo=atoll(argv[8]), Dhi=atoll(argv[9]); if(Ahi>MROW) Ahi=MROW; if(Dlo<1) Dlo=1; if(Alo<1) Alo=1;
    fprintf(stderr,"Cmax=%lld Mrow=%lld Dmax=%lld job A in [%lld,%lld] d in [%lld,%lld]\n",CMAX,MROW,DMAXL,Alo,Ahi,Dlo,Dhi);
    for(ll A=Alo;A<=Ahi;A++){
      ll dmax=MROW/A; if(dmax>DMAXL) dmax=DMAXL; if(dmax>Dhi) dmax=Dhi;
      if(dmax>=Dlo) c_raw+=(ull)(dmax-Dlo+1);
      if(!nbit(A)) continue;
      for(ll d=Dlo; d<=dmax; d++){ if(!nbit(A+d)) continue; if(gcdll(A,d)!=1) continue; c_rows++; process_row(A,A+d); }
    }
  } else if(!rowsmode){
    ll Alo=atoll(argv[5]), Ahi=atoll(argv[6]); if(Ahi>MROW) Ahi=MROW;
    NB=MROW+1;
    spf=calloc(NB+2,sizeof(int)); for(ll i=2;i<=NB;i++) if(!spf[i]) for(ll j=i;j<=NB;j+=i) if(!spf[j]) spf[j]=(int)i;
    est=calloc(NB+3,sizeof(int));
    for(ll x=1;3*x*x<=4*NB;x++) for(ll y=0;y<x;y++){ ll n=x*x-x*y+y*y; if(n<=NB) est[n+1]++; }
    for(ll n=1;n<=NB+1;n++) est[n]+=est[n-1];
    int tot=est[NB+1]; ex=malloc(sizeof(int)*(tot+1)); ey=malloc(sizeof(int)*(tot+1)); int *fill=calloc(NB+2,sizeof(int));
    for(ll x=1;3*x*x<=4*NB;x++) for(ll y=0;y<x;y++){ ll n=x*x-x*y+y*y; if(n<=NB){ int k=est[n]+fill[n]++; ex[k]=(int)x; ey[k]=(int)y; } }
    fprintf(stderr,"Cmax=%lld Mrow=%lld Dmax=%lld A in [%lld,%lld]\n",CMAX,MROW,DMAXL,Alo,Ahi);
    for(ll A=Alo;A<=Ahi;A++){
      if(est[A+1]==est[A]) continue;
      ll dmax=MROW/A; if(dmax>DMAXL) dmax=DMAXL;
      for(ll d=1; d<=dmax; d++){
        if(gcdll(A,d)!=1) continue;
        c_rows++; process_row(A,A+d);
      }
    }
  } else {
    FILE *rf=fopen(argv[5],"r"); if(!rf){perror("rows");return 2;}
    fprintf(stderr,"Cmax=%lld Mrow=%lld Dmax=%lld rows from file\n",CMAX,MROW,DMAXL);
    ll A,d; while(fscanf(rf,"%lld %lld",&A,&d)==2){
      if(A<1||d<1||d>DMAXL||(i128)A*d>MROW||gcdll(A,d)!=1) continue;
      c_rows++; process_row(A,A+d);
    }
    fclose(rf);
  }
  if(fclose(fout)){ perror("close out"); return 21; }
  printf("rows %llu live_rows %llu systems %llu lattices_E %llu lattices_C %llu empty %llu points %llu quadruples %llu candidate_records %llu unique_records %llu screened_in %llu too_big %llu expected_points %.6Le prep_s %.2f lattice_s %.2f index_checked %llu emit_small %llu emit_big %llu cache_flushes %llu noncanonical_skipped %llu raw_pairs %llu prim_new %llu prim_repeats %llu prim_flushes %llu prim_grows %llu sum_pass %llu\n",
    c_rows,c_live,c_sys,c_latE,c_latC,c_empty,c_pts,c_quad,c_cand,c_rec,c_fpass,c_big,c_exp,t_prep,t_lat,c_idx,c_es,c_eb,c_flush,c_noncanon,c_raw,c_pnew,c_pdup,c_pflush,c_pgrow,c_sum);
  if(getenv("RS_STAT")) fprintf(stderr,"pruned_lattices %llu\n",c_pruned);
  return 0;
}
