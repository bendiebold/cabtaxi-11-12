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
static int canon=0; static ull c_noncanon=0, c_raw=0; static const unsigned char *NORMBITS=NULL; static ull NORMMAX=0;
static inline int nbit(ll i){ if((ull)i>NORMMAX){ fprintf(stderr,"bitmap too short for %lld\n",i); exit(22); } return (NORMBITS[i>>3]>>(i&7))&1; }
static double now(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec+1e-9*ts.tv_nsec; }

static ll gcdll(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
static ull gcdull(ull a, ull b){ while(b){ull t=a%b;a=b;b=t;} return a; }
static i128 gcd128(i128 a, i128 b){ if(a<0)a=-a; if(b<0)b=-b; while(b){i128 t=a%b;a=b;b=t;} return a; }
static u128 gcdu128(u128 a,u128 b){ while(b){u128 t=a%b;a=b;b=t;} return a; }
static void pr128(FILE*f, i128 v){ char buf[64]; int i=62; buf[63]=0; if(v==0){fputs("0",f);return;} int neg=v<0; if(neg)v=-v; while(v>0){ buf[i--]='0'+(int)(v%10); v/=10; } if(neg)buf[i--]='-'; fputs(buf+i+1,f); }
static i128 parse128(const char*s){ i128 v=0; while(*s>='0'&&*s<='9'){ v=v*10+(*s-'0'); s++; } return v; }

/* ---- factoring ---- */
static ull mulmod(ull a, ull b, ull m){ return (ull)((u128)a*b % m); }
static ull powmod(ull a, ull e, ull m){ ull r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static const ull MRB[12]={2,3,5,7,11,13,17,19,23,29,31,37};
static int isprime(ull n){ if(n<2) return 0;
  for(int i=0;i<12;i++){ if(n%MRB[i]==0) return n==MRB[i]; }
  ull d=n-1; int s=0; while((d&1)==0){d>>=1;s++;}
  for(int i=0;i<12;i++){ ull x=powmod(MRB[i],d,n); if(x==1||x==n-1) continue; int comp=1; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
  return 1; }
static ull rho(ull n){ if(n%2==0) return 2; for(ull c=1;;c++){ ull x=2,y=2,d=1; while(d==1){ x=(mulmod(x,x,n)+c)%n; y=(mulmod(y,y,n)+c)%n; y=(mulmod(y,y,n)+c)%n; d=gcdull(x>y?x-y:y-x,n); } if(d!=n) return d; } }
static void factor_rec(ull n, u128 *pf, int *np){ if(n==1) return; if(isprime(n)){ pf[(*np)++]=n; return; } ull d=rho(n); factor_rec(d,pf,np); factor_rec(n/d,pf,np); }
static u128 mulmod128(u128 a,u128 b,u128 m){ u128 r=0; a%=m; b%=m; while(b){ if(b&1){ r+=a; if(r>=m) r-=m; } a+=a; if(a>=m) a-=m; b>>=1; } return r; }
static u128 powmod128(u128 a,u128 e,u128 m){ u128 r=1; a%=m; while(e){ if(e&1) r=mulmod128(r,a,m); a=mulmod128(a,a,m); e>>=1; } return r; }
static int isprime128(u128 n){
  for(int i=0;i<12;i++){ if(n%MRB[i]==0) return n==MRB[i]; }
  u128 d=n-1; int s=0; while((d&1)==0){d>>=1;s++;}
  for(int i=0;i<12;i++){ u128 x=powmod128(MRB[i],d,n); if(x==1||x==n-1) continue; int comp=1; for(int r=1;r<s;r++){ x=mulmod128(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
  return 1; }
static u128 rho128(u128 n){ if((n&1)==0) return 2; for(u128 c=1;;c++){ u128 x=2,y=2,d=1; while(d==1){ x=mulmod128(x,x,n)+c; if(x>=n) x-=n; y=mulmod128(y,y,n)+c; if(y>=n) y-=n; y=mulmod128(y,y,n)+c; if(y>=n) y-=n; d=gcdu128(x>y?x-y:y-x,n); } if(d!=n) return d; } }
static void factor128(u128 n, u128 *pf, int *np){ if(n==1) return; if(n<((u128)1<<64)){ factor_rec((ull)n,pf,np); return; } if(isprime128(n)){ pf[(*np)++]=n; return; } u128 d=rho128(n); factor128(d,pf,np); factor128(n/d,pf,np); }
static int cmpu128(const void*a,const void*b){ u128 x=*(const u128*)a,y=*(const u128*)b; return x<y?-1:(x>y); }
#define MAXDIV 400000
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
static inline ld fval(const Form*f,i128 x,i128 y){ ld X=(ld)x,Y=(ld)y; return f->a*X*X+f->b*X*Y+f->c*Y*Y; }
static inline ld fdot2(const Form*f,const i128*u,const i128*v){ ld x1=(ld)u[0],y1=(ld)u[1],x2=(ld)v[0],y2=(ld)v[1]; return 2*f->a*x1*x2+f->b*(x1*y2+x2*y1)+2*f->c*y1*y2; }
static int NOSUM;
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
  if(p*c->B+r*c->A!=0 || Y[0]*Y[0]*Y[0]+Y[1]*Y[1]*Y[1]+Y[2]*Y[2]*Y[2]+Y[3]*Y[3]*Y[3]!=0){ fprintf(stderr,"emit: identity failed A=%lld B=%lld\n",c->A,c->B); exit(4); }
  c_quad++;
  i128 n0[3], nmin=0;
  for(int m=0;m<3;m++){ i128 a_=Y[PI_[m][0]], b_=Y[PI_[m][1]]; i128 v=a_*a_*a_+b_*b_*b_; n0[m]=v; i128 av=v<0?-v:v; if(av>0&&(nmin==0||av<nmin)) nmin=av; }
  if(nmin==0) return;
  if(PT){ i128 yp[4]; if(pq_seen(Y, c->A, c->B - c->A, yp)){ c_pdup++; return; }
    for(int i=0;i<4;i++) Y[i]=yp[i]; mx=0; for(int i=0;i<4;i++){ i128 v=Y[i]<0?-Y[i]:Y[i]; if(v>mx) mx=v; }             /* go on with the primitive quadruple */
    nmin=0; for(int m=0;m<3;m++){ i128 a_=Y[PI_[m][0]], b_=Y[PI_[m][1]]; i128 v=a_*a_*a_+b_*b_*b_; n0[m]=v; i128 av=v<0?-v:v; if(av>0&&(nmin==0||av<nmin)) nmin=av; } }
  for(ll j=1;;j++){
    if((i128)j*mx>CMAX) break;
    i128 j3=(i128)j*j*j; if(j3*nmin>NLIM) break;
    for(int m=0;m<3;m++){
      i128 v=n0[m]; if(v==0) continue; i128 n=(v<0?-v:v)*j3; if(n>NLIM) continue;
      int sg=v>0?1:-1;
      i128 w1a=sg*Y[PI_[m][0]]*j, w1b=sg*Y[PI_[m][1]]*j, w2a=-sg*Y[PI_[m][2]]*j, w2b=-sg*Y[PI_[m][3]]*j;
      ll s1=(ll)(w1a+w1b), t1=(ll)(w1a>w1b?w1a-w1b:w1b-w1a), s2=(ll)(w2a+w2b), t2=(ll)(w2a>w2b?w2a-w2b:w2b-w2a);
      if(s1==s2) continue;
      if(s1<s2){ ll q=s1;s1=s2;s2=q; q=t1;t1=t2;t2=q; }
      if(s2<=0 || (i128)s1*((i128)s1*s1+3*(i128)t1*t1)!=4*n || (i128)s2*((i128)s2*s2+3*(i128)t2*t2)!=4*n){ fprintf(stderr,"emit: bad record\n"); exit(8); }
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
/* all lattice points i*g1+j*g2 (half plane) with f <= T ; (g1,g2) reduced for f */
static void lat_enum(i128 *g1, i128 *g2, const Form*f, ld T, Ctx *ctx){
  ld G11=fval(f,g1[0],g1[1]), G22=fval(f,g2[0],g2[1]), T12=fdot2(f,g1,g2);
  ld Tm=T*(1+1e-6L);
  if(G11*(1-1e-6L)>Tm) return;                              /* shortest vector outside: nothing inside */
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

static int elems(ll n, ll *xs, ll *ys, int cap){
  int k=0;
  if(est && n<=NB){ for(int i=est[n]; i<est[n+1]; i++){ if(k>=cap){ fprintf(stderr,"elems: too many\n"); exit(15);} xs[k]=ex[i]; ys[k]=ey[i]; k++; } return k; }
  ll x0=(ll)floorl(sqrtl((ld)n)); while(x0*x0<n) x0++; while(x0>1&&(x0-1)*(x0-1)>=n) x0--;
  for(ll x=x0; 3*x*x<=4*n; x++){ ll t=4*n-3*x*x; ll z=(ll)floorl(sqrtl((ld)t)); while(z*z>t) z--; while((z+1)*(z+1)<=t) z++;
    if(z*z!=t || ((x-z)&1)) continue;
    if(k+2>cap){ fprintf(stderr,"elems: too many\n"); exit(15);}
    xs[k]=x; ys[k]=(x-z)/2; k++;
    if(z>0 && z<x){ xs[k]=x; ys[k]=(x+z)/2; k++; } }
  return k;
}
#define MAXEL 8192
static ll eax[MAXEL],eay[MAXEL],ebx[MAXEL],eby[MAXEL];
static int rowsmode=0;

static void process_row(ll A, ll B){
  pq_reset();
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
        if(fval(&fE,g1[0],g1[1])*(1-1e-6L)>TE*(1+1e-6L)){ c_empty++; continue; }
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
        if(fval(&fC,g1[0],g1[1])*(1-1e-6L)>TC*(1+1e-6L)){ c_empty++; continue; }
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
  DSUM=(ull)DMAXL; DSUM2=2*DSUM; if(getenv("RS_NOSUM")) NOSUM=1;      /* (DSUM+1)^3 > 4N by the two loops above */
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
  return 0;
}
