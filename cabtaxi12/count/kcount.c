// kcount.c : stage B of the count.  Merge sorted files of 24-byte pair records (all with n in one range), group the records
// by n, and for every number that matters count its ways exactly.
//   usage: kcount THR WMIN OUTPREFIX LISTFILE
//     LISTFILE  one input file per line, each strictly increasing in (n, s1, s2), no record with n = 0 (the files ksplit writes).
//     For each number n:  pairs = its records (repeats dropped), seen = the distinct sums in them,
//                         tau = cover number of the graph (vertices: seen sums, edges: pairs) = seen - (largest set with no pair).
//     A candidate is a number with tau >= THR.  Its ways are counted exactly: n is factored (the seen sums are divisors of n, so
//     their primes come out first) and every divisor s of n with s^3 <= 4n is tested: s is the sum of a way exactly when
//     (4n/s - s^2)/3 is a square.  A prime cofactor is proved prime by 13 Miller-Rabin bases, valid below 3.3e24; a cofactor
//     at or above that bound is not accepted: the number is written to OUTPREFIX.big.txt and counted as unresolved.
//     The divisors are built from the primes together with their cofactors n/s (no division), and w = 4n/s - s^2 goes to the
//     exact test (w divisible by 3, w/3 a square by integer square root) only if it passes two quick necessary conditions:
//     w mod 64 and w mod 45045 must be residues of 3t^2.  The quick conditions can only skip numbers that are not 3t^2.
//   writes  OUTPREFIX.top.txt   "n ways tau seen pairs s t s t ..." for every candidate with ways >= WMIN (all its ways)
//           OUTPREFIX.big.txt   candidates left unresolved (see above), "n seen pairs tau s ..."
//   prints  "input K records n sum1 s1 sum2 s2 xor x" per input, then totals and histograms (see the end of main).
// The digest lines are order-free sums over all candidates of a mix of (n, ways): two programs that agree on them agree on
// the way count of every candidate.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long ull;
typedef struct { uint64_t lo, hi; uint32_t s1, s2; } Rec;
static inline int cmp(const Rec*x,const Rec*y){
  if(x->hi!=y->hi) return x->hi<y->hi?-1:1;
  if(x->lo!=y->lo) return x->lo<y->lo?-1:1;
  if(x->s1!=y->s1) return x->s1<y->s1?-1:1;
  if(x->s2!=y->s2) return x->s2<y->s2?-1:1;
  return 0; }
static inline uint64_t mix(uint64_t x){ x^=x>>30; x*=0xBF58476D1CE4E5B9ULL; x^=x>>27; x*=0x94D049BB133111EBULL; x^=x>>31; return x; }
/* ---------- merge ---------- */
static size_t BUF=4096;                                 /* records read at a time from one input; set in main from the number of inputs */
typedef struct { FILE*f; Rec*buf; size_t n, pos; Rec last; int have_last; unsigned long long cnt; uint64_t s1, s2, x; } In;
static char **names; static In*ins; static int *heap, hn;
static int fill(In*s){ s->n=fread(s->buf,sizeof(Rec),BUF,s->f); s->pos=0; if(ferror(s->f)){ fprintf(stderr,"read error\n"); exit(3); } return s->n>0; }
static inline const Rec* top(int k){ return &ins[k].buf[ins[k].pos]; }
static void sift(int i){ for(;;){ int l=2*i+1, r=l+1, m=i; if(l<hn && cmp(top(heap[l]),top(heap[m]))<0) m=l; if(r<hn && cmp(top(heap[r]),top(heap[m]))<0) m=r; if(m==i) return; int t=heap[i]; heap[i]=heap[m]; heap[m]=t; i=m; } }
/* ---------- arithmetic ---------- */
static u128 isqrt128(u128 v){ if(v==0) return 0; u128 r=(u128)sqrtl((long double)v); while(r*r>v) r--; while((r+1)*(r+1)<=v) r++; return r; }
static u128 icbrt128(u128 v){ if(v==0) return 0; u128 r=(u128)cbrtl((long double)v); while(r*r*r>v) r--; while((r+1)*(r+1)*(r+1)<=v) r++; return r; }
static int is_way(u128 n, ull s){ if(s==0||n%s) return 0; u128 m=n/s, ss=(u128)s*s; if(4*m<ss) return 0; u128 w=4*m-ss; if(w%3) return 0; w/=3; u128 t=isqrt128(w); return t*t==w; }
static void pr128(FILE*f,u128 v){ char b[48]; int i=47; b[47]=0; if(!v){fputs("0",f);return;} while(v){ b[--i]='0'+(int)(v%10); v/=10; } fputs(b+i,f); }
static ull mulmod(ull a, ull b, ull m){ return (ull)((u128)a*b % m); }
static ull powmod(ull a, ull e, ull m){ ull r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static const ull MRB[12]={2,3,5,7,11,13,17,19,23,29,31,37};              /* 12 bases: proven for every 64-bit number */
static ull gcdull(ull a, ull b){ while(b){ull t=a%b;a=b;b=t;} return a; }
static u128 gcdu128(u128 a,u128 b){ while(b){u128 t=a%b;a=b;b=t;} return a; }
static int isprime64(ull n){ if(n<2) return 0;
  for(int i=0;i<12;i++){ if(n%MRB[i]==0) return n==MRB[i]; }
  ull d=n-1; int s=0; while((d&1)==0){d>>=1;s++;}
  for(int i=0;i<12;i++){ ull x=powmod(MRB[i],d,n); if(x==1||x==n-1) continue; int comp=1; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
  return 1; }
/* Pollard rho, Brent's form, gcd taken once per 128 steps.  Whatever it returns is checked by the caller's product test. */
static inline ull step64(ull y, ull c, ull n){ ull t=mulmod(y,y,n); return t>=n-c ? t-(n-c) : t+c; }
static ull rho64(ull n){ if(n%2==0) return 2;
  for(ull c=1;;c++){ ull y=2,x=2,q=1,g=1,ys=2,r=1;
    do{ x=y; for(ull i=0;i<r;i++) y=step64(y,c,n);
      ull k=0;
      do{ ys=y; ull lim=r-k<128?r-k:128;
        for(ull i=0;i<lim;i++){ y=step64(y,c,n); q=mulmod(q,x>y?x-y:y-x,n); }
        g=gcdull(q,n); k+=lim; } while(k<r && g==1);
      r*=2; } while(g==1);
    if(g==n){ do{ ys=step64(ys,c,n); g=gcdull(x>ys?x-ys:ys-x,n); } while(g==1); }
    if(g!=n) return g; } }
static ull c_rho64;
static void factor64(ull n, u128 *pf, int *np){ if(n==1) return; if(isprime64(n)){ pf[(*np)++]=n; return; } c_rho64++; ull d=rho64(n); if(d<=1||d>=n||n%d){ fprintf(stderr,"rho returned no divisor\n"); exit(4); } factor64(d,pf,np); factor64(n/d,pf,np); }
/* a*b mod m for a, b < m < 2^95, by three 32-bit pieces of b: every product and sum stays below 2^128 */
static u128 mulmod96(u128 a,u128 b,u128 m){ u128 r=(a*(u128)(uint32_t)(b>>64))%m; r=((r<<32)+ (a*(u128)(uint32_t)(b>>32))%m)%m; r=((r<<32)+ (a*(u128)(uint32_t)b)%m)%m; return r; }
static u128 powmod96(u128 a,u128 e,u128 m){ u128 r=1; a%=m; while(e){ if(e&1) r=mulmod96(r,a,m); a=mulmod96(a,a,m); e>>=1; } return r; }
static const ull MRB13[13]={2,3,5,7,11,13,17,19,23,29,31,37,41};            /* 13 bases: proven below 3.3e24 */
#define PROVEN_BELOW (((u128)33)<<76)                                        /* 33*2^76 = 2.49e24 < 3.3e24 */
static int isprime96(u128 n){
  for(int i=0;i<13;i++){ if(n%MRB13[i]==0) return n==MRB13[i]; }
  u128 d=n-1; int s=0; while((d&1)==0){d>>=1;s++;}
  for(int i=0;i<13;i++){ u128 x=powmod96(MRB13[i],d,n); if(x==1||x==n-1) continue; int comp=1; for(int r=1;r<s;r++){ x=mulmod96(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
  return 1; }
static inline u128 step96(u128 y, u128 c, u128 n){ u128 t=mulmod96(y,y,n)+c; return t>=n ? t-n : t; }
static u128 rho96(u128 n){ if((n&1)==0) return 2;
  for(u128 c=1;;c++){ u128 y=2,x=2,q=1,g=1,ys=2; ull r=1;
    do{ x=y; for(ull i=0;i<r;i++) y=step96(y,c,n);
      ull k=0;
      do{ ys=y; ull lim=r-k<128?r-k:128;
        for(ull i=0;i<lim;i++){ y=step96(y,c,n); q=mulmod96(q,x>y?x-y:y-x,n); }
        g=gcdu128(q,n); k+=lim; } while(k<r && g==1);
      r*=2; } while(g==1);
    if(g==n){ do{ ys=step96(ys,c,n); g=gcdu128(x>ys?x-ys:ys-x,n); } while(g==1); }
    if(g!=n) return g; } }
static ull c_rho96=0, c_prime96=0;
/* returns 0 when a cofactor at or above the proven bound would have to be judged */
static int factor96(u128 n, u128 *pf, int *np){ if(n==1) return 1; if(n<((u128)1<<64)){ factor64((ull)n,pf,np); return 1; }
  if(n>=((u128)1<<95)) return 0;                                             /* mulmod96 is safe below 2^95 */
  if(isprime96(n)){ if(n>=PROVEN_BELOW) return 0; c_prime96++; pf[(*np)++]=n; return 1; }
  c_rho96++; u128 d=rho96(n); if(d<=1||d>=n||n%d){ fprintf(stderr,"rho returned no divisor\n"); exit(4); } return factor96(d,pf,np) && factor96(n/d,pf,np); }
static int cmpu128(const void*a,const void*b){ u128 x=*(const u128*)a,y=*(const u128*)b; return x<y?-1:(x>y); }
static int sp[400], nsp=0;
#define MAXD (1<<21)
static u128 divs[MAXD], cof[MAXD]; static u128 ws[4096], wt[4096];
/* quick necessary conditions for w = 3 t^2 */
#define QM 45045u                                                           /* 9 * 5 * 7 * 11 * 13 */
static unsigned char okq[QM]; static uint64_t ok64=0; static unsigned qc64=0; static int q_ready=0;
static void q_init(void){
  for(unsigned t=0;t<64;t++) ok64|=1ULL<<((3u*t*t)&63u);
  for(unsigned t=0;t<QM;t++) okq[(unsigned)((3ULL*t*t)%QM)]=1;
  qc64=(unsigned)((((u128)1)<<64)%QM); q_ready=1; }
static inline int maybe3sq(u128 w){
  if(!((ok64>>((unsigned)w&63u))&1)) return 0;
  unsigned r=(unsigned)((((uint64_t)(w>>64)%QM)*(uint64_t)qc64 + (uint64_t)w%QM)%QM);
  return okq[r]; }
/* exact ways of n, given known divisors vs[0..nv-1]; returns the count (ways in ws, wt, by increasing s), or -1 when unresolved */
static int ways(u128 n, const unsigned *vs, int nv){
  u128 pf[200]; int np=0; u128 q=n;
  if(!q_ready) q_init();
  for(int a=0;a<nv;a++){ u128 sf[80]; int nsf=0; ull r=vs[a]; for(int i=0;i<nsp;i++){ while(r%sp[i]==0){ sf[nsf++]=sp[i]; r/=sp[i]; } } if(r>1) factor64(r,sf,&nsf);
    for(int i=0;i<nsf;i++){ while(q%sf[i]==0){ pf[np++]=sf[i]; q/=sf[i]; } } }
  for(int i=0;i<nsp;i++){ while(q%sp[i]==0){ pf[np++]=sp[i]; q/=sp[i]; } }
  if(q>1 && !factor96(q,pf,&np)) return -1;
  qsort(pf,np,sizeof(u128),cmpu128);
  { u128 chk=1; for(int i=0;i<np;i++) chk*=pf[i]; if(chk!=n){ fprintf(stderr,"factoring failed\n"); exit(4); } }
  u128 smax=icbrt128(4*n);
  /* all divisors s <= smax, each with cof = n / s; the largest primes first, so the list stays short until the small primes come */
  int nd=1; divs[0]=1; cof[0]=1; int i=np;
  while(i>0){ int j=i; while(j>0&&pf[j-1]==pf[i-1]) j--; int e=i-j, cur=nd; u128 pw[130]; pw[0]=1; for(int k=1;k<=e;k++) pw[k]=pw[k-1]*pf[j];
    for(int k=1;k<=e;k++){ if(pw[k]>smax) break; for(int t=0;t<cur;t++){ u128 d=divs[t]*pw[k]; if(d<=smax){ if(nd>=MAXD){ fprintf(stderr,"too many divisors\n"); exit(5); } divs[nd]=d; cof[nd]=cof[t]*pw[e-k]; nd++; } } }
    for(int t=0;t<cur;t++) cof[t]*=pw[e];
    i=j; }
  int k=0;
  for(int a=0;a<nd;a++){ u128 s=divs[a], m=cof[a];
    if(s*m!=n){ fprintf(stderr,"cofactor failed\n"); exit(6); }               /* every divisor: its cofactor is n / s exactly */
    u128 w=4*m-s*s; if(!maybe3sq(w)) continue;
    if(w%3) continue; w/=3; u128 t=isqrt128(w); if(t*t!=w) continue; if((s+t)&1){ fprintf(stderr,"parity failed\n"); exit(6); }
    if(k>=4096){ fprintf(stderr,"too many ways\n"); exit(5); } ws[k]=s; wt[k]=t; k++; }
  for(int a=1;a<k;a++){ u128 s=ws[a], t=wt[a]; int c=a-1; while(c>=0&&ws[c]>s){ ws[c+1]=ws[c]; wt[c+1]=wt[c]; c--; } ws[c+1]=s; wt[c+1]=t; }
  return k; }
/* ---------- cover number ---------- */
static ull adjm[64];
static int mis(ull mask){ if(!mask) return 0; int v=__builtin_ctzll(mask); ull rest=mask&~(1ULL<<v);
  if(!(adjm[v]&mask)) return 1+mis(rest);
  int a=1+mis(rest&~adjm[v]), b=mis(rest); return a>b?a:b; }
#define GMAX 4096
static u128 parse128(const char*s){ u128 v=0; while(*s>='0'&&*s<='9'){ v=v*10+(*s-'0'); s++; } return v; }
int main(int argc,char**argv){
  { char sv[2001]; memset(sv,0,sizeof sv); for(int i=2;i<=2000;i++) if(!sv[i]){ sp[nsp++]=i; for(int j=2*i;j<=2000;j+=i) sv[j]=1; } }
  if(argc==2 && !strcmp(argv[1],"ways")){            /* test mode: "n [known divisors]" per line on stdin -> "n k s t s t ..." or "n unresolved" */
    char ln[2048];
    while(fgets(ln,sizeof ln,stdin)){ if(ln[0]<'0'||ln[0]>'9') continue; u128 n=parse128(ln); if(!n) continue;
      unsigned vs[64]; int nv=0; const char*c=ln; while(*c>='0'&&*c<='9') c++;
      for(;;){ while(*c==' '||*c=='\t') c++; if(*c<'0'||*c>'9') break; u128 v=parse128(c); while(*c>='0'&&*c<='9') c++; if(nv<64 && v<((u128)1<<32)) vs[nv++]=(unsigned)v; }
      int kw=ways(n,vs,nv); pr128(stdout,n); if(kw<0){ printf(" unresolved\n"); continue; }
      printf(" %d",kw); for(int a=0;a<kw;a++){ fputc(' ',stdout); pr128(stdout,ws[a]); fputc(' ',stdout); pr128(stdout,wt[a]); } fputc('\n',stdout); }
    fprintf(stderr,"rho64_calls %llu rho96_calls %llu primes_above_2_64 %llu\n",c_rho64,c_rho96,c_prime96);
    return 0; }
  if(argc!=5 || sizeof(Rec)!=24) { fprintf(stderr,"usage: kcount THR WMIN OUTPREFIX LISTFILE   |   kcount ways < numbers\n"); return 2; }
  int THR=atoi(argv[1]), WMIN=atoi(argv[2]); if(THR<1||WMIN<1||strlen(argv[3])>4000) return 2;
  char path[4200];
  snprintf(path,sizeof path,"%s.top.txt",argv[3]); FILE*ft=fopen(path,"w"); if(!ft){perror(path);return 2;}
  snprintf(path,sizeof path,"%s.big.txt",argv[3]); FILE*fb=fopen(path,"w"); if(!fb){perror(path);return 2;}
  FILE*lf=fopen(argv[4],"r"); if(!lf){ perror(argv[4]); return 2; }
  int k=0, cap=1024; names=malloc(cap*sizeof(char*)); char line[4200];
  while(fgets(line,sizeof line,lf)){ size_t L=strlen(line); while(L&&(line[L-1]=='\n'||line[L-1]=='\r')) line[--L]=0; if(!L) continue;
    if(k==cap){ cap*=2; names=realloc(names,cap*sizeof(char*)); } names[k++]=strdup(line); }
  fclose(lf);
  ins=calloc(k?k:1,sizeof(In)); heap=malloc(sizeof(int)*(k?k:1)); hn=0;
  { size_t per=((size_t)3<<30)/((size_t)(k?k:1)*sizeof(Rec)); if(per>43690) per=43690; if(per<1024) per=1024; BUF=per; }     /* about 1 MB per input, 3 GB in all at most */
  for(int i=0;i<k;i++){ ins[i].f=fopen(names[i],"rb"); if(!ins[i].f){ perror(names[i]); return 2; }
    fseek(ins[i].f,0,SEEK_END); long sz=ftell(ins[i].f); rewind(ins[i].f); if(sz%24){ fprintf(stderr,"input %s: size is not a whole number of records\n",names[i]); return 4; }
    setvbuf(ins[i].f,NULL,_IONBF,0);
    ins[i].buf=malloc(sizeof(Rec)*BUF); if(!ins[i].buf) return 5; if(fill(&ins[i])) heap[hn++]=i; }
  for(int i=hn/2-1;i>=0;i--) sift(i);
  static Rec grp[GMAX]; int gn=0; int gbig=0;
  ull nin=0, nuniq=0, rep=0, nnum=0, ncand=0, nbad=0, nbig=0, nunres=0, nclique=0, nmore=0; int maxv=0, maxw=0;
  static ull hp[66], hv[66], ht[66], hw2[66], hw3[66];
  uint64_t d1=0,d2=0,dx=0, e1=0,e2=0,ex=0;                                   /* digests: all candidates; candidates with tau >= 3 */
  uint64_t s1=0,s2=0,x=0; Rec last; int have=0;
  for(;;){
    int end=(hn==0); Rec r; int isnew=0;
    if(!end){
      int q=heap[0]; In*s=&ins[q]; r=*top(q); nin++;
      if(r.lo==0 && r.hi==0){ fprintf(stderr,"input %s holds a record with n = 0 (record %llu of the file)\n",names[q],s->cnt+1); return 7; }
      if(s->have_last && cmp(&s->last,&r)>=0){ fprintf(stderr,"input %s is not strictly increasing (record %llu of the file)\n",names[q],s->cnt+1); return 6; }
      s->last=r; s->have_last=1;
      uint64_t a=mix(r.lo^0x9E3779B97F4A7C15ULL), b=mix(r.hi+0xD1B54A32D192ED03ULL), c=mix(((uint64_t)r.s1<<32)|r.s2);
      uint64_t h1=mix(a+2*b+3*c), h2=mix(a^(b<<1)^(c>>1)^0x632BE59BD9B4E019ULL);
      s->cnt++; s->s1+=h1; s->s2+=h2; s->x^=h1;
      if(!have || cmp(&last,&r)!=0){ isnew=1; nuniq++; s1+=h1; s2+=h2; x^=h1; } else rep++;
      s->pos++; if(s->pos==s->n && !fill(s)){ heap[0]=heap[--hn]; }
      if(hn>0) sift(0);
    }
    /* close the group when the number changes or the input ends */
    if(gn>0 && (end || (isnew && (r.hi!=grp[0].hi || r.lo!=grp[0].lo)))){
      u128 nn=((u128)grp[0].hi<<64)|grp[0].lo; nnum++;
      int g=gn;
      for(int i=0;i<g;i++){ if(!(grp[i].s1>grp[i].s2 && grp[i].s2>=1 && is_way(nn,grp[i].s1) && is_way(nn,grp[i].s2))) nbad++; }
      unsigned vs[64]; int nvv=0, big=gbig;
      for(int i=0;i<g && !big;i++){ unsigned ss[2]={grp[i].s1,grp[i].s2}; for(int q2=0;q2<2;q2++){ int found=0; for(int t=0;t<nvv;t++) if(vs[t]==ss[q2]){found=1;break;} if(!found){ if(nvv==64){big=1;break;} vs[nvv++]=ss[q2]; } } }
      int tau=-1;
      if(!big){
        if(nvv>maxv) maxv=nvv;
        hp[g<64?g:64]++; hv[nvv]++;
        if(g==1) tau=1;
        else { for(int t=0;t<nvv;t++) adjm[t]=0;
          for(int i=0;i<g;i++){ int a=-1,c=-1; for(int t=0;t<nvv;t++){ if(vs[t]==grp[i].s1) a=t; if(vs[t]==grp[i].s2) c=t; } adjm[a]|=1ULL<<c; adjm[c]|=1ULL<<a; }
          int al=mis(nvv==64?~0ULL:((1ULL<<nvv)-1)); tau=nvv-al; }
        ht[tau<64?tau:64]++;
        if((ull)g==(ull)nvv*(nvv-1)/2) nclique++;
      } else nbig++;
      if(big || tau>=THR){
        ncand++;
        for(int a=0;a<nvv;a++) for(int c=a+1;c<nvv;c++) if(vs[c]<vs[a]){unsigned t=vs[a];vs[a]=vs[c];vs[c]=t;}
        int kw = big ? -1 : ways(nn,vs,nvv);
        if(kw<0){ nunres++; pr128(fb,nn); fprintf(fb," %d %d %d",big?-1:nvv,g,tau); for(int t=0;t<nvv;t++) fprintf(fb," %u",vs[t]); fputc('\n',fb); }
        else {
          /* every seen sum must be among the ways found */
          for(int t=0;t<nvv;t++){ int f=0; for(int a=0;a<kw;a++) if(ws[a]==vs[t]){f=1;break;} if(!f){ fprintf(stderr,"a seen sum is not among the ways found\n"); return 8; } }
          if(kw>maxw) maxw=kw; if(kw>nvv) nmore++;
          if(tau>=3) hw3[kw<64?kw:64]++; else hw2[kw<64?kw:64]++;
          uint64_t a=mix(grp[0].lo^0x9E3779B97F4A7C15ULL), b=mix(grp[0].hi+0xD1B54A32D192ED03ULL), c=mix((uint64_t)kw+0x51ED27ULL);
          uint64_t h1=mix(a+2*b+3*c), h2=mix(a^(b<<1)^(c>>1)^0x632BE59BD9B4E019ULL);
          d1+=h1; d2+=h2; dx^=h1; if(tau>=3){ e1+=h1; e2+=h2; ex^=h1; }
          if(kw>=WMIN){ pr128(ft,nn); fprintf(ft," %d %d %d %d",kw,tau,nvv,g); for(int a2=0;a2<kw;a2++){ fputc(' ',ft); pr128(ft,ws[a2]); fputc(' ',ft); pr128(ft,wt[a2]); } fputc('\n',ft); }
        }
      }
      gn=0; gbig=0;
    }
    if(end) break;
    if(isnew){ if(gn<GMAX) grp[gn++]=r; else gbig=1; last=r; have=1; }
  }
  if(fclose(ft)){ perror("close top"); return 2; } if(fclose(fb)){ perror("close big"); return 2; }
  for(int i=0;i<k;i++) fclose(ins[i].f);
  for(int i=0;i<k;i++) printf("input %d records %llu sum1 %llu sum2 %llu xor %llu\n",i,ins[i].cnt,(unsigned long long)ins[i].s1,(unsigned long long)ins[i].s2,(unsigned long long)ins[i].x);
  printf("records_in %llu unique_records %llu repeats %llu sum1 %llu sum2 %llu xor %llu\n",nin,nuniq,rep,(unsigned long long)s1,(unsigned long long)s2,(unsigned long long)x);
  printf("numbers %llu candidates %llu unresolved %llu bad_records %llu big_groups %llu complete_graphs %llu candidates_with_unseen_ways %llu rho64_calls %llu rho96_calls %llu primes_above_2_64 %llu\n",
         nnum,ncand,nunres,nbad,nbig,nclique,nmore,c_rho64,c_rho96,c_prime96);
  printf("max_seen_ways %d max_ways %d\n",maxv,maxw);
  printf("digest_all %llu %llu %llu\n",(unsigned long long)d1,(unsigned long long)d2,(unsigned long long)dx);
  printf("digest_tau3 %llu %llu %llu\n",(unsigned long long)e1,(unsigned long long)e2,(unsigned long long)ex);
  printf("pairs_per_number"); for(int i=1;i<=64;i++) if(hp[i]) printf(" %d:%llu",i,hp[i]); printf("\n");
  printf("seen_ways_per_number"); for(int i=1;i<=64;i++) if(hv[i]) printf(" %d:%llu",i,hv[i]); printf("\n");
  printf("cover_number"); for(int i=0;i<=64;i++) if(ht[i]) printf(" %d:%llu",i,ht[i]); printf("\n");
  printf("ways_tau2"); for(int i=0;i<=64;i++) if(hw2[i]) printf(" %d:%llu",i,hw2[i]); printf("\n");
  printf("ways_tau3"); for(int i=0;i<=64;i++) if(hw3[i]) printf(" %d:%llu",i,hw3[i]); printf("\n");
  return 0; }
