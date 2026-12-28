// pairstat.c : one pass over pair records (n, s1, s2), with counts by size, primitivity, sign, height and own row.
//
//   A record is 24 bytes: n as two 64-bit words (low, high), then s1 and s2 as 32-bit words.  It stands for two ways of n:
//   4 n = s (s^2 + 3 t^2) for s = s1 and s = s2, x = (s + t) / 2, y = (s - t) / 2, n = x^3 + y^3.
//   For every record the program rebuilds t1 and t2 exactly (and stops if a record is not a pair of ways) and then counts:
//     A k c        pairs with n in bin k and sign class c (c = how many of the two ways have a negative cube; 0 = a taxicab pair)
//     P k c        the same for primitive pairs (gcd(x1, y1, x2, y2) = 1)
//     H k c        primitive pairs whose height max(x1, x2) lies in bin k   (a pair is 8 points of the surface x1^3+x2^3+x3^3+x4^3 = 0)
//     R d r c      primitive pairs with n in decade d, by r = floor(20 log10(height^3 / n)), sign class c
//     RH b i       pairs by i = floor(200 rho), rho = (own-row product) / n^(4/9); b = 1 if n <= X0 else 0
//     PH b i       pairs by i = floor(log2(own-row product)); TH b i  pairs with own-row product <= THR[i]
//     PW i         pairs whose own row comes from pairing i (0: the sums s1, s2; 1: x1-x2, y1-y2; 2: x1-y2, y1-x2)
//   The own row of a pair: least A (B - A) over the three pairings, A : B the ratio of the two pair sums in lowest terms.
//   Bins: bin k holds the values v with edge[k] <= v < edge[k+1] (edges.txt; edge[20 m] = 10^m).
//   Per input file it prints the order-free fingerprint that the count's programs use (records, sum1, sum2, xor).
//
// usage: pairstat edges.txt X0 list.txt        (list.txt: one record file a line)      output on stdout
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long ull; typedef long long ll;
typedef struct { uint64_t lo, hi; uint32_t s1, s2; } Rec;
static inline uint64_t mix(uint64_t x){ x^=x>>30; x*=0xBF58476D1CE4E5B9ULL; x^=x>>27; x*=0x94D049BB133111EBULL; x^=x>>31; return x; }
static u128 isqrt128(u128 v){ if(v==0) return 0; u128 r=(u128)sqrtl((long double)v); while(r*r>v) r--; while((r+1)*(r+1)<=v) r++; return r; }
static inline ull gcdu(ull a, ull b){ if(!a) return b; if(!b) return a; int sh=__builtin_ctzll(a|b); a>>=__builtin_ctzll(a); do{ b>>=__builtin_ctzll(b); if(a>b){ ull t=a; a=b; b=t; } b-=a; }while(b); return a<<sh; }
static u128 parse128(const char*s){ u128 v=0; while(*s>='0'&&*s<='9'){ v=v*10+(u128)(*s-'0'); s++; } return v; }
static void pr128(FILE*f,u128 v){ char b[48]; int i=47; b[47]=0; if(!v){fputs("0",f);return;} while(v){ b[--i]='0'+(int)(v%10); v/=10; } fputs(b+i,f); }
#define MAXE 600
static u128 E[MAXE]; static int NE;
static int bin128(u128 v, int hint){
  if(hint>=0 && hint<NE-1 && E[hint]<=v && v<E[hint+1]) return hint;
  if(v<E[0]) return -1;
  int lo=0, hi=NE-1; while(hi-lo>1){ int m=(lo+hi)/2; if(E[m]<=v) lo=m; else hi=m; }
  return (E[hi]<=v)?hi:lo; }
static ull cA[MAXE][3], cP[MAXE][3], cH[MAXE][3], cR[30][400][3], cRH[2][260], cPH[2][100], cTH[2][16], cPW[3];
static const ull THR[16]={36,392,1308,7320,10000,100000,1000000,10000000,100000000,1000000000ULL,10000000000ULL,100000000000ULL,289433581691ULL,0,0,0};
#define NTHR 13
int main(int argc,char**argv){
  if(argc<4){ fprintf(stderr,"usage: pairstat edges.txt X0 list.txt\n"); return 2; }
  FILE*fe=fopen(argv[1],"r"); if(!fe){ perror("edges"); return 2; }
  char line[4096]; NE=0; while(fgets(line,sizeof line,fe) && NE<MAXE) E[NE++]=parse128(line); fclose(fe);
  u128 X0=parse128(argv[2]);
  FILE*fl=fopen(argv[3],"r"); if(!fl){ perror("list"); return 2; }
  size_t BUF=1<<18; Rec*buf=malloc(BUF*sizeof(Rec)); if(!buf) return 3;
  ull total=0; long double maxrho=0; Rec maxrec; memset(&maxrec,0,sizeof maxrec); u128 maxprod=0; Rec maxprec; memset(&maxprec,0,sizeof maxprec);
  int k=0, nb=-1, hb=-1;
  while(fgets(line,sizeof line,fl)){
    size_t L=strlen(line); while(L && (line[L-1]=='\n'||line[L-1]=='\r')) line[--L]=0; if(!L) continue;
    FILE*f=fopen(line,"rb"); if(!f){ fprintf(stderr,"cannot open %s\n",line); return 4; }
    setvbuf(f,NULL,_IOFBF,1<<24);
    ull cnt=0; uint64_t f1=0,f2=0,fx=0; size_t got;
    while((got=fread(buf,sizeof(Rec),BUF,f))>0){
      for(size_t i=0;i<got;i++){
        Rec r=buf[i];
        uint64_t a=mix(r.lo^0x9E3779B97F4A7C15ULL), b=mix(r.hi+0xD1B54A32D192ED03ULL), c=mix(((uint64_t)r.s1<<32)|r.s2);
        uint64_t h1=mix(a+2*b+3*c), h2=mix(a^(b<<1)^(c>>1)^0x632BE59BD9B4E019ULL);
        cnt++; f1+=h1; f2+=h2; fx^=h1;
        u128 n=((u128)r.hi<<64)|r.lo, n4=4*n; ull s[2]={r.s1,r.s2}, t[2];
        if(n==0 || r.s1==0 || r.s2==0 || r.s1==r.s2){ fprintf(stderr,"bad record in %s\n",line); return 5; }
        for(int j=0;j<2;j++){
          if(n4%s[j]){ fprintf(stderr,"s does not divide 4n in %s\n",line); return 5; }
          u128 m=n4/s[j], ss=(u128)s[j]*s[j]; if(m<ss || (m-ss)%3){ fprintf(stderr,"not a way in %s\n",line); return 5; }
          u128 w=(m-ss)/3, tt=isqrt128(w); if(tt*tt!=w || ((tt^s[j])&1)){ fprintf(stderr,"not a way in %s\n",line); return 5; }
          t[j]=(ull)tt; }
        ll x1=(ll)((s[0]+t[0])>>1), y1=((ll)s[0]-(ll)t[0])/2, x2=(ll)((s[1]+t[1])>>1), y2=((ll)s[1]-(ll)t[1])/2;
        int cls=(y1<0)+(y2<0);
        ull g=gcdu(gcdu((ull)x1,(ull)llabs(y1)),gcdu((ull)x2,(ull)llabs(y2)));
        nb=bin128(n,nb); if(nb<0){ fprintf(stderr,"bin\n"); return 6; }
        cA[nb][cls]++;
        if(g==1){
          cP[nb][cls]++;
          ull H=(ull)(x1>x2?x1:x2); hb=bin128((u128)H,hb); if(hb>=0) cH[hb][cls]++;
          long double lr=20.0L*(3.0L*log10l((long double)H)-log10l((long double)n)); int rb=(int)floorl(lr)+20; if(rb<0) rb=0; if(rb>399) rb=399;
          int dec=nb/20; if(dec>29) dec=29; cR[dec][rb][cls]++;
        }
        /* own row */
        ull pq[3][2]; pq[0][0]=s[0]; pq[0][1]=s[1];
        pq[1][0]=(ull)llabs(x1-x2); pq[1][1]=(ull)llabs(y1-y2); pq[2][0]=(ull)llabs(x1-y2); pq[2][1]=(ull)llabs(y1-x2);
        u128 best=0; ull besta=0; int have=0, bw=0;
        for(int j=0;j<3;j++){
          ull p=pq[j][0], q=pq[j][1]; if(p==0||q==0||p==q) continue;
          ull gg=gcdu(p,q), aa=(p<q?p:q)/gg, bb=(p<q?q:p)/gg; u128 pr=(u128)aa*(bb-aa);
          if(!have || pr<best || (pr==best && aa<besta)){ best=pr; besta=aa; have=1; bw=j; } }
        if(!have){ fprintf(stderr,"no row in %s\n",line); return 7; }
        int below=(n<=X0); cPW[bw]++;
        long double rho=(long double)best/powl((long double)n,4.0L/9.0L);
        int ri=(int)floorl(rho*200.0L); if(ri>259) ri=259; cRH[below][ri]++;
        if(rho>maxrho){ maxrho=rho; maxrec=r; }
        if(best>maxprod){ maxprod=best; maxprec=r; }
        int bits=0; { u128 v=best; while(v>1){ v>>=1; bits++; } } if(bits>99) bits=99; cPH[below][bits]++;
        for(int j=0;j<NTHR;j++) if(best<=(u128)THR[j]) cTH[below][j]++;
      }
    }
    if(ferror(f)){ fprintf(stderr,"read error in %s\n",line); return 3; }
    if(ftell(f)%24){ fprintf(stderr,"size of %s is not a multiple of 24\n",line); return 3; }
    fclose(f);
    printf("input %d records %llu sum1 %llu sum2 %llu xor %llu\n",k,cnt,(ull)f1,(ull)f2,(ull)fx); k++; total+=cnt;
  }
  printf("records %llu\n",total);
  for(int b=0;b<NE;b++) for(int c=0;c<3;c++){ if(cA[b][c]) printf("A %d %d %llu\n",b,c,cA[b][c]); if(cP[b][c]) printf("P %d %d %llu\n",b,c,cP[b][c]); if(cH[b][c]) printf("H %d %d %llu\n",b,c,cH[b][c]); }
  for(int d=0;d<30;d++) for(int r=0;r<400;r++) for(int c=0;c<3;c++) if(cR[d][r][c]) printf("R %d %d %d %llu\n",d,r-20,c,cR[d][r][c]);
  for(int b=0;b<2;b++){ for(int i=0;i<260;i++) if(cRH[b][i]) printf("RH %d %d %llu\n",b,i,cRH[b][i]); for(int i=0;i<100;i++) if(cPH[b][i]) printf("PH %d %d %llu\n",b,i,cPH[b][i]); for(int i=0;i<NTHR;i++) printf("TH %d %llu %llu\n",b,THR[i],cTH[b][i]); }
  for(int i=0;i<3;i++) printf("PW %d %llu\n",i,cPW[i]);
  printf("max_rho %.12Lf n ",maxrho); pr128(stdout,((u128)maxrec.hi<<64)|maxrec.lo); printf(" s1 %u s2 %u\n",maxrec.s1,maxrec.s2);
  printf("max_product "); pr128(stdout,maxprod); printf(" n "); pr128(stdout,((u128)maxprec.hi<<64)|maxprec.lo); printf(" s1 %u s2 %u\n",maxprec.s1,maxprec.s2);
  return 0;
}
