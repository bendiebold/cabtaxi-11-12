// mfree.c : for every number of a list "n ways g tau seen pairs x1 y1 x2 y2 ..." write the curve it lies on.
//   n = M z^3 with M cube-free: the ways of n are the rational points (x/z, y/z) of the curve X^3 + Y^3 = M with denominator dividing z.
//   The factoring code is the count's (kcount.c): the sums x + y divide n, so their primes come out first; the rest by Pollard rho;
//   the product of the primes found is checked against n.
//   usage: mfree < list.txt > out.txt      out: n M z ways p^e p^e ...   (the factorization of n, primes increasing)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long ull;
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
static void pr(u128 v){ char b[48]; int i=47; b[47]=0; if(!v){ fputs("0",stdout); return; } while(v){ b[--i]='0'+(int)(v%10); v/=10; } fputs(b+i,stdout); }
int main(void){
  { char sv[2001]; memset(sv,0,sizeof sv); for(int i=2;i<=2000;i++) if(!sv[i]){ sp[nsp++]=i; for(int j=2*i;j<=2000;j+=i) sv[j]=1; } }
  static char line[400000]; unsigned long long nl=0;
  while(fgets(line,sizeof line,stdin)){
    char*p=line; u128 n=0; while(*p>='0'&&*p<='9'){ n=n*10+(u128)(*p-'0'); p++; }
    long v[5]; for(int i=0;i<5;i++) v[i]=strtol(p,&p,10);
    int k=(int)v[0]; if(k<1||k>4000){ fprintf(stderr,"bad line\n"); return 2; }
    u128 pf[400]; int np=0; u128 q=n;
    for(int a=0;a<k;a++){ long long x=strtoll(p,&p,10), y=strtoll(p,&p,10); long long s=x+y; if(s<=0){ fprintf(stderr,"bad way\n"); return 2; }
      if((__int128)x*x*x+(__int128)y*y*y!=(__int128)n){ fprintf(stderr,"a way does not give its number\n"); return 3; }
      u128 sf[80]; int nsf=0; ull r=(ull)s; for(int i=0;i<nsp;i++){ while(r%sp[i]==0){ sf[nsf++]=sp[i]; r/=sp[i]; } } if(r>1) factor64(r,sf,&nsf);
      for(int i=0;i<nsf;i++){ while(q%sf[i]==0){ pf[np++]=sf[i]; q/=sf[i]; } } }
    for(int i=0;i<nsp;i++){ while(q%sp[i]==0){ pf[np++]=sp[i]; q/=sp[i]; } }
    if(q>1 && !factor96(q,pf,&np)){ fprintf(stderr,"unresolved cofactor\n"); return 4; }
    qsort(pf,np,sizeof(u128),cmpu128);
    { u128 chk=1; for(int i=0;i<np;i++) chk*=pf[i]; if(chk!=n){ fprintf(stderr,"factoring failed\n"); return 4; } }
    u128 M=1, z=1;
    for(int i=0;i<np;){ int j=i; while(j<np&&pf[j]==pf[i]) j++; int e=j-i; for(int t=0;t<e%3;t++) M*=pf[i]; for(int t=0;t<e/3;t++) z*=pf[i]; i=j; }
    if(M*z*z*z!=n){ fprintf(stderr,"cube-free part failed\n"); return 5; }
    pr(n); putchar(' '); pr(M); putchar(' '); pr(z); printf(" %d",k);
    for(int i=0;i<np;){ int j=i; while(j<np&&pf[j]==pf[i]) j++; putchar(' '); pr(pf[i]); printf("^%d",j-i); i=j; }
    putchar('\n'); nl++; }
  fprintf(stderr,"lines %llu rho64 %llu rho96 %llu\n",nl,c_rho64,c_rho96);
  return 0; }
