
// ways2.c (= ways.c, and any further numbers on an input line are taken as known divisors of n) : exact list of ways n = x^3 + y^3 (integers x >= y, zero and negative allowed) for every n on stdin
//          (decimal, first token of each line).  Method: s = x + y divides n; for every divisor s of n with s^3 <= 4n,
//          3 t^2 = 4n/s - s^2 must hold with t = x - y >= 0.  Output: "n k s t s t ...", sums in increasing order.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long ull;
static ull mulmod(ull a, ull b, ull m){ return (ull)((u128)a*b % m); }
static ull powmod(ull a, ull e, ull m){ ull r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static const ull MRB[12]={2,3,5,7,11,13,17,19,23,29,31,37};
static ull gcdull(ull a, ull b){ while(b){ull t=a%b;a=b;b=t;} return a; }
static u128 gcdu128(u128 a,u128 b){ while(b){u128 t=a%b;a=b;b=t;} return a; }
static int isprime(ull n){ if(n<2) return 0;
  for(int i=0;i<12;i++){ if(n%MRB[i]==0) return n==MRB[i]; }
  ull d=n-1; int s=0; while((d&1)==0){d>>=1;s++;}
  for(int i=0;i<12;i++){ ull x=powmod(MRB[i],d,n); if(x==1||x==n-1) continue; int comp=1; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
  return 1; }
static ull rho(ull n){ if(n%2==0) return 2; for(ull c=1;;c++){ ull x=2,y=2,d=1; while(d==1){ x=(mulmod(x,x,n)+c)%n; y=(mulmod(y,y,n)+c)%n; y=(mulmod(y,y,n)+c)%n; d=gcdull(x>y?x-y:y-x,n); } if(d!=n) return d; } }
static void factor_rec(ull n, u128 *pf, int *np){ if(n==1) return; if(isprime(n)){ pf[(*np)++]=n; return; } ull d=rho(n); factor_rec(d,pf,np); factor_rec(n/d,pf,np); }
static u128 mulmod128(u128 a,u128 b,u128 m){ u128 r=0; a%=m; b%=m; while(b){ if(b&1){ r+=a; if(r>=m) r-=m; } a+=a; if(a>=m) a-=m; b>>=1; } return r; }
static u128 powmod128(u128 a,u128 e,u128 m){ u128 r=1; a%=m; while(e){ if(e&1) r=mulmod128(r,a,m); a=mulmod128(a,a,m); e>>=1; } return r; }
static const ull MRB13[13]={2,3,5,7,11,13,17,19,23,29,31,37,41};      /* 13 bases: proven below 3.3e24 */
static int isprime128(u128 n){
  for(int i=0;i<13;i++){ if(n%MRB13[i]==0) return n==MRB13[i]; }
  u128 d=n-1; int s=0; while((d&1)==0){d>>=1;s++;}
  for(int i=0;i<13;i++){ u128 x=powmod128(MRB13[i],d,n); if(x==1||x==n-1) continue; int comp=1; for(int r=1;r<s;r++){ x=mulmod128(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
  return 1; }
static u128 rho128(u128 n){ if((n&1)==0) return 2; for(u128 c=1;;c++){ u128 x=2,y=2,d=1; while(d==1){ x=mulmod128(x,x,n)+c; if(x>=n) x-=n; y=mulmod128(y,y,n)+c; if(y>=n) y-=n; y=mulmod128(y,y,n)+c; if(y>=n) y-=n; d=gcdu128(x>y?x-y:y-x,n); } if(d!=n) return d; } }
static void factor128(u128 n, u128 *pf, int *np){ if(n==1) return; if(n<((u128)1<<64)){ factor_rec((ull)n,pf,np); return; } if(isprime128(n)){ pf[(*np)++]=n; return; } u128 d=rho128(n); factor128(d,pf,np); factor128(n/d,pf,np); }
static int cmpu128(const void*a,const void*b){ u128 x=*(const u128*)a,y=*(const u128*)b; return x<y?-1:(x>y); }
static u128 isqrt128(u128 v){ if(v==0) return 0; u128 r=(u128)sqrtl((long double)v); while(r*r>v) r--; while((r+1)*(r+1)<=v) r++; return r; }
static u128 icbrt128(u128 v){ if(v==0) return 0; u128 r=(u128)cbrtl((long double)v); while(r*r*r>v) r--; while((r+1)*(r+1)*(r+1)<=v) r++; return r; }
static void pr128(FILE*f,u128 v){ char b[48]; int i=47; b[47]=0; if(!v){fputs("0",f);return;} while(v){ b[--i]='0'+(int)(v%10); v/=10; } fputs(b+i,f); }
static u128 parse128(const char*s){ u128 v=0; while(*s>='0'&&*s<='9'){ v=v*10+(*s-'0'); s++; } return v; }
#define MAXD (1<<21)
static u128 divs[MAXD]; static u128 ws[MAXD], wt[MAXD];
int main(void){
  int sp[400], ns=0; { char sv[2001]; memset(sv,0,sizeof sv); for(int i=2;i<=2000;i++) if(!sv[i]){ sp[ns++]=i; for(int j=2*i;j<=2000;j+=i) sv[j]=1; } }
  char line[1024]; u128 pf[160];
  while(fgets(line,sizeof line,stdin)){
    if(line[0]<'0'||line[0]>'9') continue;
    u128 n=parse128(line); if(n==0) continue;
    if(n>=((u128)33<<76)){ fprintf(stderr,"n too large for the primality test\n"); return 3; }   /* 33*2^76 ~ 2.5e24 < 3.3e24 */
    int np=0; u128 q=n;
    /* further numbers on the line are known divisors of n (sums already seen): their primes are taken out of n first */
    { const char *c=line; while(*c>='0'&&*c<='9') c++;
      for(;;){ while(*c==' '||*c=='\t') c++; if(*c<'0'||*c>'9') break; u128 s=parse128(c); while(*c>='0'&&*c<='9') c++;
        if(s<1 || s>=((u128)1<<64) || n%s){ fprintf(stderr,"a number given as a divisor does not divide n\n"); return 7; }
        u128 sf[80]; int nsf=0; ull r=(ull)s; for(int i=0;i<ns;i++){ while(r%sp[i]==0){ sf[nsf++]=sp[i]; r/=sp[i]; } } if(r>1) factor_rec(r,sf,&nsf);
        for(int i=0;i<nsf;i++){ while(q%sf[i]==0){ pf[np++]=sf[i]; q/=sf[i]; } } } }
    for(int i=0;i<ns;i++){ while(q%sp[i]==0){ pf[np++]=sp[i]; q/=sp[i]; } } if(q>1) factor128(q,pf,&np);
    qsort(pf,np,sizeof(u128),cmpu128);
    { u128 chk=1; for(int i=0;i<np;i++) chk*=pf[i]; if(chk!=n){ fprintf(stderr,"factoring failed\n"); return 4; } }
    u128 smax=icbrt128(4*n);
    int nd=1; divs[0]=1; int i=0;
    while(i<np){ int j=i; while(j<np&&pf[j]==pf[i]) j++; int e=j-i, cur=nd; u128 pk=1;
      for(int k=1;k<=e;k++){ pk*=pf[i]; if(pk>smax) break; for(int t=0;t<cur;t++){ u128 d=divs[t]*pk; if(d<=smax){ if(nd>=MAXD){ fprintf(stderr,"too many divisors\n"); return 5; } divs[nd++]=d; } } }
      i=j; }
    qsort(divs,nd,sizeof(u128),cmpu128);
    int k=0;
    for(int a=0;a<nd;a++){ u128 s=divs[a], m=n/s, w=4*m-s*s; if(w%3) continue; w/=3; u128 t=isqrt128(w); if(t*t!=w) continue; if((s+t)&1){ fprintf(stderr,"parity failed\n"); return 6; } ws[k]=s; wt[k]=t; k++; }
    pr128(stdout,n); printf(" %d",k); for(int a=0;a<k;a++){ fputc(' ',stdout); pr128(stdout,ws[a]); fputc(' ',stdout); pr128(stdout,wt[a]); } fputc('\n',stdout);
  }
  return 0;
}
