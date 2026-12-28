// Counts the primitive pairs of ways whose largest coordinate is exactly H:  H^3 + y1^3 = x2^3 + y2^3 with |y1| <= H (y1 > -H),
// x2 < H, |y2| <= x2, gcd(H, y1, x2, y2) = 1.   usage: edge1e5 H
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 i128;
static ll gcdll(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ ll t=a%b; a=b; b=t; } return a; }
static ll icbrt(i128 v){ int neg=v<0; if(neg) v=-v; ll r=(ll)cbrtl((long double)v); while((i128)r*r*r>v) r--; while((i128)(r+1)*(r+1)*(r+1)<=v) r++; return neg?-r:r; }
int main(int argc,char**argv){ ll H=atoll(argv[1]); i128 H3=(i128)H*H*H; long cnt=0, prim=0;
  for(ll y1=-H+1;y1<=H;y1++){ i128 n=H3+(i128)y1*y1*y1;               /* n > 0 */
    /* second way: x2 >= |y2|, so x2^3 >= n/2 and x2 < H */
    ll lo=icbrt(n/2); if((i128)lo*lo*lo*2<n) lo++;
    for(ll x2=lo;x2<H;x2++){ i128 r=n-(i128)x2*x2*x2; ll y2=icbrt(r); if((i128)y2*y2*y2!=r) continue; if(y2>x2||-y2>=x2) continue;
      cnt++; if(gcdll(gcdll(H,y1),gcdll(x2,y2))==1){ prim++; printf("  %lld^3 + %lld^3 = %lld^3 + %lld^3\n",H,y1,x2,y2); } } }
  printf("H = %lld: pairs with largest coordinate exactly H: %ld, primitive: %ld\n",H,cnt,prim); return 0; }
