# exact list of ways n = x^3 + y^3 (x >= y integers) from the factorisation of n: s | n, s^3 <= 4n, 3 t^2 = 4n/s - s^2
import sys, math
from itertools import product
def factor(n):
    f={}; d=2
    while d*d<=n and d<10**7:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f
def ways(n):
    f=factor(n); ps=list(f.items()); out=[]
    for es in product(*[range(e+1) for _,e in ps]):
        s=1
        for (p,_),e in zip(ps,es): s*=p**e
        if s**3>4*n: continue
        q,r=divmod(4*n,s)
        if r: continue
        v=q-s*s
        if v<0 or v%3: continue
        t=math.isqrt(v//3)
        if t*t!=v//3 or (s+t)%2: continue
        x=(s+t)//2; y=(s-t)//2
        assert x**3+y**3==n
        out.append((x,y))
    return sorted(out,key=lambda p:p[0]+p[1])
if __name__=="__main__":
    N11=261858398098545372249216; N12=19**3*N11
    for n in (N11,N12):
        w=ways(n); print(n,len(w))
        for p in w: print("  ",p,"sum",p[0]+p[1])
