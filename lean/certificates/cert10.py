# Feasibility of a coarse, fully rational certificate for the cap with r = 10 (9 classes), with slack.
from fractions import Fraction as Fr
from math import isqrt
import json, sys
N=261858398098545372249216; K=6162136409
# 1) pairs fully covered: 27*(A d)^9 <= 4 n^4  (Theorem A).  All pairs of n are found when 4 n^4 <= 27 K^9
X0=isqrt(isqrt(27*K**9//4))
while 4*(X0+1)**4<=27*K**9: X0+=1
while 4*X0**4>27*K**9: X0-=1
print("X0 (every pair of every n <= X0 is under the cap) =",X0, "= %.4e"%X0)
# 2) budget: need 4 Fb^3 N^4 <= K^9
fb=(K**9/(4*N**4))**(1/3)
D=10**9
Fb=Fr(int(fb*D)-1,D)
assert 4*Fb**3*N**4<=K**9
print("Fb =",Fb, float(Fb), " C=4^(1/9)Fb^(1/3) =", 4**(1/9)*float(Fb)**(1/3))
import math
def T(a): return math.sqrt((1/a-a*a)/3)
def Ff(a,L): return (a-L)**2*((L-T(a))**2+(a-L)**2/3)
def supF(L,H,m=4000):
    return max(Ff(L+(H-L)*(i+1)/m,L) for i in range(m))
target=float(Fb)*0.93
edges=[Fr(0), Fr(int(3*float(Fb)*10**6),10**6)]
assert edges[1]<=3*Fb
while edges[-1]<1 and len(edges)<12:
    L=float(edges[-1]); lo=L; hi=1.0
    if supF(L,1.0)<=target: edges.append(Fr(1)); break
    for _ in range(60):
        mid=(lo+hi)/2
        if supF(L,mid)<=target: lo=mid
        else: hi=mid
    edges.append(Fr(int(lo*10**4),10**4))
print("edges",[float(e) for e in edges], "classes",len(edges)-1)
# 3) boxes, exact rationals
G=10**6
def icbrt_floor_frac(x):  # largest q/G with (q/G)^3 <= x  (x Fraction >=0)
    q=int(float(x)**(1/3)*G)+2
    while Fr(q,G)**3>x: q-=1
    return Fr(q,G)
RHSc=27*Fb**3
def check(lk,r0,r1):
    u0=1+3*r0*r0
    b0=icbrt_floor_frac(lk**3*u0)
    if b0>=1: b0=Fr(G-1,G)
    W=max((b0-r0)**2,(b0-r1)**2)
    Gmax=(3*W+(1-b0)**2)*(1-b0)**2
    return Gmax**3<=RHSc*u0**4, b0
cert=[]; total=0
for k in range(2,len(edges)):
    lk=edges[k-1]; hk=edges[k]
    umin=1/hk**3; umax=1/lk**3
    # rho range
    rmin=math.sqrt(max(0.0,(float(umin)-1)/3)); rmax=math.sqrt((float(umax)-1)/3)
    r=Fr(int(rmin*G),G)
    if 1+3*r*r>umin: r-=Fr(1,G)
    r=max(r,Fr(0))
    assert 1+3*r*r<=umin
    boxes=[]
    while 1+3*r*r<umax:
        step=Fr(1,G); ok,b0=check(lk,r,r+step)
        if not ok: print("FAIL class",k,"at rho",float(r)); sys.exit(1)
        # grow
        lo=step; hi=Fr(int((rmax+1)*G),G)-r
        if hi<=lo: hi=lo*2
        if check(lk,r,r+hi)[0]: lo=hi
        else:
            for _ in range(40):
                mid=Fr(int(float((lo+hi)/2)*G),G)
                if mid<=lo or mid>=hi: break
                if check(lk,r,r+mid)[0]: lo=mid
                else: hi=mid
        # round the step to keep numbers short
        ok,b0=check(lk,r,r+lo); assert ok
        boxes.append((str(r),str(r+lo),str(b0)))
        r=r+lo
    total+=len(boxes); cert.append({"class":k,"l":str(lk),"h":str(hk),"boxes":boxes})
    print("class",k,"(%.4f, %.4f]"%(lk,hk),"rho %.3f..%.3f"%(rmin,rmax),"boxes",len(boxes))
print("total boxes",total)
json.dump({"N":str(N),"K":K,"Fb":str(Fb),"edges":[str(e) for e in edges],"classes":cert},open("cert10.json","w"))
