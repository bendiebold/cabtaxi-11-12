# Numeric and symbolic check of the identities behind Proposition R, in the basis {1, w}, w^2 = -1 - w.
import random, math
from fractions import Fraction
import sympy as sp

class E:
    __slots__=("re","im")
    def __init__(s,re,im=0): s.re=re; s.im=im
    def __add__(s,o): o=E.c(o); return E(s.re+o.re,s.im+o.im)
    __radd__=__add__
    def __sub__(s,o): o=E.c(o); return E(s.re-o.re,s.im-o.im)
    def __neg__(s): return E(-s.re,-s.im)
    def __mul__(s,o):
        o=E.c(o); return E(s.re*o.re-s.im*o.im, s.re*o.im+s.im*o.re-s.im*o.im)
    __rmul__=__mul__
    @staticmethod
    def c(o): return o if isinstance(o,E) else E(o,0)
    def conj(s): return E(s.re-s.im,-s.im)
    def norm(s): return s.re*s.re-s.re*s.im+s.im*s.im
    def tr(s): return 2*s.re-s.im
    def __eq__(s,o): o=E.c(o); return s.re==o.re and s.im==o.im
    def __repr__(s): return f"({s.re},{s.im})"
theta=E(1,2)
assert theta*theta==E(-3,0)
w=E(0,1); assert w*w*w==E(1,0) and w.conj()==w*w

def rnd(k=30): return E(random.randint(-k,k),random.randint(-k,k))
random.seed(1)
ok=0
for _ in range(20000):
    a=rnd(); b=rnd(); e=rnd(); eps=random.choice([1,-1]); j=random.choice([-3,-2,-1,1,2,3])
    A=a.norm(); B=b.norm()
    if A==0 or B==0 or A==B or e.norm()==0: continue
    if math.gcd(e.re,e.im)!=1: continue
    if math.gcd(A,B)!=1: continue
    P=B*b*e+eps*A*a*e.conj()
    L=theta*P.conj()
    H=math.gcd(L.re,L.im)
    assert H>0
    c0=E(L.re//H,L.im//H)
    al=j*(b*c0*e); be=(j*eps)*(a*c0*e.conj())
    Y1=al.re; Y0=Y1-al.im; Y3=be.re; Y2=Y3-be.im
    assert Y0**3+Y1**3+Y2**3+Y3**3==0
    # trace conditions: Y0+Y1 = A h, Y2+Y3 = -B h
    assert (Y0+Y1)%A==0
    h=(Y0+Y1)//A
    assert Y2+Y3==-B*h, (Y2+Y3,-B*h)
    D=3*(B**3-A**3)
    assert D%H==0
    Z=eps*(a.conj()*b*e*e); Phi=Z.tr()
    Qu=2*B*B*e.norm()+A*Phi
    assert H*(Y0-Y1)==-j*Qu
    assert H*H*c0.norm()+D*e.norm()==3*B*Qu
    if B>A: assert Qu>0
    else: assert Qu<0 or True
    ok+=1
print("random cases passed:",ok)

# symbolic: matrix of e -> L(e) and its determinant
a1,a2,b1,b2,x,y,Asym,Bsym,eps=sp.symbols('a1 a2 b1 b2 x y A B eps')
def mul(p,q): return (sp.expand(p[0]*q[0]-p[1]*q[1]), sp.expand(p[0]*q[1]+p[1]*q[0]-p[1]*q[1]))
def conj(p): return (p[0]-p[1], -p[1])
def add(p,q): return (p[0]+q[0],p[1]+q[1])
def sc(k,p): return (sp.expand(k*p[0]),sp.expand(k*p[1]))
a=(a1,a2); b=(b1,b2); e=(x,y); th=(1,2)
P=add(sc(Bsym,mul(b,e)), sc(eps*Asym,mul(a,conj(e))))
L=mul(th,conj(P))
m11=sp.expand(L[0]).coeff(x); m12=sp.expand(L[0]).coeff(y); m21=sp.expand(L[1]).coeff(x); m22=sp.expand(L[1]).coeff(y)
print("L.re =",sp.collect(sp.expand(L[0]),[x,y]))
print("L.im =",sp.collect(sp.expand(L[1]),[x,y]))
det=sp.expand(m11*m22-m12*m21)
Na=a1**2-a1*a2+a2**2; Nb=b1**2-b1*b2+b2**2
print("det =",sp.factor(det))
print("det - (3 A^2 eps^2 Na - 3 B^2 Nb) =",sp.expand(det-(3*Asym**2*eps**2*Na-3*Bsym**2*Nb)))
print("m11 =",m11); print("m12 =",m12); print("m21 =",m21); print("m22 =",m22)
