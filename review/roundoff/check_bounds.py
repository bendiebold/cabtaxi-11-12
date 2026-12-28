#!/usr/bin/env python3
"""Check the scalar estimates in the Cabtaxi floating-point note using rationals.
No scanner is compiled or run. See the note for the mathematical reductions.
Pass the release root as the only argument to also check input file identities.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
import hashlib, sys, json, gzip

u, v = Q(1,2**64), Q(1,2**53)
s0,s1 = Q('0.999e-6'),Q('1.56e-5')
E, e0, h = Q('1e-6'), Q('.06')*s0, Q('1e-13')
runs = [(11,261858398098545372249216,6162136409,101556759,295442266273),
        (12,1796086752557922708257372544,289433581691,1929578421,24468256664218)]
hashes = {
  'search/rs14.c':'b0866a4b8b05f573b5370a57747f42a67e2f59196e36d187c90fda359c95fc0a',
  'rerun/rs17.c':'4b9732560e7ad403120a62be41f9d82093ba63e88645eff206fa42db5a8c79eb',
  'prep12/scan/rs18.c':'1f45590859209611ff8d5c7ffdebaa362639040a2a1e58698fdd2637e1d4ff99'}
def check(b, what):
    if not b: raise ArithmeticError(what)
def gamma(n,x): return n*x/(1-n*x)
def dec(x,d=10):
    # Rounded down for display only. Every check uses an exact rational.
    a = int(x * 10**d)
    return str(a//10**d)+'.'+str(a%10**d).zfill(d)
if len(sys.argv)>1:
    root=Path(sys.argv[1])
    for p, expected in hashes.items():
        check(hashlib.sha256((root/p).read_bytes()).hexdigest()==expected,p)
    for data, params in zip([json.loads((root/'search/m11/config.json').read_text()),
                            json.loads(gzip.decompress((root/'prep12/scan/plan12_modal_v3.json.gz').read_bytes()))],runs):
        check(tuple(int(data[k]) for k in ['N','K','Dmax'])==params[1:4],'run parameters')
    print('PASS  Three source hashes and two sets of run parameters')

# With z=sqrt(A/B), polynomial lists start at degree zero.
p=[1,2,6,3]
check([sum(c*p[i-j] for j,c in enumerate([1,-2,1]) if 0<=i-j<len(p))
       for i in range(6)]==[1,0,3,-7,0,3],'condition polynomial')
check((1+2*u)**3*(1+u)**6-1<13*u,'evaluation paths')
check(gamma(12,u)<Q('0.001')*s0,'threshold and slack arithmetic')
check(Q('1e-6')*(1-12*u)>s0 and Q('.06')*s1<E,'slack range')
for n,N,K,d,C in runs:
    check(d**3<=4*N<(d+1)**3,'Dmax')
    # x=1/2+sqrt(N/3) lies strictly inside [C-2,C-1], including a 0.001 buffer.
    check(3*(2*C-5+Q('.002'))**2<4*N<3*(2*C-3-Q('.002'))**2,'CMAX floor')
    check(20*u*C<Q('.001') and 3*(2*C-1)**2>4*N,'CMAX safety')
    R=K+1
    rel=13*u*(4*R+1)
    adaptive=Q('4e-17')*(Q('1.34')*R+1)
    # (4r+1)/(1.34r+1) increases with r. Account for literal and operation errors.
    check(adaptive*(1+20*u)<s1 and Q('1e-6')*(1+20*u)<s1,'max slack')
    check(rel<Q('.06')*adaptive*(1-20*u),'adaptive allowance')
    if n==11: check(rel<Q('.018')*s0,'fixed allowance')
    print(f'PASS  {n}  C={C}  Dmax={d}  relative norm error < {dec(rel+Q(1,10**15),15)}')
    # Matrix and basis bounds. Ceilings are rounded upward by one.
    D=9*K*K+9*K*d+3*d**3
    m=isqrt(D)+1
    M=isqrt(16*R**3)+1
    check(m<2**48 and D<2**96 and 6*M*M+D<2**127,'matrix integers')
    check(6*R**2<2**127 and 4*R**3<2**127,'E coefficients and norm factors')
    check(2*4*R<2**42,'Euclidean ratio bound')
    k=isqrt(4*R)+1
    check(Q('1.2')*m*k<2**69,'reduced basis')
    check(Q('2.4')*M*k<2**81,'quotient')
    if n==11:
        b=max(2*m*m,2**62)
        check(3*b*k<10**31,'rs14 shear products')
        check(Q('2.4')*M*m*k<2**127,'rs14 matrix times reduced basis')
        check(4*C**3<2**127,'rs14 cubes')
    check(48*C*C<2**96,'pt coordinate ceiling')
    check(4*R*C*C<2**132,'emit product squared bound')
    check(Q('1.18')**2*(1+E)/(1-E)<Q('1.2')**2,'basis length ratio')
    # The extra j row can have a large center. m^2<=9d B^2 and kappa<=4B/d.
    check(Q('0.52')*Q('7.2')*(isqrt(R**3)+1)+4*10**9<2**60,'extra row endpoints')
check(1/(1-200000*2*E/(1-E))<2,'rs14 reevaluation')
check(1+Q('0.5')*(1+2*E)+Q('2.1')*E<Q('1.51'),'trial projection')
check(2*2**81*2**32<2**127 and 2*2**30*2**31<2**63,'pt reconstruction')
check((1+2*v)**4*(1+v)**6-1<15*v and 15*v*(4*runs[1][2]+5)<Q('.002'),'prepass')
check((1+Q('.002'))/(1-Q('.002'))*(1+E)/(1-E)*Q('1.18')**2<Q('1.2')**2,'tree lengths')

# Reduction. e=.06s throughout, e0<=e<=E. Divide out e before upper bounding.
check((2+(1+E)*u/e0)/(1-E)<Q('2.1'),'quotient')
check(2-4*E-8*E**2>0,'(1+2e)^2(1-2e)>=1')
check(2+Q('3.1')+Q('3.1')**2*E<6,'correlation')
check(Q('.5')+6*E<Q('.51'),'upper correlation')
check((Q('.51')+E)/(1-E)<Q('.52'),'stored correlation')
check(Q('1.18')**2*(1-Q('.51')**2)*(1-E)/(1+E)>1,'independent axes')
check(14*Q('.06')==Q('.84') and gamma(6,u)<Q('.01')*s0,'pruning')
check(2*Q('.06')/(1-Q('.51'))<Q('.25'),'Gram perturbation')
check(Q('.99')-Q('.70')-Q('.99')*Q('.70')*s1>Q('.25'),'interior margin')
check(gamma(4,u)*(1+Q('.52'))/(1-Q('.52'))<Q('.001')*s0,'final q')
check((1+Q('1.01')*s1)/((1-Q('.25')*s1)*(1-Q('.001')*s1))<Q('1.005'),'reverse bound')

# Interval for R=U/a: each factor with relative error <=h may be applied once.
# h is a deliberately coarse bound including all endpoint paths.
rho=Q('.52')
check(gamma(2,u)*(1+rho*rho)/(1-rho*rho)<10*u,'DISC')
check(gamma(64,v)<h/10 and 10*u<v,'endpoint roundings')
check(3*gamma(64,v)<h and 2*h<Q('.70')*s0,'endpoint error vs spare')
check(rho**2/(1-rho**2)<Q('.62')**2,'center')
check(10*h*(1000000001+2)<Q('.002'),'outward padding')
check((1+2*h)*10**18 < 1000000001**2,'integer axis')
check(Q('1.2')*1000000002<2**31 and Q('1.2')**2*(1-rho**2)*(1-gamma(4,u)*(1+rho)/(1-rho))>1,'accepted i only')
check((1+gamma(4,v))<(1-2*v)*(1+Q('1e-9')*(1-2*v))*(1-v)**2,'positive cubic')
print('PASS  Conditioning, pruning, Gram matrix, endpoints, point screen and size estimates')
print('Scope: scalar inequalities. Arithmetic hypotheses and the proof in the note are required.')
