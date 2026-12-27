#!/usr/bin/env python3
"""Integer cross-products for the twice-reflected strip and the five-pole decay test."""
from math import prod
from fractions import Fraction as Q
import sys

if not __debug__:
    raise RuntimeError("This verifier requires assertions enabled")

def width(n):
    if n == 5:
        return 20,41,50
    if 7 <= n <= 11:
        return 28,3,1
    return 48,11,2

def cross(n,p,q):
    k=4*n
    c,d=2*(n//3+1)*10001*3927,10000*1250
    a=prod((3*k+2*j)*(7*k+2*j) for j in range(k))
    b=prod((k+2*j)*(5*k+2*j) for j in range(k))
    u=prod(4*k+j for j in range(k))
    return (100*q*a)**2*c**k, (373*p*b)**2*d**k*u

def expand(s,a,b):
    return [a*x+b*y for x,y in zip(s+[0],[0]+s)]

def weight(h,p,q):
    L,R=[1],[1]
    y=(2*h)**2
    for j in range(h):
        for i in (1,5):
            a,b=(i*h+2*j)**2,((i+2)*h+2*j)**2
            L=expand(L,b*a,b*y)
            R=expand(R,a*b,a*y)
    for _ in range(10):
        L=expand(L,74*q,q)
        R=expand(R,74*q,74*p)
    return [a-b for a,b in zip(L,R)]

def main():
    assert Q(373,100)*Q(8,5)*Q(197,196)**10 < 2*Q(3141,1000)
    r=[]
    for n in range(5,125):
        if n in (6,9): continue
        h,p,q=width(n)
        assert 20<=h<=4*n
        a,b=cross(n,p,q)
        assert a<b, (n,a,b)
        r.append((Q(a,b),n))
    for h,p,q in sorted({width(5),width(7),width(12)}):
        if '--alter' in sys.argv and h==48: p+=1
        z=weight(h,p,q)
        assert len(z)==2*h+11 and z[0]==0 and min(z[1:])>0, (h,p,q)
    assert cross(6,3,1)[0] > cross(6,3,1)[1]
    assert cross(9,3,1)[0] > cross(9,3,1)[1]
    print('PASS',len(r),'comparisons, 3 whole-line polynomials, largest ratio at d =',max(r)[1]*8)

if __name__=='__main__': main()
