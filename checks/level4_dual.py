#!/usr/bin/env python3
"""Exact certificates for a strict, two-sided modular summation inequality.

Run python3 level4_dual.py.  No third-party dependencies.
n=d/8, k=4*n=d/2, h=2*n, m=n//3+1, q=exp(pi*i*tau), t=q^2.
p[i] denotes the coefficient of B^(h-i) C^i in D*P, D=256^(m-1).
A=theta3^4, B=theta4^4, C=A-B=theta2^4, and S exchanges B,C.
The accompanying analytic argument and Sharpness.ThetaFinite explain why
the exact finite inequalities below imply positivity of every coefficient.
"""
from fractions import Fraction as F
from math import comb
import sys
import json


class Rejected(Exception):
    pass


def check(test, message):
    if not test:
        raise Rejected(message)


def conv(a, b, N):
    """Integer coefficients of a*b through degree N, inclusive."""
    z = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), N + 1 - i)):
                z[i+j] += x * b[j]
    return z


def sig(N, p):
    z = [0]*(N+1)
    for i in range(1,N+1):
        v = i**p
        for j in range(i,N+1,i):
            z[j] += v
    return z


def add(a,b,x=1,y=1):
    return [x*u + y*v for u,v in zip(a,b,strict=True)]


def even_bernoulli(N):
    # B_0, B_2, ... . B_1 = -1/2 and all later odd terms vanish.
    b = [F(1)]
    for j in range(1,N+1):
        u = F(2*j-1,2)
        for i in range(1,j):
            u -= comb(2*j+1,2*i)*b[i]
        b.append(u/(2*j+1))
    check(b[1:5] == [F(1,6),F(-1,30),F(1,42),F(-1,30)],'Bernoulli')
    return b


def base_series(M):
    # Verify the theta identities independently at all working degrees.
    E4 = [1]+[240*x for x in sig(2*M,3)[1:]]
    E6 = [1]+[-504*x for x in sig(M,5)[1:]]
    qD = add(conv(conv(E4,E4,M),E4,M),conv(E6,E6,M),1,-1)
    check(all(z%1728==0 for z in qD),'delta integrality')
    delta = [z//1728 for z in qD]
    L=2*M
    a=[1]+[0]*L
    for i in range(1,L+1):
        if i*i>L:
            break
        a[i*i]=2
    sq=conv(a,a,L)
    A=conv(sq,sq,L)
    B=[(-1)**i*v for i,v in enumerate(A)]
    C=add(A,B,1,-1)
    check(C[0]==0 and C[1]==16 and all(0<=v<=2*u for u,v in zip(A,C)),'theta')
    A2=conv(A,A,L)
    AC=conv(A,C,L)
    C2=conv(C,C,L)
    check(E4==add(add(A2,AC,1,14),C2),'doubled theta E4')
    small=add(add(A2,AC,1,-1),C2)
    check(small[0::2]==E4[:M+1] and not any(small[1::2]),'theta E4')
    abc=conv(AC,B,L)
    disc=conv(abc,abc,L)
    check(disc[0::2]==[256*z for z in delta] and not any(disc[1::2]),'theta delta')
    return E4[:M+1],delta


def extremals(N,E4,delta):
    # a_{n,i}=E4^(n-3i)*delta^i.  The series starts with t^i.
    M=2*N
    basis=[[1]+[0]*M]
    pure=basis[0]
    for n in range(1,N+1):
        basis=[conv(E4,b,M) for b in basis]
        if n%3==0:
            pure=conv(delta,pure,M)
            basis.append(pure)
        P=basis[0][:2*n+1]
        a=[1]
        for i,b in enumerate(basis[1:],1):
            check(not any(b[:i]) and b[i]==1,'triangular basis')
            z=-P[i]
            a.append(z)
            for j in range(i,len(P)):
                P[j]+=z*b[j]
        yield n,a,P


def polynomial(n,a):
    # E4=B^2+BC+C^2, 256*delta=B^2*C^2*(B+C)^2.
    h=2*n
    D=256**(n//3)
    # Horner expansion in ((B+C)^2 B^2 C^2)/(B^2+BC+C^2)^3.
    U=[1,1,1]
    U3=conv(conv(U,U,4),U,6)
    p=[a[-1]]
    u=[1]
    for i in range(n//3-1,-1,-1):
        # Build lower powers directly in B=1 followed by homogeneous restoration.
        p=[0,0]+conv(p,[1,2,1],len(p)+1)+[0,0]
        z=a[i]*256**(n//3-i)
        u=conv(U3,u,len(u)+5)
        p=add(p,u,1,z)
    for _ in range(n%3):
        p=conv(p,U,len(p)+1)
    check(len(p)==h+1 and p[0]==D and p[::-1]==p,'S-invariance')
    return D,p


def T(p):
    # (B,C) maps to (B+C,-C) under tau -> tau+1.
    h=len(p)-1
    r=[0]*(h+1)
    for i,a in enumerate(p):
        b=(-1)**i*a
        for j in range(h-i+1):
            r[i+j]+=b*comb(h-i,j)
    return r


def tail(n,P,b):
    h,k,m=2*n,4*n,n//3+1
    c=-2*k/b[h]
    a,d=c.numerator,c.denominator
    check(a>0 and P[0]==1 and not any(P[1:m]),'support')
    check(all(v>0 for v in P[m:]),'positive initial even coefficients')
    sigma=sig(h,k-1)
    Q=0
    for j in range(1,h+1):
        z=j**h
        Q+=(abs(d*P[j]-a*sigma[j])+z-1)//z
    check(4*Q < a*(h+1)**(h-1),'tail d='+str(8*n))
    eta=min([c/2]+[F(P[j],j**(k-1)) for j in range(m,h+1)])
    check(eta>0,'positive lower')
    return eta,F(4*Q,a*(h+1)**(h-1))


def algebra(n,D,p,eta,mutate=''):
    h,m=2*n,n//3+1
    check(h>=4*m and D>0,'room')
    check(p[0]==D and p==p[::-1] and p==T(p),'P symmetry')
    R=[0]*(2*m)+p[2*m:]
    V=add(R[::-1],p,1,-1)
    check(not any(R[:2*m]+V[:2*m]),'R support')
    w=n-2*m
    J=[0]*(h+1)
    for j in range(w+1):
        J[2*m+2*j]=-comb(w,j)
    if mutate=='J':
        J=[-z for z in J]
    check(J==J[::-1] and not any(J[:2*m]),'J symmetry and support')
    # -J(A,-C)=(AC)^(2m)(A^2+C^2)^w. Coefficient j=multiplicity
    # in A^(h-j)*C^j. Its C^(2m) term is exactly A^(h-2m).
    dom=[-((-1)**i)*z for i,z in enumerate(J)]
    check(dom[2*m]==1 and min(dom)>=0 and sum(dom)==2**w,'odd domination')
    K=max(sum(abs(v)*2**(i-2*m) for i,v in enumerate(X) if i>=2*m) for X in [R,V])
    if mutate=='K':
        K=0
    for X in [R,V]:
        check(sum(abs(v)*2**(i-2*m) for i,v in enumerate(X) if i>=2*m)<=K,'K')
    check(K>0,'K positive')
    # C<=2A, abs(B)=A. The multiplier below dominates R,V and KJ
    # coefficientwise by a constant times A^h.
    A_cost=max(sum(abs(v)*2**i for i,v in enumerate(X)) for X in (R,V))
    A_cost+=K*sum(abs(v)*2**i for i,v in enumerate(J))
    # A=U+V, B=U-V, C=2V with U even and V odd. E4=U^2+3V^2.
    # Coefficientwise even(A^h) <= 4^n E4^n, hence
    # [q^(2j)] A^h <= (4*960)^n j^(4n-1) as sigma_3(j) <= 2*j^3.
    check(all(comb(2*n,2*i)<=4**n*comb(n,i)*3**i for i in range(n+1)),
          'even domination')
    H=A_cost*3840**n
    L=1+(H*eta.denominator)//(D*eta.numerator)
    check(L*D*eta > H,'buffer')
    # Bivariate integral coefficients of F. Normalize F by dividing by L*D.
    Fnum=add(add(p,R,L,1),J,1,K)
    Gnum=Fnum[::-1]
    check(Fnum[0]==L*D and Gnum[0]==(L+1)*D,'strict ratio')
    check(add(Fnum,p,1,-L)==add(R,J,1,K),'first expansion')
    check(add(Gnum,p,1,-(L+1))==add(V,J,1,K),'second expansion')
    return K,L,Fnum


def main():
    N=125
    E4,delta=base_series(2*N)
    b=even_bernoulli(2*N)
    worst=(F(0),0)
    good=[]
    export = "--json" in sys.argv
    controls=[]
    for n,a,P in extremals(N,E4,delta):
        d=8*n
        D,p=polynomial(n,a)
        eta,t=tail(n,P,b)
        worst=max(worst,(t,d))
        if d in (8,24):
            check(2*n<4*(n//3+1),'exception')
            continue
        K,L,Fnum=algebra(n,D,p,eta)
        if export:
            print(json.dumps(dict(d=d,baseline=a,truncation=P,numerator=Fnum,
                D=D,K=K,L=L,denominator=L*D,lower=[eta.numerator,eta.denominator])))
        if d==16 and not export:
            print('d=16 concrete normalized polynomial coefficients',Fnum,'denominator',L*D,
                  'strict ratio',(L+1,L),flush=True)
        if d==48:
            for label in ['J','K','truncation','symmetry','tail']:
                try:
                    if label=='truncation':
                        bad=P[:]
                        bad[1]=1
                        tail(n,bad,b)
                    elif label=='tail':
                        bad=P[:]
                        bad[-1]=10**300
                        tail(n,bad,b)
                    elif label=='symmetry':
                        bad=p[:]
                        bad[1]+=1
                        algebra(n,D,bad,eta)
                    else:
                        algebra(n,D,p,eta,label)
                except Rejected:
                    controls.append(label)
                else:
                    raise Rejected('mutation passed: '+label)
        if not export and ('--verbose' in sys.argv or d%200==0):
            print('verified dimension',d,'gap',2*(n//3+1),'L bits',L.bit_length(),flush=True)
        good.append(d)
    check(good==[8*i for i in range(1,N+1) if i not in (1,3)],'coverage')
    check(len(controls)==5,'control count')
    if export:
        return
    print('PASS',N,'weights,',len(good),'strict certificates with exceptions 8 and 24.')
    print('Largest tail fraction',worst,'controls rejected',controls)


if __name__=='__main__':
    main()
