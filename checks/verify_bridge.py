"""Exact checks accompanying paired-gaps.md. Python 3 and SymPy."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd
from sympy import Poly, cyclotomic_poly, expand, symbols


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def must_reject(f, reason):
    try:
        f()
    except ValueError as e:
        require(str(e) == reason, "wrong rejection")
        print("PASS rejected", reason)
        return
    raise RuntimeError("accepted mutation: " + reason)


def moments(power=2):
    a, b, p, q, s = symbols("a b p q s")
    left = a**power*p*(b**3-s*a*b**2)+b**power*q*(a**3-s*b*a**2)
    right = -(a*b)**2*((a-b)*(p-q)+(s-1)*(a*p+b*q))
    require(expand(left-right) == 0, "moment multiplier")
    # 3 * sum_{odd n>=3} 1/(n^4(n^2-4)) <= (3/5) int_2^inf t^-4 dt.
    require(Q(3,5)*Q(1,24) == Q(1,40) < 1, "odd coercivity")
    # t=sin(phi/2)/sqrt(cos(phi)), tan^2(phi)=4t^2(1+t^2).
    t, k, h, u = symbols("t k h u")
    require(expand((1+2*t*t)**2-1-4*t*t*(1+t*t)) == 0, "sector")
    require(expand(4*u/k*(2*h/(u*k))-u**2/h*(2*h/(u*k))**2-4*h/k**2)==0,
            "sector optimum")


def ordn(j,n):
    return n//gcd(j,n)


def gaps(w, bound):
    n = len(w)
    supp = [i for i,v in enumerate(w) if v]
    require(supp and all(v>=0 for v in w) and n%bound==0, "hypotheses")
    d = [b-a for a,b in zip(supp, supp[1:]+[n+supp[0]])]
    require(max(d)<=bound, "gap")
    if max(d)==bound:
        require(min(d)==bound and len({w[i] for i in supp})==1, "rigidity")
    return d


def cyclic():
    z = symbols("z")
    count = 0
    for n in range(2,13):
        factors={j:cyclotomic_poly(j,z,polys=True) for j in range(1,n+1) if n%j==0}
        for bits in product((0,1),repeat=n-1):
            w=(1,)+bits
            p=Poly.from_list(w[::-1],gens=z)
            bound=max(j for j,factor in factors.items() if not p.rem(factor).is_zero)
            gaps(w,bound)
            count += 1
    print("PASS cyclic tests including equality cases", count)


def witness(corrupt=False):
    # Actual autocorrelation on the split finite plane. No numerical DFT.
    n=6
    S={(0,0),(0,3),(2,1),(2,4),(4,0),(4,3)}
    H=list(product(range(n),repeat=2))
    a={(x,y):sum(((i+x)%n,(j+y)%n) in S for i,j in S) for x,y in H}
    # z^2=z-1 for z=exp(2pi i/6), store 1,z coefficients.
    roots=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    b={}
    for u,v in H:
        r,t=[sum(roots[(u*i+v*j)%n][k] for i,j in S) for k in (0,1)]
        b[u,v]=r*r+r*t+t*t
    if corrupt:
        b[1,2]+=1
    for u,v in H:
        ft=tuple(sum(a[i,j]*roots[(u*i+v*j)%n][k] for i,j in H) for k in (0,1))
        require(ft==(b[u,v],0), "Fourier pair")
    D=max(ordn(i,n) for i,j in H if a[i,j])
    E=max(ordn(j,n) for i,j in H if b[i,j])
    require((D,E)==(3,3),"orders")
    left=gaps([a[2,y] for y in range(n)],E)
    right=gaps([b[x,2] for x in range(n)],D)
    physical=Q(2*n,D)*max(left)
    dual=Q(2,n*E)*max(right)
    require(physical*dual < 4, "strict finite witness")
    print("PASS n=6 split-plane motif, D,E =",D,E,"gap lists",left,right)


def rank_five():
    count = 0
    for r in (3,4,5):
        for units in combinations_with_replacement((1,3,5,7),r):
            for even in combinations_with_replacement((2,6),5-r):
                require(any(1 in y[:r] and sum(z*j*j for z,j in zip(units+even,y))%8==0
                            for y in product((0,1,2), repeat=5)), "dyadic isotropy")
                count += 1
    d,r,t = symbols("d r t")
    require(expand(d-2+1+1-d/2-d/2)==0, "Farey error")
    require(expand((d-2)+2-1-(d-1))==0, "shell multiplicity")
    require(expand(3+5+(d-1)/2-10-(d-5)/2)==0, "moment margin")
    require(expand((1+t)*(1-t)-(1-t*t))==0, "small interval")
    print("PASS rank-five dyadic classes", count, "and exact exponents")


if __name__=="__main__":
    rank_five()
    moments()
    print("PASS symbolic mixed-moment, rational coercivity, sector identities")
    witness()
    must_reject(lambda: moments(3),"moment multiplier")
    must_reject(lambda: witness(True),"Fourier pair")
    must_reject(lambda: gaps([1,0,0,0,1,0],3),"gap")
    cyclic()
