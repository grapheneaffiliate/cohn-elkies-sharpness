"""Exact finite checks in manuscript/lattice.tex. Requires Python 3 and SymPy."""
from fractions import Fraction as Q
from math import factorial
from sympy import Matrix, Rational, expand, symbols


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def reject(callback, label):
    try:
        callback()
    except ValueError as exc:
        require(str(exc)==label, "wrong rejection")
        print("PASS rejected",label)
        return
    raise RuntimeError("mutation accepted: "+label)


def product_series(a,b):
    require(len(a)==len(b),"inconsistent truncation")
    return [sum(x*y for x,y in zip(a,b[i::-1])) for i in range(len(a))]


def sigma(n,r):
    return sum(i**r for i in range(1,n+1) if n%i==0)


def eisenstein(last):
    return tuple([1]+[c*sigma(i,w-1) for i in range(1,last+1)]
                 for w,c in ((2,-24),(4,240),(6,-504)))


def positive_terms(change=False):
    N=50
    _,E,G=eisenstein(N)
    D0=[x-y for x,y in zip(product_series(E,product_series(E,E)),
                            product_series(G,G))]
    require(all(x%1728==0 for x in D0),"delta integrality")
    D=[x//1728 for x in D0]
    Dpow=[1]+[0]*N
    basis=[]
    positivity=0
    for m in range(1,126):
        k=4*m
        j=m//3
        # At stage m the ith column, starting at i=1, is E4^(m-3i) Delta^i.
        basis=[product_series(E,x) for x in basis]
        if m%3==0:
            Dpow=product_series(Dpow,D)
            basis.append(Dpow)
        require(len(basis)==j,"basis size")
        h=[0]+[sigma(n,k-1) for n in range(1,N+1)]
        bound=Q(0)
        for i,b in enumerate(basis,1):
            require(b[i]==1 and not any(b[:i]),"triangularity")
            val=-h[i]
            if change and k==24 and i==1:
                val+=1
            bound+=Q(abs(val)*3**(m-3*i)*2**i,i**(k//2))
            h=[t+x*val for t,x in zip(h,b)]
        require(not any(h[:j+1]), "elimination")
        require(all(t>0 for t in h[j+1:]),"positive head")
        require((N+1)**(k//2-1)>bound,"positive tail")
        positivity+=N-j
    print("PASS 125 weights, positive coefficients",positivity,
          "and 125 uniform tail inequalities")


def rank_rows(k,m):
    E2,E4,E6=eisenstein(m)
    rows=[]
    for a in range(3):
        for b in range(k//4+2):
            rem=k+2-2*a-4*b
            if rem<0 or rem%6:
                continue
            c=rem//6
            p=[1]+[0]*m
            for base,n in ((E4,b),(E6,c)):
                for _ in range(n):
                    p=product_series(p,base)
            prev=p
            for _ in range(a):
                prev,p=p,product_series(p,E2)
            rows.append(p+[a*val for val in prev[:m]])
    return Matrix(rows)


def ranks():
    for k,m,d in [(8,1,1728),(16,2,-1547934105600),
                  (24,3,676275262667734611551846400)]:
        mat=rank_rows(k,m)
        require(mat.det()==d,"full determinant")
    for k,m,drop,d in [(4,1,2,720),(12,2,2,497664)]:
        mat=rank_rows(k,m)
        mat.col_del(drop)
        require(mat.det()==d,"control determinant")
    require(rank_rows(12,1).rank()==3,"rootful rank 24")
    print("PASS rank reductions and both exceptional minors")


def witness(factor=6):
    # Columns are P(0),...,P(m), 6H(0),...,6H(2m-2).
    for k,m,p,h in [
        (4,1,[Rational(-21,5),Rational(-1,120)],[1]),
        (12,2,[Rational(-3587,910),Rational(-107,2730),Rational(-1,65520)],
             [1,Rational(1,156)])]:
        M=rank_rows(k,m)
        v=Matrix(p+[factor*x for x in h])
        require(h[0]>0 and p[-1]<0 and (M*v).is_zero_matrix,"exceptional witness")
    print("PASS d=8 and d=24 nonzero normalized null vectors")


def modular_identities(e2coeff=12):
    # u=2*pi*i. a0,a1,a2 refer to a(z),Da(z),D^2a(z).
    u,z,w,a0,a1,a2,e=symbols("u z w a0 a1 a2 e")
    # Terms on the transformed side after dividing by z^k, w=k-2.
    b0=a0/z**2
    b1=a1+w*a0/(u*z)
    b2=z**2*a2+(2*w+2)*z*a1/u+w*(w+1)*a0/u**2
    iv=(u*z*a2/2-u*b2/(2*z)+(w+1)*b1+
        w*(w+1)/24*(e*a0-(z*z*e+e2coeff*z/u)*b0))
    require(expand(iv)==0,"quasimodular correction")
    require(expand(u*z*a1-u*(z**2*a1+w*z*a0/u)/z+w*a0)==0,"dilation row")
    require(expand(u*z*a0/2-u*z**2*a0/(2*z))==0,"cusp row")
    n,p,H,k=symbols("n p H k")
    scale=4*n*p+2*k*H
    require(expand(n*scale/4+(k/2-1)*n*H-(n*n*p+(k-1)*n*H))==0,
            "scaled fourth row")
    print("PASS exact modular and dilation identities")


def expsmall(x,n=20):
    return sum((x**i)/factorial(i) for i in range(n+1))


def constants(c2=Q(9,100)):
    # Machin formula, alternating enclosures for the two arctangents.
    def atan(n,m):
        return sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(m))
    plo=Q(314,100)
    phi=Q(22,7)
    require(plo<16*atan(5,6)-4*atan(239,3)
            <16*atan(5,7)-4*atan(239,2)<phi,"pi")
    require(Q(173,100)**2<3 and expsmall(plo*Q(173,100))>200,"q radius")
    x=Q(1,200)
    require(240*x*(1+4*x+x*x)/(1-x)**5<2,"E4 supremum")
    require(24*x/(1-x)<Q(1,2),"Delta supremum")
    G=sum(Q((-1)**i,(2*i+1)**2) for i in range(4))
    require(G>Q(908,1000) and Q(9,8)-2*Q(908,1000)/phi<Q(548,1000),"sech average")
    require(2*phi*c2<expsmall(Q(-569,1000),19),"center log")
    require((Q(-569,1000)+Q(548,1000))/2<-Q(1,100),"center gap")
    require(4*phi*c2<expsmall(Q(13,100)),"tail log")
    # log 4 = 4 atanh(1/3)>4/3.
    require(Q(13,100)-Q(9,10)*Q(4,3)<-1,"tail margin")
    require(Q(4,3)/expsmall(Q(6))<Q(1,100),"tail probability")
    require(2/expsmall(Q(21,2))<Q(1,1000),"negative part")
    require(Q(9,100)*Q(4,3)>Q(1,1000),"tail absorption")
    # The seam is k=500. Replace e^(-250) by e^(-3) for a loose upper bound.
    require(Q(1,12)+Q(2,1000)<Q(43,500)<c2,"minimum gap")
    require(5-phi/2>3,"center exponent")
    require((16+Q(16,224))/(2*plo*expsmall(Q(3)))<Q(1,2),"strip mass")
    print("PASS rational q bounds, Mellin radius squared 9d/100 and high-rank seam")


if __name__=="__main__":
    constants()
    reject(lambda: constants(Q(91,1000)), "center log")
    modular_identities()
    ranks()
    witness()
    positive_terms()
    reject(lambda: modular_identities(6),"quasimodular correction")
    reject(lambda: positive_terms(True),"elimination")
    reject(lambda: witness(5),"exceptional witness")
