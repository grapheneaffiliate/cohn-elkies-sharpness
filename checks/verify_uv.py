"""Check the polynomial certificate directly in even and odd four-square counts.

U contains the even powers of the four-square series and V the odd ones.
B=U-V and C=2V. Rebuild the baseline from Jacobi's four-square counts,
independently of the Eisenstein and discriminant series used to generate it.
Requires only Python 3.10 or later and level4_dual.py.
"""
from math import comb
import level4_dual as gen

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def to_uv(x):
    h = len(x)-1
    y = [0]*(h+1)
    for i,b in enumerate(x):
        if b:
            a = b*2**i
            for j in range(h-i+1):
                y[i+j] += (-1)**j * a * comb(h-i,j)
    return y

def product(a,b,degree):
    """Exact truncated convolution, with no dependency on the generator."""
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(degree+1)]

def four_square_powers(N):
    """Return powers of u=U² and X=V²/u through t^(2N), where t=q².

    The quotient is an exact formal series because u[0]=1. Precomputing
    these two tables avoids a new convolution for every row entry.
    """
    M=2*N
    # r4(0)=1 and r4(k)=8 times the sum of divisors of k not divisible by 4.
    r=[1]+[0]*(2*M)
    for a in range(1,len(r)):
        if a%4:
            for j in range(a,len(r),a):
                r[j]+=8*a
    u=product(r[::2],r[::2],M)
    v=[0]+product(r[1::2],r[1::2],M-1)
    require(u[0]==1 and v[1]==64,'four-square initial terms')
    one=[1]+[0]*M
    up=[one]
    xp=[one]
    for i in range(1,N+1):
        up.append(product(u,up[-1],M))
        # Solve u * X^i = v * X^(i-1) by triangular substitution.
        rhs=product(v,xp[-1],M)
        x=[0]*(M+1)
        for j in range(i,M+1):
            x[j]=rhs[j]-sum(u[j-k]*x[k] for k in range(i,j))
        require(x[i]==64**i,'four-square quotient order')
        xp.append(x)
    return up,xp

def check_prefix(n,D,p,P,tables):
    """Compare the entire even prefix, including the endpoint j=2n."""
    require(len(p)==2*n+1 and p==p[::-1],'baseline symmetry')
    y=to_uv(p)
    require(y[0]==D and not any(y[1::2]),'baseline parity')
    up,xp=tables
    # Sum y[2i] U^(2n-2i) V^(2i) = u^n * sum y[2i] X^i.
    s=[sum(y[2*i]*xp[i][j] for i in range(min(j,n)+1)) for j in range(2*n+1)]
    require(product(up[n],s,2*n)==[D*z for z in P],'even prefix')

def check_uv(n,D,p,L,coeff,eta):
    h=2*n
    start=2*(n//3+1)
    P=to_uv(p)
    require(P[0]==D and not any(P[1::2]),'baseline parity')
    for t,a in enumerate([coeff,coeff[::-1]]):
        y=to_uv(a)
        S=[z-(L+t)*w for z,w in zip(y,P,strict=True)]
        require(y[0]==(L+t)*D,'origin')
        require(not any(S[:start]),'forbidden powers')
        require(min(S[1::2])>=0,'odd sign')
        # E4^n=(U^2+3V^2)^n. Coefficientwise S+H E4^n is nonnegative.
        # These are finite polynomial inequalities with integer arithmetic.
        powers=[comb(n,i)*3**i for i in range(n+1)]
        H=max([0]+[-(z//b) for z,b in zip(S[::2],powers,strict=True)])
        require(all(a+H*b>=0 for a,b in zip(S[::2],powers,strict=True)),'even majorant')
        require(H*960**n < (L+t)*D*eta,'small perturbation')

def main():
    N=125
    tables=four_square_powers(N)
    E4,delta=gen.base_series(2*N)
    b=gen.even_bernoulli(2*N)
    dims=[]
    controls=[]
    for n,a,P in gen.extremals(N,E4,delta):
        D,p=gen.polynomial(n,a)
        check_prefix(n,D,p,P,tables)
        if n in (1,3):
            continue
        eta,_=gen.tail(n,P,b)
        _,L,u=gen.algebra(n,D,p,eta)
        check_uv(n,D,p,L,u,eta)
        dims.append(8*n)
        if n==6:
            wrong_p=p.copy()
            wrong_p[1]+=1
            wrong_P=P.copy()
            wrong_P[2*n]+=1
            for row,profile,err in [(wrong_p,P,'baseline symmetry'),(p,wrong_P,'even prefix')]:
                try:
                    check_prefix(n,D,row,profile,tables)
                except ValueError as exc:
                    require(str(exc)==err,f'wrong control {exc}')
                    controls.append(err)
                else:
                    raise ValueError('baseline mutation accepted')
            for i,err in [(0,'origin'),(1,'forbidden powers'),(7,'odd sign'),(8,'small perturbation')]:
                bad=u.copy()
                bad[i]-=1+sum(abs(v) for v in u)*2**(4*n)
                try:
                    check_uv(n,D,p,L,bad,eta)
                except ValueError as exc:
                    require(str(exc)==err,f'wrong control {exc}')
                    controls.append(err)
                else:
                    raise ValueError('mutation accepted')
    require(dims==[16]+list(range(32,1001,8)),'coverage')
    require(len(controls)==6,'controls')
    print('PASS 125 symmetric baseline rows and all four-square coefficients through j=2n')
    print('PASS 123 pairs of integral polynomials, including all 121 candidate dimensions 32 through 992')
    print('REJECT',', '.join(controls))

if __name__ == '__main__':
    main()
