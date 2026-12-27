"""Exact rational interval check of the data in arXiv:2206.09876v3.

This external check is separate from the Lean proof of Li.finite_lower.
It reads only two hash-pinned plain text tables and executes no upstream code.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import factorial, isqrt, prod
from pathlib import Path
DATA = [
    (3, 53, 89, 18398089, '0f2d5a3224353a511911999a6c2e48d622abe0ad0341b87c8ba37418e605bbad'),
    (4, 30, 66, 12914461, '1cf6244abfacdf8a57eb7fcc4db16cde1c31b7f13bf429c11a93f4ba08ee16fa'),
]
D = 10**30

def require(p, msg):
    if not p:
        raise ValueError(msg)

def ceil(x):
    return -(-x.numerator // x.denominator)

def atan_bounds(n):
    xs = [F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(42)]
    return sum(xs), sum(xs[:-1])

def pi_bounds():
    # Machin identity. Both arctangents are taken in the first quadrant.
    l, u = atan_bounds(5)
    a, b = atan_bounds(239)
    s = 10**48
    return F(int((16*l-4*b)*s),s), F(ceil((16*u-4*a)*s),s)

def cos_table(m):
    l, u = pi_bounds()
    T = []
    for n in range(m//2+1):
        # Bound cos at the rational left endpoint by Taylor through degree 89.
        # Moving the argument by at most h costs at most h in absolute value.
        t = 2*n*l/m
        h = 2*n*(u-l)/m
        v = sum((-1)**i*t**(2*i)/factorial(2*i) for i in range(45))
        err = t**90/factorial(90)+h
        T.append(((v-err)*D//1, ceil((v+err)*D)))
    return T

def interval(w):
    x = F(w)*D
    return x//1, ceil(x)

def origin(d, q, s):
    if d == 3:
        require(s == '89/8*sqrt(89)' and q == 89, 'origin')
        # Floor of D q^(3/2) / 8.
        n = isqrt(q**3*D**2)//8
        require((8*n)**2 < q**3*D**2 < (8*n+8)**2, 'sqrt')
        return n, n+1
    require(F(s)==F(q*q,16), 'origin')
    return interval(s)

def read_data(archive,d,m,q,digest):
    raw=(archive/f'Mu_{d}_{m}_sqrt{q}.txt').read_bytes()
    require(sha256(raw).hexdigest()==digest, 'table digest')
    lines=raw.decode().splitlines()
    reps=literal_eval(lines[1].removeprefix('rep_index '))
    W={}
    for i,x in enumerate(reps):
        label,j,_,w=lines[i+2].split()
        require(label=='Mu' and i==int(j) and x not in W, 'row index')
        require(len(x)==d and tuple(sorted(x))==x and 0<=x[0]<=x[-1]<=m//2,'coordinates')
        # Each table entry is the entire orbit mass. At even m the
        # antipodal coordinate m/2 has one representative, like zero.
        count = factorial(d)//prod(factorial(a) for a in Counter(x).values())
        count *= 2**sum(2*y not in (0,m) for y in x)
        W[x] = origin(d,q,w) if not any(x) else interval(F(w)/count)
        require(W[x][0]>=0,'sign')
        if any(x) and sum(y*y for y in x)<q:
            require(W[x]==(0,0),'support')
    return W

def apply_axis(a,m,t):
    # Move the leading coordinate to the end. Each non-self-opposite
    # coordinate contributes the sum of its two conjugate characters.
    n = m//2+1
    stride=len(a)//n
    basis=[]
    for k in range(n):
        row=[]
        for j in range(n):
            p=j*k%m
            lo,hi=t[min(p,m-p)]
            factor=1 if 2*j in (0,m) else 2
            row.append((lo*factor,hi*factor))
        basis.append(row)
    out=[]
    for i in range(stride):
        column=a[i::stride]
        for row in basis:
            lo=hi=0
            for (b,c),(v,w) in zip(column,row):
                if b==c==0:
                    continue
                values=b*v,b*w,c*v,c*w
                lo+=min(values)
                hi+=max(values)
            out.append((lo//D,-(-hi//D)))
    return out

def checked(d,m,q,target,W):
    require(0<q<=m*m, 'size')
    a=[W[tuple(sorted(x))] for x in product(range(m//2+1),repeat=d)]
    t=cos_table(m)
    for _ in range(d):
        a=apply_axis(a,m,t)
    least=min(b for b,c in a)
    require(least>0, f'frequency positivity, min lower numerator {least}')
    lo,hi=a[0]
    den=m**d*D
    require(target*den<lo*10**8<=hi*10**8<(target+1)*den,'objective')
    print(f'PASS d={d} m={m} q={q} frequencies={m**d} reduced={len(a)} '
          f'min_lower={least}/{D} objective x 10^8 in ({target},{target+1})')
    try:
        require((target+1)*den<lo*10**8,'objective')
    except ValueError:
        print(f'REJECT d={d} increased objective')
    else:
        raise ValueError('mutation accepted')

def main():
    archive=Path(__file__).resolve().parent/'tables'
    for d,m,q,lb,digest in DATA:
        checked(d,m,q,lb,read_data(archive,d,m,q,digest))

if __name__=='__main__':
    main()
