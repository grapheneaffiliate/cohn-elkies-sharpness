"""Exact algebra and a 2 E8 witness for stationary-periodicity.md. Requires SymPy."""
from itertools import combinations, product
from sympy import Matrix, expand, eye, symbols, zeros


def require(condition, label):
    if not condition:
        raise ValueError(label)


def identity(a, b, label):
    require(expand(a-b) == 0, label)


def check_identities():
    a,b,u,v = symbols("a b u v", real=True)
    identity((a*u-b*v)**2, (u-v)*(a*a*u-b*b*v) + u*v*(a-b)**2,
             "Caccioppoli")
    # Energy loss for P=(I+Q)/2: ||z||^2-||Pz||^2
    # minus <z,(I-P)z> is (||z||^2-||Qz||^2)/4.
    identity(u*u-((u+v)/2)**2-u*(u-(u+v)/2), (u*u-v*v)/4, "lazy loss")
    t,r = symbols("t r", real=True)
    identity((r*u+t*v)**2-(r*u)**2, 2*r*t*u*v+t**2*v**2, "length expansion")
    # Errors in the distance difference to two fixed centers.
    x,y = symbols("x y")
    identity((x-a)**2-(x-b)**2-((y-a)**2-(y-b)**2),
             2*(b-a)*(x-y), "shell polarization")
    # Exact radial deficit along the chord at a vertex.
    identity((u-v)**2-u*u, v*v-2*u*v, "component covering")
    # PSD sandwich, 0 <= h <= M.
    h,m = symbols("h m")
    identity(m*h-h*h,h*(m-h),"spectral variance")
    # Tail summation used in the interior patch comparison.
    q = symbols("q")
    identity(1-q*(2-q),(1-q)**2,"geometric first moment")
    # Coefficientwise determinant curvature of a diagonal deformation.
    eig = symbols("s0:8")
    p = 1
    for z in eig:
        p = expand(p*(1+t*z))
    identity(2*p.coeff(t,2)-p.coeff(t,1)**2, -sum(z*z for z in eig),
             "log determinant Hessian")
    # Critical exponents in all dimensions (formal d).
    d = symbols("d")
    identity((1-d)+(d-2),-1,"nonlinear longitudinal loss")
    identity(2*(1-d)+d+(d-2),0,"scaled Cauchy bound")
    print("PASS exact local, energy, determinant and scaling identities")


def in_lattice(x):
    return len({n%2 for n in x}) == 1 and sum(x)%4 == 0


def root_set():
    # For |x|^2 <= 8 with common coordinate parity, an even nonzero x
    # has one or two coordinates of modulus 2. An odd x has all |x_i|=1.
    roots=set()
    for count in (1,2):
        for idx in combinations(range(8),count):
            for signs in product((-2,2),repeat=count):
                x = [0]*8
                for i,a in zip(idx,signs):
                    x[i]=a
                if in_lattice(x):
                    roots.add(tuple(x))
    roots.update(x for x in product((-1,1),repeat=8) if in_lattice(x))
    return roots


def check_witness(roots):
    require(all(in_lattice(v) and sum(x*x for x in v)==8 for v in roots), "contact")
    require(all(tuple(-x for x in v) in roots for v in roots), "balance")
    require(any(v[0]%2 for v in roots), "missing odd coset")
    require(all(sum(x*x for x in v)%8==0 for v in product(range(4),repeat=8)
                if in_lattice(v)), "norm gap")
    require(len(roots)==240,"contact count")
    # 2(e_i-e_{i+1}), 2(e_7+e_8) span 2D8 by the index test.
    E=eye(8)
    basis=[tuple(2*(E.row(i)-E.row(i+1))) for i in range(7)]
    basis.append(tuple(2*(E.row(6)+E.row(7))))
    require(set(basis) <= roots and abs(Matrix(basis).det())==2**9,"even span")
    require((1,)*8 in roots,"odd generator")
    # L contains 4Z^8 and has 256 residue classes modulo 4.
    cosets=[x for x in product(range(4),repeat=8) if in_lattice(x)]
    require(len(cosets)==256 and 4**8//len(cosets)==2**8,"covolume")
    require(sum(1 for x in cosets if x[0]%2)==128,"parity index")
    # A scaled right inverse test: R^T R for all 240 rank-one rows in
    # the coordinates of a symmetric matrix (off-diagonals counted twice).
    idx=[(i,j) for i in range(8) for j in range(i,8)]
    R=Matrix([[v[i]*v[j]*(1 if i==j else 2) for i,j in idx] for v in sorted(roots)])
    B=zeros(36)
    for i,(a,b) in enumerate(idx):
        for j,(c,d) in enumerate(idx):
            if a==b and c==d:
                B[i,j]=192*(1+2*int(a==c))
            elif i==j:
                B[i,j]=4*192
    require(R.T*R==B,"fourth tensor")
    require(B.rank()==36,"perfection")
    print("PASS 2E8 scaled witness: 240 balanced contacts, rank 36, full generation and norm gap")


def expect_rejection(roots, reason):
    try:
        check_witness(roots)
    except ValueError as exc:
        require(str(exc)==reason, "unexpected rejection "+str(exc))
        print("PASS reject "+reason)
        return
    raise RuntimeError("accepted corrupted root witness")


if __name__ == "__main__":
    check_identities()
    roots=root_set()
    check_witness(roots)
    expect_rejection(roots - {(1,)*8}, "balance")
    expect_rejection({v for v in roots if v[0]%2==0}, "missing odd coset")
    expect_rejection(roots | {(2,)+(0,)*7}, "contact")
