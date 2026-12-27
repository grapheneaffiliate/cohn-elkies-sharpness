"""Exact finite identities and adversarial controls for the displacement criterion."""
from dataclasses import dataclass, replace
from itertools import product
from sympy import I, Rational, conjugate, expand, symbols


def check(value, message):
    if not value:
        raise ValueError(message)


def sq(x):
    return expand(x * conjugate(x))


def residue(x, message):
    check(expand(x) == 0, message)


def identities():
    # For centered moments a,b and raw cross moment c, eliminate the
    # centered Gram determinant to expose the two nonnegative remainders.
    x, y, u, v, s, t, r = symbols("x y u v s t r", real=True)
    a, b, c = x + I*y, u + I*v, s + I*t
    A, B = sq(a), sq(b)
    det = (1-A)*(1-B)-sq(c-a*conjugate(b))
    # Alternative determinant certificate with a scalar gap.
    # Let m=Re(c*conj(a)*b), r=|c|, S=A+B.
    m = expand((c*conjugate(a)*b+conjugate(c)*a*conjugate(b))/2)
    residue((1-r)*(1+r-A-B)
            - (det + r*(A+B)-2*m + sq(c)-r*r), "two-vector identity")
    residue(r*(r*(A+B)-2*m) - sq(r*a-c*b) - (r*r-sq(c))*B,
            "two-vector square")

    # Expansion of |1 - sum_i conj(mean_i) f_i|^2, per index and
    # per unordered pair. E f_i=a and E(f_i conj(f_j))=c_ij.
    f, g = symbols("f g", real=True)
    z = f+I*g
    residue(sq(1-conjugate(a)*z)-1
            + (conjugate(a)*z+a*conjugate(z))-A*sq(z), "diagonal")
    p, q = symbols("p q", real=True)
    w = p+I*q
    residue(sq(conjugate(a)*z+conjugate(b)*w)
            - A*sq(z)-B*sq(w)
            - (conjugate(a)*b*z*conjugate(w)+a*conjugate(b)*conjugate(z)*w),
            "cross term")

    # Polarization in one real coordinate. Summation covers all d.
    residue((x-u)**2-(x-v)**2-(2*x*(v-u)+u*u-v*v), "polarization")
    print("PASS symbolic two-vector bound, Bessel terms and polarization")


@dataclass(frozen=True)
class Record:
    points: tuple
    anchors: tuple
    rows: tuple
    bound: object


def phases(points, anchors):
    return tuple(tuple(I**(sum((x-y)**2 for x,y in zip(point, anchor)) % 4)
                       for point in points) for anchor in anchors)


def validate(record):
    pts, anc, rows, threshold = (record.points, record.anchors, record.rows, record.bound)
    check(len(pts) > 0 and len(anc) > 1 and len(set(anc)) == len(anc), "empty or repeated")
    d = len(pts[0])
    check(d > 0 and all(len(p) == d and all(type(t) is int for t in p) for p in pts+anc),
          "invalid dimension or coordinates")
    check(set(anc) <= set(pts) and len(set(pts)) == len(pts), "unrealized sample")
    check(rows == phases(pts,anc), "phase mismatch")
    check(threshold.is_Rational and Rational(1,2) < threshold <= 1, "strict threshold")
    for row in rows:
        check(sq(sum(row)/len(row)) >= threshold, "anchor concentration")
    for a,b in product(rows, repeat=2):
        corr = sum(x*conjugate(y) for x,y in zip(a,b))/len(pts)
        check(sq(corr) >= (2*threshold-1)**2, "displacement bound")


def reject(record, expected):
    try:
        validate(record)
    except ValueError as err:
        check(str(err) == expected, "wrong rejection")
        return
    raise ArithmeticError("accepted mutation")


def main():
    identities()
    # A finite cloud in dimension 5, with both even and odd coordinates.
    pts = ((0,0,0,0,0),(2,0,0,0,0),(0,2,0,0,0),(1,0,0,0,0))
    anc = (pts[0],pts[-1])
    case = Record(pts,anc,phases(pts,anc),Rational(5,8))
    validate(case)
    reject(replace(case,bound=Rational(5,8)+Rational(1,10**50)), "anchor concentration")
    reject(replace(case,rows=(case.rows[1],case.rows[0])), "phase mismatch")
    cut = (pts[0],pts[-1])
    rows = phases(cut, cut)
    check(all(sq(sum(row)/2) == Rational(1,2) for row in rows), "boundary means")
    check(sum(a*conjugate(b) for a,b in zip(*rows)) == 0, "boundary correlation")
    reject(Record(cut,cut,rows,Rational(1,2)), "strict threshold")
    print("PASS genuine 5D integer phase witness at 5/8, 3 rejected mutations, orthogonal boundary")

    # Sharp finite Bessel example, with distinct unit characters.
    sample = [1,1,1,-1]
    cols = [[I**(k*j) for j in range(4)] for k in range(4)]
    for k,j in product(range(4),repeat=2):
        check(sum(a*conjugate(b) for a,b in zip(cols[k],cols[j])) == 4*int(k==j),
              "nonorthogonal character table")
    check(all(sq(sum(a*b for a,b in zip(sample,col))/4)==Rational(1,4)
              for col in cols), "energy")
    print("PASS exact Bessel saturation, 4 terms of squared size 1/4")


if __name__ == "__main__":
    main()
