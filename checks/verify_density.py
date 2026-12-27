"""Exact algebra for clamped blocks and the zero density inequality in Section 6."""

from fractions import Fraction as Q

from sympy import cancel, diff, expand, pi, summation, symbols


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reject(call, message):
    try:
        call()
    except ValueError as exc:
        require(str(exc) == message, "unrelated failure")
        print("PASS rejected", message)
    else:
        raise RuntimeError("accepted " + message)


def block_check(*, residual_sign=1):
    # Work with one real component. Adding the two identities handles complex g.
    G, g, dg, w = symbols("G g dg w", real=True)
    energy = g**2 + w**2 * G**2
    defect = dg**2 - w**2 * g**2
    residual = dg + residual_sign * w**2 * G

    def derivative(expr):
        return diff(expr, G) * g + diff(expr, g) * dg

    # Gg vanishes at both ends, so its derivative integrates to zero.
    require(expand(residual**2 - defect + w**2 * (2*g**2 - energy)
                   - 2*w**2 * derivative(G*g)) == 0, "altered residual sign")
    require(expand(derivative(energy) - 2*g*residual) == 0, "energy derivative")

    M, eta, ell, D, R, p, q = symbols("M eta ell D R p q", positive=True)
    # ell <= 1-eta on the short interval.
    require(expand(1 - ell**2 - 2*ell*eta - (1-ell)**2 - 2*ell*(1-ell-eta)) == 0,
            "short interval average")
    require(expand(4*p**2 + 4*q**2/3 - (p+q)**2 - (3*p-q)**2/3) == 0,
            "energy propagation")
    bound = 4*M*D/(w**2*eta) + 2*M**2*R/3 + (D-R)/w**2
    budget = M/(9*eta) + 2*M**2/3
    # Both terms are nonnegative for w = 2 pi > 6, M >= 1 and 0 <= R <= D.
    slack = (2*M**2/3 - 1/w**2)*(D-R) + M*D/eta*(Q(1, 9)-4/w**2)
    require(expand(budget*D - bound - slack) == 0, "block defect budget")
    gain = 18*eta/(M*(1+6*M*eta))
    require(cancel(gain*budget - 2) == 0, "block gain")
    # The two lower bounds apply on M eta <= 1 and M eta >= 1 respectively.
    for scale, margin in [(eta/M, 6*(1-M*eta)), (1/M**2, M*eta-1)]:
        require(cancel(7*gain/(18*scale) - 1 - margin/(1+6*M*eta)) == 0,
                "order of block gain")


def cosine_data(modes, ell, left, right):
    # g = sum c cos(n pi t) on an interval of length ell, 0 <= t <= 1.
    # Distinct positive frequencies have mean zero and are orthogonal.
    require(len({n for n, c in modes if n > 0}) == len(modes), "cosine frequencies")
    require(sum(c for n, c in modes) == left and
            sum((-1)**n*c for n, c in modes) == right, "cosine endpoints")
    moment = sum(c*Q((-1)**n-1, n**2) for n, c in modes)
    require(moment == 0, "altered cosine mode violates first moment")
    # The primitive has sine coefficients c ell/(n pi).
    mass = sum(c**2 for n, c in modes)*ell/2
    defect = pi**2 * sum(((n/ell)**2-4)*c**2 for n, c in modes)*ell/2
    residual = pi**2 * sum((4*ell/n - n/ell)**2*c**2 for n, c in modes)*ell/2
    return mass, defect, residual


def cosine_check():
    M, eta, ell = symbols("M eta ell", positive=True)
    mass, defect, residual = cosine_data([(2, Q(1))], ell, 1, 1)
    total = (M-1)*mass.subs(ell, 1) + mass.subs(ell, 1-eta)
    ratio = ((M-1)*defect.subs(ell, 1) + defect.subs(ell, 1-eta))/total
    require(cancel(ratio - 4*pi**2*eta*(2-eta)/((1-eta)*(M-eta))) == 0,
            "short cosine quotient")
    # M >= 2 and eta <= 1/M give eta <= 1/2 and eta <= M/4.
    slack = 4*(1-eta)*(M/4-eta) + M*(1-2*eta)
    require(expand(4*(1-eta)*(M-eta) - M*(2-eta) - slack) == 0,
            "short cosine upper bound")

    # The two intervals of lengths 1/2 and 1 with amplitude 1+2i.
    X, D, R = (5*(expr.subs(ell, Q(1, 2)) + expr.subs(ell, 1))
               for expr in (mass, defect, residual))
    require((X, D, R) == (Q(15, 4), 15*pi**2, 45*pi**2/4), "two clamped intervals")
    require(D > 18*Q(1, 2)/(2*(1+6*2*Q(1, 2))) * X, "two-interval gain")


def ramp_check(*, last_mode=3):
    # The first interval carries zero. On the remaining N unit intervals
    # the cosine coefficients below join j to j+1, starting at zero.
    j, N, M = symbols("j N M", integer=True)
    modes = [(1, Q(1, 16)), (2, j+Q(1, 2)), (last_mode, -Q(9, 16))]
    mass, defect, _ = cosine_data(modes, Q(1), j, j+1)
    X = summation(mass, (j, 0, N-1))
    D = summation(defect, (j, 0, N-1))
    require(expand(X - N*(128*N**2+91)/768) == 0, "cosine mass")
    require(expand(D - 201*N*pi**2/256) == 0, "cosine defect")
    require(cancel(D/X - 603*pi**2/(128*N**2+91)) == 0, "cosine quotient")
    slack = 1445*(M-2)**2 + 1684*(M-2) + 1092
    require(expand(16*(128*(M-1)**2+91) - 603*M**2 - slack) == 0,
            "cosine upper bound")


def sector_check():
    k, h, pi, u, v, a, b = symbols("k h pi u v a b", positive=True)
    r = pi**2 / (2 * h)
    p = k * h / pi**2
    require(
        cancel(r**2 - (r - k)**2 - (pi * u)**2 - pi**2 * (k / h * (1 - p) - u**2)) == 0,
        "single density",
    )
    require(cancel((k / h * (1 - p)) * (h / k * (1 - p)) - (1 - p)**2) == 0,
            "paired rates")
    require(cancel((u / a) * (v / b) - u * v / (a * b)) == 0, "multiplicities")
    # In units of pi, these are the two extremal rates and the two densities.
    den = a**2 + b**2
    require(cancel(a * a / den + b * b / den - 1) == 0, "Gaussian-cosine pair")
    require(cancel((a / (a / den)) * (1 - a**2 / den) - b**2) == 0,
            "tight first direction")


def witness(a, b, *, inflation=Q(0), flip=False):
    # exp(-pi a t) cos(pi b t), 0<a,b, a^2+b^2=1.
    require(a > 0 and b > 0 and a**2 + b**2 == 1, "normalization")
    r = 1 / (2 * a)
    cosine, sine = 1 - 2 * a**2, 2 * a * b
    if flip:
        cosine = -cosine
    require(cosine**2 + sine**2 == 1 and sine > 0, "direction")
    require((r - a) * cosine + b * sine == r, "wrong angle quadrant")
    require(a**2 + (b + inflation) * b <= 1, "increased zero density")
    require(a**2 + b * b == 1, "rate equality")


def main():
    block_check()
    cosine_check()
    ramp_check()
    sector_check()
    witness(Q(3, 5), Q(4, 5))
    witness(Q(4, 5), Q(3, 5))
    print("PASS block gain 18 eta/[M(1+6 M eta)], both upper bounds and a two-interval witness")
    print("PASS paired zero density identity and tight acute and obtuse witnesses")
    reject(lambda: block_check(residual_sign=-1), "altered residual sign")
    reject(lambda: ramp_check(last_mode=5), "altered cosine mode violates first moment")
    reject(lambda: witness(Q(4, 5), Q(3, 5), flip=True), "wrong angle quadrant")
    reject(lambda: witness(Q(4, 5), Q(3, 5), inflation=Q(1, 5)), "increased zero density")


if __name__ == "__main__":
    main()
