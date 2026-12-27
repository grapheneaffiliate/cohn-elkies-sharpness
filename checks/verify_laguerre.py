"""Exact sign obstruction for radial Gaussian polynomials in dimension 1,000.

For t=pi*r^2 use the probability measure Gamma(500,1). Two strictly
positive rational formulas integrate through degrees 59 and 97.
The recurrence only selects nodes. Every moment is checked directly.
"""
from fractions import Fraction as Q
from math import comb, prod


class CertificateError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CertificateError(message)


def rejected(action, reason):
    try:
        action()
    except CertificateError as error:
        require(str(error) == reason, "unrelated failure")
        print("PASS rejected", reason)
    else:
        raise CertificateError("accepted " + reason)


def recurrence(n, y, scale):
    """A monic Laguerre recurrence in the integer coordinate y=scale*t."""
    previous, current = 0, 1
    for j in range(n):
        previous, current = current, (
            (y - scale * (500 + 2 * j)) * current
            - j * (499 + j) * scale**2 * previous
        )
    return current


def select(n, scale):
    """Bracket sign changes, then refine each pair by exact bisection."""
    require(scale > 0 and (scale & (scale - 1)) == 0, "non-dyadic scale")
    nodes = []
    last = recurrence(n, 0, 1)
    for t in range(1, 1001):
        value = recurrence(n, t, 1)
        if value * last < 0:
            lo, hi = (t - 1) * scale, t * scale
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if last * recurrence(n, mid, scale) > 0:
                    lo = mid
                else:
                    hi = mid
            nodes.extend([lo, hi])
        last = value
    require(len(set(nodes)) == len(nodes) == 2 * n, "wrong number of nodes")
    return nodes


def moments(count, scale):
    result = [1]
    for j in range(count - 1):
        result.append(result[-1] * (500 + j) * scale)
    return result


def construct(nodes, scale):
    """Integrate Lagrange cardinal polynomials by synthetic division."""
    polynomial = [1]
    for x in nodes:
        polynomial = [a - x * b for a, b in zip([0] + polynomial, polynomial + [0])]
    mu = moments(len(nodes), scale)
    weights = []
    for x in nodes:
        coefficient, integral = 1, mu[-1]
        for j in range(len(nodes) - 1, 0, -1):
            coefficient = polynomial[j] + x * coefficient
            integral += mu[j - 1] * coefficient
        require(polynomial[0] + x * coefficient == 0, "division remainder")
        weights.append(Q(integral, prod(x - y for y in nodes if y != x)))
    return weights


def certify(degree, scale, minimum, nodes, weights):
    """Direct monomial verification. No assumption about the construction."""
    require(len(nodes) == len(weights) == len(set(nodes)) == degree + 1,
            "missing or repeated node")
    require(all(type(x) is int for x in nodes) and all(type(w) is Q for w in weights),
            "inexact inputs")
    require(min(nodes) >= scale * minimum, "node below threshold")
    require(min(weights) > 0, "nonpositive weight")
    for j in range(degree + 1):
        total = sum(w * x**j for w, x in zip(weights, nodes))
        require(total == scale**j * prod(range(500, 500 + j)), "wrong gamma moment")


def laguerre(j):
    """Return the coefficients of L_j^499(2t) / L_j^499(0)."""
    return [Q((-2)**i * comb(j, i), prod(range(500, 500 + i))) for i in range(j + 1)]


def mean(polynomial):
    return sum(c * m for c, m in zip(polynomial, moments(len(polynomial), 1)))


def check_witness():
    for j in range(1, 98, 2):
        p = laguerre(j)
        require(p[0] == 1 and mean(p) == -1, "odd Laguerre moment")
    cubic = [a - b for a, b in zip(laguerre(1) + [0, 0], laguerre(3))]
    require(cubic == [0, Q(4, 500), Q(-12, 500 * 501), Q(8, 500 * 501 * 502)],
            "wrong cubic")
    require(mean(cubic) == 0 and cubic[0] == 0, "cubic constraints")
    # P(t)/t has positive constant term and nonnegative linear plus
    # quadratic part at every t >= 753.
    require(cubic[1] > 0 and cubic[3] > 0 and cubic[2] + 753 * cubic[3] == 0,
            "cubic tail")
    print("PASS 49 normalized odd Laguerre means and nonzero cubic witness")


def main():
    check_witness()
    for degree, scale, cutoff, bound in ((59, 1, Q(327), 104), (97, 256, Q(36707, 128), 91)):
        nodes = select((degree + 1) // 2, scale)
        weights = construct(nodes, scale)
        certify(degree, scale, cutoff, nodes, weights)
        require(Q(min(nodes), scale) == cutoff and bound * Q(22, 7) < cutoff, "radius scaling")
        print("PASS degree", degree, "positive nodes", len(nodes),
              "minimum", cutoff, "required R squared above", bound)
    # The integer-grid version of the 98-node construction is not positive.
    coarse = select(49, 1)
    rejected(lambda: certify(97, 1, Q(286), coarse, construct(coarse, 1)),
             "nonpositive weight")
    rejected(lambda: certify(97, scale, cutoff, nodes[:-1], weights[:-1]),
             "missing or repeated node")
    # Transfer weight, preserving positivity and the constant moment.
    delta = weights[0] / 2
    shifted = [weights[0] - delta, weights[1] + delta] + weights[2:]
    rejected(lambda: certify(97, scale, cutoff, nodes, shifted), "wrong gamma moment")
    # The analytic degree estimate holds whenever m/a <= 12/125.
    ratio = Q(43, 250) * Q(22, 7)
    require(0 < ratio < 1 and (1 - ratio)**2 > 4 * Q(12, 125) * ratio,
            "degree margin")
    sharp = Q(9, 50) * Q(22, 7)
    require(0 < sharp < 1 and (1 - sharp)**2 - 4 * Q(1, 12) * sharp == Q(1, 30625),
            "nine percent radius")
    print("PASS uniform margins at m/a = 12/125 and m/a = 1/12")


if __name__ == "__main__":
    main()
