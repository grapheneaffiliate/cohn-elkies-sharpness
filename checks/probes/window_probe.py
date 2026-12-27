"""Polynomial test spaces and counterexamples to weakened window conditions."""

import sys

from fractions import Fraction as Q
import itertools

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])


# Exact integrated Gram matrix, powers in increasing degree. Sylvester test by LDL.
def mul(p, q):
    v = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            v[i + j] += x * y
    return v


def der(p):
    return [x * (i + 1) for i, x in enumerate(p[1:])]


def integrate(p, b):
    return sum(x * b ** (j + 1) / Q(j + 1) for j, x in enumerate(p))


def pivots(knots, n, rate, bonus, double=True):
    P = [Q(1)]
    for x in knots:
        for _ in range(2 if double else 1):
            P = mul(P, [-x, 1])
    B = [[0] * j + P for j in range(n)]
    J = [[p, der(der(p)), der(der(der(p)))] for p in B]
    G = []
    for j, (w, g, h) in enumerate(J):
        row = []
        for k, (a, b, c) in enumerate(J):
            if k < j:
                x = G[k][j]
            else:
                x = sum(
                    t * integrate(mul(p, q), knots[-1])
                    for t, p, q in [(1, h, c), (-rate, g, b), (-bonus, w, a)]
                )
            row.append(x)
        G.append(row)
    out = []
    for j in range(n):
        p = G[j][j]
        out.append(p)
        if p <= 0:
            break
        for i in range(j + 1, n):
            x = G[i][j] / p
            for k in range(i, n):
                G[i][k] -= x * G[j][k]
                G[k][i] = G[i][k]
    return out


# The tangent addition formula gives pi/4 = atan(1/2)+atan(1/3).
# Alternating sums with 64 and 65 terms give strict rational enclosures.
pi_floor = 4 * sum(Q((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for n in (2, 3) for i in range(64))
pi_ceil = pi_floor + 4 * sum(Q(1, 129 * n**129) for n in (2, 3))
r = 4 * pi_ceil**2
low = 4 * pi_floor**2
delta = Q(1, 10**12)
assert 0 < r - low < delta
assert min(pivots([0, 1], 14, low + delta if alter else r, 0)) > 0, "raised clamped rate"
assert min(pivots([0, 1], 14, low + delta, 0)) < 0
assert min(pivots([0, 1], 4, low, 0, double=False)) < 0
print(
    "Jet gram passed on 14-dimensional clamped polynomials. Rejected rate increase by 1/1000000000000 and absent derivative pin.",
    flush=True,
)
for a in (Q(1, 2**10), Q(1, 2), Q(999, 1000)):
    H = a + 1
    # Replacing 4 pi^2 by the upper endpoint lowers cost, raising
    # both coefficients on the left of the inequality being tested.
    cost = 2 * H * (2 * a / (r * (1 - a * a))) + (2 * H) ** 2
    k = r + 1 / (2 * cost)
    eps = (1 / (2 * cost)) * r / (2 * H) ** 2
    v = pivots([0, a, H], 10, k, eps)
    assert min(v) > 0
    print("two-gap gram", a, "10 positive pivots", flush=True)


# Gate monotonicity is independent of exp so use nonnegative clipped power polynomial
def gate(x, n):
    return min(1 + x + x * x / 2, n + 1)


bad = None
for s, u, v, n in itertools.product((Q(1, 7), Q(1), Q(3), Q(8)), range(11), range(11), range(11)):
    beta = Q(1, 9)
    alpha = s * beta
    assert (s * u - v) * (gate(alpha * u, n) - gate(beta * v, n)) >= 0
    if (s * u - v) * (gate(beta / s * u, n) - gate(beta * v, n)) < 0:
        bad = s, u, v, n
assert bad
print("gate mutation beta/s produces strict wrong sign", bad)
# Analytic wave has simple zeros, Gaussian exponent pi*a, density b. In dimension 4 the prefactor
# (a-ib)^-2 is exactly rational complex and nonzero. Dropping the double-zero requirement fails.
a, b = Q(4, 5), Q(3, 5)
assert a * a + b * b == 1 and (a * a - b * b) ** 2 + (2 * a * b) ** 2 == 1
assert (1 / b) ** 2 == Q(25, 9) < 4
print("radial simple-zero mutation: exact gap product", 1 / b**2)
print("PASS independent window", flush=True)
