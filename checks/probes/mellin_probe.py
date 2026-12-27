"""Reflected Mellin polynomials, finite ranks and large-rank strip margins."""

import sys

from fractions import Fraction as F
from math import prod, factorial

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])

# The tangent addition formula gives pi/4 = atan(1/2)+atan(1/3).
# Alternating sums with 64 and 65 terms give strict rational enclosures.
pi_floor = 4 * sum(F((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for n in (2, 3) for i in range(64))
pi_ceil = pi_floor + 4 * sum(F(1, 129 * n**129) for n in (2, 3))
P = F(3927, 1250)
assert F(157, 100) < pi_floor / 2 and pi_ceil < P


def edge(c):
    # t = (Im z)^2. Expand |v(1-v^2/5)|^2 - |c(1-v^2)|^2 for Re v = ±1/2.
    # Squaring real and imaginary parts gives the two quadratics below.
    v2 = [F(19, 20) ** 2, F(19, 50) + F(1, 25), F(1, 25)]
    w2 = [F(9, 16), F(5, 2), 1, 0]
    return [
        a / F(4) + b - c * c * u
        for a, b, u in zip(v2 + [0], [0] + v2, w2, strict=True)
    ]


assert edge(F(5, 8)) == [F(151, 25600), F(99, 3200), F(63, 1600), F(1, 25)]
assert edge(F(6, 8))[0] < 0
assert F(8, 5) * F(197, 196) ** 10 * F(373, 100) < F(157, 25)
assert F(7, 6) ** 4 < 2


def strip(k, r):
    num, den = r.as_integer_ratio()
    return F(prod(num * k + den * i for i in range(k)), (k * den) ** k)


def scale(n, a, Rmult):
    k = 4 * n
    r2 = 2 * (n // 3 + 1) * Rmult
    u = strip(k, F(3, 2)) * strip(k, F(7, 2))
    v = strip(k, F(1, 2)) * strip(k, F(5, 2))
    return ((P * r2 / k) ** k * u * u) / (strip(k, F(4)) * (F(373, 100) * a * v) ** 2)


def axis_poly(k, base, left):
    # divide through by all constant terms. For x=j/k+1/2 or +5/2
    # ratios are products of 1 + t/x^2 and 1 + t/(x+1)^2
    v = [1]
    for a in [base] * 10 + [
        F(1, (F(j, k) + x + (1 if left else 0)) ** 2) for j in range(k) for x in (F(1, 2), F(5, 2))
    ]:
        v = [y + a * z for y, z in zip(v + [0], [0] + v, strict=True)]
    return v


for h, A in [(20, F(41, 50)), (28, F(3)), (48, F(11, 2))]:
    v, w = axis_poly(h, A, True), axis_poly(h, F(1, 74), False)
    assert len(v) == len(w) == 11 + 2 * h and all(a <= b for a, b in zip(v, w, strict=True))
    bad = axis_poly(h, A * 10, True)
    assert any(a > b for a, b in zip(bad, w, strict=True))
    print("Mellin shape coefficients certified", h, len(v), "rejected x10 scale", flush=True)


def a(n):
    return F(41, 50) if n == 5 else F(3) if n < 12 else F(11, 2)


level = F(105, 100) if alter else F(10001, 10000)
ratios = {n: scale(n, a(n), level) for n in range(5, 125)}
exc = {n for n, r in ratios.items() if r >= 1}
assert exc == {6, 9}, "inflated Mellin radius"
peak = max(((r, n) for n, r in ratios.items() if n not in exc))
print(
    "scale exceptions",
    sorted(exc),
    "peak n",
    peak[1],
    "peak ppm interval",
    (peak[0] * 10**6 // 1, peak[0] * 10**6 // 1 + 1),
)
bad = scale(peak[1], a(peak[1]), F(105, 100))
assert bad >= 1
# Uniform all k>=500: log comparison via integral left/right sums.
# mean margin log Q+1 <= Q*e-1; endpoint = log(27/2) <= 3
e1 = sum(F(1, factorial(i)) for i in range(16))
e2 = e1 + F(17, 16 * factorial(16))
Q = F(99, 175) * F(5, 2) ** 5 * F(1, 2) * 4 / (F(3, 2) ** 6 * 27)
assert 9 * P / 50 < F(99, 175)
assert F(271, 100) < e1 < e2 < F(271829, 100000)
assert Q * F(271829, 100000) - 1 < -F(11, 500)
assert F(27, 2) < e1**3
assert e1**8 > 1024 and 500 * (-F(11, 500)) + 3 == -8
for k in (500, 501, 777, 1024):
    val = (9 * P / 50) ** k / strip(k, F(2)) * (strip(k, F(3, 2)) / strip(k, F(1, 2))) ** 2
    assert val < F(1, 1024)
    print("k", k, "normalized strip factor ppb upper", val * 10**9 // 1 + 1, flush=True)
print("PASS independent mellin", flush=True)
