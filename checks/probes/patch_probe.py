"""Independent exact finite-window attack on the buffered threshold in one_patch.
E7 is the perpendicular section x_7=x_8 in E8. Every finite patch is on
the exact even grid, yet the lattice has covolume sqrt(2). The unbuffered
finite density comparison is expected to fail for radii just beyond a shell.
"""

import sys

from fractions import Fraction as Q
from math import comb, prod, isqrt
from collections import Counter

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])


# atan(1/2)+atan(1/3)=pi/4
L = 4 * sum(Q((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for n in (2, 3) for j in range(16))
U = L + 4 * sum(Q(1, 33 * n**33) for n in (2, 3))
pi0, pi1 = Q(31415, 10000), Q(3927, 1250)
assert pi0 < L < U < pi1
# Show that u=B_7(1)^(1/7) is strictly between 1/2 and sqrt 2.
assert (1 / Q(2)) ** 7 * 16 * pi1**3 / 105 < 1


# Explicit real radial Schwartz test at sqrt(2). With z=9|x|^2/4, let
# f(x)=p(z) exp(-z), p=(9-2z)(9-z)^2(5+z+z^2). For alpha=9/(4pi),
# FT on exp(-pi*alpha|x|^2)z^j contributes alpha^(-7/2) exp(-y) j! L_j^(5/2)(y),
# y=pi|xi|^2/alpha. Check 32 times the transformed polynomial by integers.
def mul(p, q):
    a = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            a[i + j] += x * y
    return a


p = mul(mul([9, -2], mul([9, -1], [9, -1])), [5, 1, 1])
q = [
    (-1) ** i
    * sum(
        p[j] * comb(j, i) * 2 ** (5 - j + i) * prod(7 + 2 * k for k in range(i, j))
        for j in range(i, 6)
    )
    for i in range(6)
]
assert q == [37764, 34380, -8880, 4672, -1024, 64]


# Split y=8t, t>=0 at t=1 and recursively map each half-ray back to t>=0 by
# t->t/(1+t), t->1+t. Nonnegative coefficients give a global certificate.
def positive(v, remaining=32):
    assert remaining > 0
    if min(v) >= 0 and v[0] > 0:
        return 1
    assert v[0] > 0 and v[-1] > 0
    low = [sum(v[j] * comb(5 - j, i - j) for j in range(i + 1)) for i in range(6)]
    high = [sum(v[j] * comb(j, i) for j in range(i, 6)) for i in range(6)]
    return positive(low, remaining - 1) + positive(high, remaining - 1)


intervals = positive([v * 8**j for j, v in enumerate(q)])
ratio2 = Q(32 * p[0], q[0]) ** 2 * (9 / (4 * pi0)) ** 7
assert ratio2 < 1
print(
    "E7 explicit auxiliary test, Fourier positive on",
    intervals,
    "subintervals, squared ratio upper",
    ratio2,
    flush=True,
)

# E7 points are (z1+k/2,...,z6+k/2,z7+k/2,z7+k/2), k in {0,1},
# sum_1^6 z_i even. Norm square is even and the conditions define an
# additive group, so all squared distances are even. DP counts by exact
# shell and parity without prepackaged theta data.
M = 8192
N = 8 * M


def words(k):
    a = [[0] * (N + 1) for _ in range(2)]
    a[0][0] = 1
    bound = isqrt(N) + 1
    for j in range(7):
        w = 2 if j == 6 else 1
        v = Counter(
            (w * (2 * z + k) ** 2, 0 if j == 6 else z % 2)
            for z in range(-bound, bound + 1)
            if w * (2 * z + k) ** 2 <= N
        )
        b = [[0] * (N + 1) for _ in range(2)]
        for parity in range(2):
            active = [(i, n) for i, n in enumerate(a[parity]) if n]
            for (s, r), m in v.items():
                y = b[parity ^ r]
                for i, n in active:
                    if i + s > N:
                        break
                    y[i + s] += n * m
        a = b
    assert all(i % 8 == 0 for i, t in enumerate(a[0]) if t)
    return a[0][::8]


A = [x + y for x, y in zip(words(0), words(1), strict=True)]
assert A[:4] == [1, 126, 756, 2072]
C = 1
excess = []
for n in range(1, M + 1):
    C += A[n]
    # Radius 2n<R^2<2n+2 is strictly outside the included shell.
    r2 = Q(2 * n) + Q(1, 2 * n)
    lo = (16 * pi0**3 / 105) ** 2 * r2**7 / 2
    hi = (16 * pi1**3 / 105) ** 2 * r2**7 / 2
    if C * C > hi:
        excess.append((n, C, C * C / hi))
    # Actual padding is 16u>8, so using floor(R)+8 gives a strict lower bound.
    floor = isqrt(2 * n)
    padded = (16 * pi0**3 / 105) ** 2 * (floor + 8) ** 14 / 2
    threshold = lo if alter else padded
    assert C * C < threshold, "removed patch buffer"
assert len(excess) == M and excess[-1][0] == M
n, C, rat = excess[-1]
print(
    "E7 shells",
    M,
    "all pass padded exclusion; unpadded mutation fails at",
    len(excess),
    "radii, last n",
    n,
    "count",
    C,
    "squared excess ppm lower",
    ((rat - 1) * 10**6) // 1,
    flush=True,
)
print("PASS independent patch", flush=True)
