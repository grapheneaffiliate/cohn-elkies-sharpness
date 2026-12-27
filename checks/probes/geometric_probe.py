"""Doubled E8 and Golay coordinates, active frequencies and minimal vectors."""

import sys

from itertools import combinations, product
from math import gcd, prod
from collections import Counter
from pathlib import Path
from ast import literal_eval

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])

# doubled eight-dimensional model, explicit integer generators corresponding to ExEight.generators.
d = 8
rows = (
    [[1] * 8]
    + [[2 * (int(i == j) - int(j == 7)) for j in range(8)] for i in range(1, 7)]
    + [[0] * 7 + [4]]
)
assert prod(a[i] for i, a in enumerate(rows)) == 2**8


def index(v):
    return sum((x % 4) * 4**i for i, x in enumerate(v))


# Since 4Z^8 lies in the span, these are exactly the congruence classes.
G = {(0,) * 8}
for u in rows:
    G = {tuple((a + b * h) % 4 for a, b in zip(g, u, strict=True)) for g in G for h in range(4)}
assert len(G) == 256


def sq(x):
    return sum(a * a for a in x)


def lifts(g):
    return product(*[(0,) if not i else ((-2, 2) if i == 2 else (i if i == 1 else -1,)) for i in g])


roots = [v for g in G for v in lifts(g) if 0 < sq(v) <= 8]
assert Counter(map(sq, roots)) == {8: 240}
assert all(sum(v[j] for v in roots) == 0 for j in range(8))
assert all(
    sum(v[i] * v[j] for v in roots) == (240 if i == j else 0) for i in range(8) for j in range(8)
)
assert {abs(sum(a * b for a, b in zip(u, v, strict=True))) for u in roots for v in roots} == {
    0,
    4,
    8,
}


def dft4(g):
    a = [(0, 0)] * 65536
    for v in g:
        a[index(v)] = (1, 0)
    for i in range(8):
        s = 4**i
        for b in range(0, len(a), 4 * s):
            for m in range(b, b + s):
                (p, P), (q, Q), (r, R), (t, T) = a[m : m + 4 * s : s]
                a[m], a[m + s], a[m + 2 * s], a[m + 3 * s] = (
                    (p + q + r + t, P + Q + R + T),
                    (p - r + Q - T, P - R - q + t),
                    (p - q + r - t, P - Q + R - T),
                    (p - r - Q + T, P - R + q - t),
                )
    return a


y = dft4(G)
assert Counter(y) == {(0, 0): 65280, (256, 0): 256}
assert {i for i, t in enumerate(y) if t != (0, 0)} == set(map(index, G))
assert gcd(*(sq(x) for x in G)) == 8
# Remove one nonzero class: density drops only 1/256. Every difference class survives, all frequencies become live.
J = G - {min(x for x in G if any(x))}
bad = dft4(J)
assert (0, 0) not in bad
assert {tuple((u - v) % 4 for u, v in zip(x, y, strict=True)) for x in J for y in J} == G
assert 8 * 8 == 4 * 4**2 and 8 * 1 < 4 * 4**2
print(
    "E8 256 classes, 240 roots, exact spectral active classes 256/65536. Mutation 255 classes: differences unchanged, frequencies 65536/65536.",
    flush=True,
)
# systematic binary matrix used by the actual Lean model
src = Path("Lean/Sharpness/ExGolay.lean").read_text()
checks = literal_eval(
    src.split("def rows :")[1].split(":=")[1].split("def syndrome")[0].strip().replace("!", "")
)


def code(checks):
    b = [sum(1 << i for i in t) for t in checks]
    return {
        u + sum((((u & v).bit_count() & 1) << (12 + j)) for j, v in enumerate(b))
        for u in range(4096)
    }


if alter:
    checks[0].remove(0)
C = code(checks)
assert Counter(v.bit_count() for v in C) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, (
    "Golay parity bit"
)


# ±4 on two coordinates; ±2 on octad with even number of negative signs; odd case flip a sign of ±1 by adding or subtracting 4.
# For raw z_i = k + 2w_i, k=0,1, we need sum z_i = 4k mod8, w mod2 in the Golay code.
def validate(v):
    k = v[0] % 2
    if any(i % 2 != k for i in v):
        return False
    mask = sum(((i - k) // 2 % 2) << j for j, i in enumerate(v))
    return mask in C and sum(v) % 8 == 4 * k


def shell():
    for i, j in combinations(range(24), 2):
        for a, b in product((-4, 4), repeat=2):
            v = [0] * 24
            v[i], v[j] = a, b
            yield 0, v
    for c in C:
        if c.bit_count() == 8:
            support = [j for j in range(24) if c >> j & 1]
            for signs in range(128):
                pat = signs + ((signs.bit_count() & 1) << 7)
                v = [0] * 24
                for i, j in enumerate(support):
                    v[j] = 2 - 4 * ((pat >> i) & 1)
                yield 1, v
        for i in range(24):
            v = [1 - 2 * ((c >> j) & 1) for j in range(24)]
            v[i] *= -3
            yield 2, v


types = Counter()
sums = [0] * 24
diag = [0] * 24
moment = [0] * 24
points = set()
for t, v in shell():
    assert validate(v) and sq(v) == 32
    points.add(bytes(i + 4 for i in v))
    types[t] += 1
    for j, i in enumerate(v):
        sums[j] += i
        diag[j] += i * i
        moment[j] += i * v[0]
assert types == {0: 1104, 1: 97152, 2: 98304}
assert len(points) == 196560
assert not any(sums) and set(diag) == {196560 * 32 // 24} and moment == [diag[0]] + [0] * 23
assert all(bytes(8 - i for i in v) in points for v in points)
# Each word for a fixed parity has 2^24 lifts mod8 and the sum cuts this exactly in half.
assert len(C) * 2 * 2**23 * 8**12 == 8**24
# low-norm exclusions: a 4-unit odd lift costs 8 more than the all ±1 baseline.
# ±1 alone fails the sum condition, and an even lift below 32 cannot use an octad or two |4|s.
assert all((24 - 2 * w.bit_count()) % 8 != 4 for w in C)
assert all(not validate([v] + [0] * 23) for v in (4, -4))
# perturbing the systematic parity block collapses its distance
checks[0].remove(0)
assert min(v.bit_count() for v in code(checks) if v) < 8
print(
    "Leech model Golay words",
    len(C),
    "shell",
    types,
    "negation symmetry, contact centering, coordinate-square moments",
    diag[0],
    "single bit mutation rejected",
    flush=True,
)
print("PASS independent geometric", flush=True)
