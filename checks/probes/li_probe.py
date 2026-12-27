"""Packed orbit masses, rational trigonometric enclosures and the 16-bit transform."""

import sys

from fractions import Fraction as Q
import re
from pathlib import Path
from ast import literal_eval
from itertools import product
from math import factorial, isqrt

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])


def bracket_atan(n):
    lo = sum(Q((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(64))
    return lo, lo + Q(1, 129 * n**129)


# pi/4=atan(1/2)+atan(1/3) by the addition law; 34 digits suffice.
pi_lo, pi_hi = [4 * sum(ab) for ab in zip(bracket_atan(2), bracket_atan(3), strict=True)]
z = 10**34
pi_lo = Q((z * pi_lo) // 1, z)
pi_hi = Q(-((-z * pi_hi) // 1), z)
assert pi_hi - pi_lo <= Q(2, z)
print("pi", pi_lo, pi_hi, flush=True)


def readpacked(d, w, n):
    src = Path(f"Lean/LowW{d}.lean").read_text()
    cog = literal_eval(re.search(r"def Q : List ℤ := (.+)", src)[1])
    store = {}
    for key, bod in re.findall(r"def ([A-Za-z0-9]+) : ℕ := (.+)", src):
        # parse tree manually
        toks = iter(re.findall(r"Pack.join|[0-9]+|tile[0-9]+", bod))

        def node(toks=toks):
            t = next(toks)
            if t.startswith("tile"):
                return store[t]
            if t.isdigit():
                return int(t)
            k = int(next(toks))
            a, b = node(), node()
            assert a.bit_length() <= k and k % w == 0
            return a + (b << k)

        store[key] = node()
        assert next(toks, None) is None
    a = store["A"].to_bytes((n**d * w + 7) // 8, "little")

    def get(i):
        return int.from_bytes(a[w * i // 8 : (w * (i + 1) + 7) // 8], "little") >> (w * i % 8) & (
            2**w - 1
        )

    return cog, list(map(get, range(n**d)))


def cert_cos(q, m):
    for i, j in enumerate(q):
        x = pi_lo * 2 * i / m
        poly = sum((-1) ** k * x ** (2 * k) / factorial(2 * k) for k in range(28))
        # cos Taylor through power 55 zero term: error <= x^56/56!
        e = x**56 / factorial(56) + pi_hi - pi_lo
        assert abs(poly - Q(j, 2**52)) + e <= Q(2, 2**52)
    assert max(map(abs, q)) == 2**52


def dct(A, m, d, q):
    n = len(q)
    B = A
    for j in range(d):
        h = n**j

        def vec(k, h=h, B=B):
            off = (k // (n * h)) * n * h + k % h
            i = (k // h) % n
            return sum(B[off + l * h] * q[min(i * l % m, -i * l % m)] for l in range(n))

        B = list(map(vec, range(len(A))))
    return B


for d, m, target, w, norm, expected, upper in [
    (3, 53, 18398089, 240, 89, 18805507814054012835, 770271),
    (4, 30, 12914461, 300, 66, 27686827223291923584, 636108),
]:
    n = m // 2 + 1
    cog, A = readpacked(d, w, n)
    cert_cos(cog, m)
    assert A[0] == 2**56 and max(A) < 2**57 and sum(A) == expected
    # all sign-conjugate frequencies, including self-opposite points in even order
    assert sum(2 ** sum(0 < i < m - i for i in x) for x in product(range(n), repeat=d)) == m**d
    short = min(
        sum(i * i for i in x)
        for x, t in zip(product(range(n), repeat=d), A, strict=True)
        if any(x) and t
    )
    assert short >= norm
    if alter:
        A[0] -= A[0] // 2**20
    B = dct(A, m, d, cog)
    bound = 2 * d * (2**57) * (n**d) * (2**52) ** (d - 1)
    assert B[0] == (2**52) ** d * sum(A)
    assert min(B) > bound, "reduced orbit mass"
    # mutate origin by removing 2^-20 of mass; this adds a negative constant on ALL frequencies.
    assert min(B) - A[0] // 2**20 * (2**52) ** d < -bound
    L = Q(sum(A), 2**56 * m**d)
    lower = Q(isqrt(norm**d * 10**60), 10**30 * 2**d) * L
    assert Q(target, 10**8) < lower < Q(target + 1, 10**8)
    pi_floor = Q(31415, 10000)
    margin = Q(target, 10**8) * (4 * pi_floor / 3 if d == 3 else pi_floor**2 / 2) - Q(upper, 10**6)
    assert margin > 0 and pi_floor < pi_lo
    print(
        d,
        "entries",
        len(A),
        "active",
        sum(map(bool, A)),
        "lifted",
        m**d,
        "least norm square",
        short,
        "min spectral numerator",
        min(B),
        "padding",
        bound,
        "factor",
        min(B) // bound,
        "lower",
        lower,
        "final gap",
        margin,
        "mutation rejected",
        flush=True,
    )


# all 16-bit words, FWHT from scratch
def good(w):
    s = 0
    for j in range(16):
        if w >> j & 1:
            s ^= 16 + j
    return s == 0


v = [int(good(i)) for i in range(2**16)]
dist = min(i.bit_count() for i, h in enumerate(v) if i > 0 and h)
assert sum(v) == 2048 and dist == 4
for k in range(16):
    h = 1 << k
    for j in range(2**16):
        if j & h:
            continue
        x, y = v[j], v[j + h]
        v[j], v[j + h] = x + y, x - y
assert v.count(2048) == 32 and v.count(0) == 65504
print(
    "d16 binary dual all 65536 words, weight enumerator transformed",
    v.count(0),
    v.count(2048),
    "bound",
    Q(v[0], 2**16) * 2**8,
    flush=True,
)
print("PASS independent li", flush=True)
