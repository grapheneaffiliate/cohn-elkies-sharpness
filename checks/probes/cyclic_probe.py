"""Ramanujan sums, nonnegative words, equality periodicity and signed control."""

import sys

from math import gcd
from itertools import product
from functools import cache

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])


@cache
def divisors(n):
    return [i for i in range(1, n + 1) if n % i == 0]


@cache
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divisors(n) if d < n)


@cache
def row(n, m):
    return [sum(s * mu(m // s) for s in divisors(gcd(m, j))) for j in range(n)]


# Exact total square amplitude at order m is the autocorrelation paired with the Ramanujan sum c_m.
def order(v):
    n = len(v)
    autocorr = [sum(a * b for a, b in zip(v, v[j:] + v[:j], strict=True)) for j in range(n)]
    for m in reversed(divisors(n)):
        s = sum(a * b for a, b in zip(autocorr, row(n, m), strict=True))
        assert s >= 0
        if s:
            return m
    raise AssertionError()


def gap(v, m):
    n = len(v)
    sites = [i for i, x in enumerate(v) if x]
    length = max(b - a for a, b in zip(sites, sites[1:] + [n + sites[0]], strict=True))
    if length > m:
        return False
    if length == m:
        return all(v[j] == (v[sites[0]] if j % m == sites[0] % m else 0) for j in range(n))
    return True


word = (-1, 0, 0, 0, -1, 1) if alter else (1, 0, 0, 1, 0, 0)
assert order(word) == 3
assert gap(word, 3), "cyclic signed word"
num = 0
proper = 0
fold = 0
for n in range(1, 16):
    for v in product(range(3 if n < 10 else 2), repeat=n):
        if not any(v):
            continue
        num += 1
        m = order(v)
        if m < n:
            proper += 1
        # all unit reindexings represented in the exhaustive loop
        for b in divisors(n):
            if b >= m:
                assert gap(v, b)
                fold += 1
print(
    "cyclic exact nonzero words",
    num,
    "proper spectral cutoff",
    proper,
    "tested cutoffs",
    fold,
    flush=True,
)
for n, a, b in [(30, 5, 6), (60, 12, 15), (120, 20, 24), (210, 21, 30), (420, 35, 60)]:
    v = tuple(int(j % a == 0) + int(j % b == 1) for j in range(n))
    m = order(v)
    assert m == b
    for u in range(1, n):
        if gcd(u, n) == 1:
            assert gap(tuple(v[(u * j) % n] for j in range(n)), b)
    equal = tuple(4 * int(j % b == 2) for j in range(n))
    assert order(equal) == b and gap(equal, b)
    print("cyclic mixed-order support", n, "cutoff", m, "equality and all units", flush=True)
for v in product((-1, 0, 1), repeat=6):
    if -1 not in v or 1 not in v:
        continue
    if order(v) == 3 and not gap(v, 3):
        print("signed mutation refutes gap conclusion", v, flush=True)
        break
else:
    raise AssertionError()
print("PASS independent cyclic", flush=True)
