"""Independent shell and budget calculation for dimensions 32, 48 and 72."""

import sys

from pathlib import Path
from fractions import Fraction as Q
from math import comb, isqrt
import re

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])

D = Path("Lean/Sharpness")
# generate r4 using integer lattice points by dynamic programming, no Jacobi or existing tables
M = 160
r = [1] + [0] * M
for _ in range(4):
    r = [sum(r[j - k * k] for k in range(-isqrt(j), isqrt(j) + 1)) for j in range(M + 1)]
U = [a if j % 2 == 0 else 0 for j, a in enumerate(r)]
V = [a if j % 2 == 1 else 0 for j, a in enumerate(r)]


def mul(p, q):
    v = [0] * (M + 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q[: M + 1 - i]):
                if y:
                    v[i + j] += x * y
    return v


def powers(p):
    a = [[1] + [0] * M]
    for _ in range(18):
        a.append(mul(p, a[-1]))
    return a


X, Y = powers([u - v for u, v in zip(U, V, strict=True)]), powers([2 * v for v in V])
B = [Q(1)]
for j in range(1, 37):
    B.append(-sum(comb(j + 1, i) * B[i] for i in range(j)) / (j + 1))


def parse(d):
    if d == 32:
        src = (D / "Theta32Rows.lean").read_text() + (D / "Theta32Budget.lean").read_text()
        p, w, P = [
            [Q(x.strip()) for x in row.split(",")]
            for row in re.findall(r"def [pwP] \(i : ℕ\) : [ℤℝ] :=\s*\(\[([^]]+)\]", src)
        ]
        return p, list(map(int, w)), list(map(int, P)), Q(2), [18907, 19551], 256
    src = (D / f"Theta{d}.lean").read_text()
    p, P, w = [
        [int(x) for x in row.split(",")]
        for row in re.findall(r"def [pPW] : Row := \[([^]]+)\]", src)
    ]
    c = Q(re.search(r"def c : ℝ := ([0-9/]+)", src)[1])
    H = [int(h) for h in re.findall(r"[HK] := (\d+)", src)]
    return [Q(x, p[0]) for x in p], w, P, c, H, p[0]


def uv(p):
    # evaluate homogeneous polynomial at U=1, V=t at h+1 successive integer t.
    # divide by (t-i) as exact polynomial after each interpolation. Independent of binomial sum.
    y = [
        sum(a * (1 - t) ** (len(p) - 1 - k) * (2 * t) ** k for k, a in enumerate(p))
        for t in range(len(p))
    ]
    z = [Q(0)] * len(p)
    for i in range(len(p)):
        lag = [Q(y[i])]
        for j in range(len(p)):
            if i == j:
                continue
            a = [0] + lag
            for k, b in enumerate(lag):
                a[k] -= j * b
            lag = [b / (i - j) for b in a]
        z = [b + v for b, v in zip(z, lag, strict=True)]
    return z


for d in (32, 48, 72):
    p, w, P, c, (H, K), gap = parse(d)
    h = d // 4
    m = d // 24 + 1
    basis = [mul(X[h - j], Y[j]) for j in range(h + 1)]

    def evaluate(v, basis=basis):
        return [sum(q * x for q, x in zip(v, b, strict=True)) for b in zip(*basis, strict=True)]

    base = evaluate(p)
    assert p[::-1] == p and not any(uv(p)[1::2]) and not any(base[1::2])
    assert base[: 2 * h + 1 : 2] == P and not any(P[1:m]) and P[0] == 1
    assert all(x >= c * j ** (2 * h - 1) for j, x in enumerate(base[::2]) if j >= m)
    eta = -4 * h / B[2 * h]
    assert eta >= 2 * c > 0
    a, b = eta.as_integer_ratio()

    def numer(j, a=a, b=b, P=P, h=h):
        return abs(b * P[j] - a * sum(i ** (2 * h - 1) for i in range(1, j + 1) if j % i == 0))

    budget = sum(-((-numer(j)) // (j**h)) for j in range(1, h + 1))
    slack = a * (h + 1) ** (h - 1) - 4 * budget
    assert slack > 0
    print(
        "rank",
        d,
        "tail numerator slack",
        slack,
        "gap",
        w[-1] - w[0],
        "prefix + observed signs through index",
        M,
        flush=True,
    )
    if alter:
        w[-1] += 1
    assert evaluate(w[::-1])[1] >= 0, "negative reverse shell"
    assert w[-1] - w[0] == gap
    for arr, f in [(w, H), (w[::-1], K)]:
        y = uv([a - arr[0] * b for a, b in zip(arr, p, strict=True)])
        assert not any(y[: 2 * m]) and min(y[1::2]) >= 0
        assert all(q + f * comb(h // 2, j) * 3**j >= 0 for j, q in enumerate(y[::2]))
        assert f * 960 ** (h // 2) < arr[0] * c
        side = evaluate(arr)
        assert side[0] == arr[0] and min(side) >= 0 and not any(side[1 : 2 * m])
    # tiny loss from altering one last integer is already a forbidden shell on the opposite side
    bad = w.copy()
    bad[-1] += 1
    assert evaluate(bad[::-1])[1] < 0
    assert Q(w[-1] - w[0], w[0]) < Q(1, 2**53)
    print(
        "  strict ratio excess",
        Q(w[-1] - w[0], w[0]),
        "mutation gives shell 1 =",
        evaluate(bad[::-1])[1],
        flush=True,
    )
print("PASS independent modular", flush=True)
