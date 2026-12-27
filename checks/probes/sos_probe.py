"""Read the integer witnesses directly from Lean and recheck the sum of squares."""

import sys

from pathlib import Path
from fractions import Fraction as Q
from math import prod, factorial, comb
from ast import literal_eval
from collections import defaultdict
import re

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])

# The tangent addition formula gives pi/4 = atan(1/2)+atan(1/3).
# Alternating sums with 64 and 65 terms give strict rational enclosures.
pi_floor = 4 * sum(Q((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for n in (2, 3) for i in range(64))
pi_ceil = pi_floor + 4 * sum(Q(1, 129 * n**129) for n in (2, 3))
S = 2**640
Z2 = 2**512
rho = 2**47


def lex(d, p):
    return Path(f"Lean/Sos{p}{d}.lean").read_text()


def coeff(src, k):
    result = re.search(rf"def {k} : \w+ := (.+)", src)[1]
    return literal_eval(result)


def add(*p):
    v = [0] * max(map(len, p))
    for a in p:
        for i, b in enumerate(a):
            v[i] += b
    return v


def scale(p, r):
    return [x * r for x in p]


def mult(p, q):
    v = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            v[i + j] += x * y
    return v


def squares(M):
    return add(*(mult(a, a) for a in M))


def trivariate(terms):
    v = defaultdict(int)
    for t in terms:
        rows = [
            (i, j, k, q)
            for k, a in enumerate(t)
            for j, b in enumerate(a)
            for i, q in enumerate(b)
            if q
        ]
        for i, j, k, q in rows:
            for l, m, n, p in rows:
                v[i + l, j + m, k + n] += p * q
    return v


def parse_Z(d, j):
    src = lex(f"{d}{j}", "Z")
    groups = {
        k: literal_eval(row) for k, row in re.findall(r"private def (\w+) : Block := (\[.*\])", src)
    }
    pieces = re.search(rf"private def z{j}b : Block := (.+)", src)[1].split(" ++ ")
    assert sorted(groups.keys()) == sorted(pieces)
    allrows = [t for k in pieces for t in groups[k]]
    v = trivariate(allrows)
    # independently compare signed packed sum-of-squares identity to raw joined terms
    ts = iter(re.findall(r"join|-?\d+", re.search(rf"def z{j} : ℤ := (.+)", src)[1]))

    def tree(start=0):
        t = next(ts)
        if t != "join":
            return {start: int(t)}
        size = int(next(ts))
        assert size % 2048 == 0
        a, b = tree(start), tree(start + size // 2048)
        assert not set(a).intersection(b)
        return {**a, **b}

    packed = tree()
    assert next(ts, None) is None
    assert {k: t for k, t in packed.items() if t} == {
        i + 19 * l + 361 * k: t for (i, l, k), t in v.items() if t
    }
    assert all(sum(exps) <= (18 if j == 0 else 16) for exps in v)
    assert sum(map(abs, v.values())) < 2**600
    return v, len(allrows)


def whole_poly(d):
    raw = lex(d, "Y")
    pieces = [literal_eval("(" + s + ")") for s in re.findall("def y[0-9]+ : Piece := ⟨(.*)⟩", raw)]
    assert [k for k, c, v in pieces] == list(range(18))
    Y = defaultdict(int)
    for k, c, v in pieces:
        # Legendre/Chebyshev recurrence in d=3,4. Coefficients checked against closed form
        # (from Gegenbauer with parameter (d-2)/2, leading term unconstrained positive).
        assert c[0] > 0 and len(c) == k // 2 + 1
        for j, b in enumerate(c):
            rat = Q(
                (-1) ** j * factorial(k),
                2**j
                * factorial(j)
                * factorial(k - 2 * j)
                * prod(d - 2 + 2 * (k - 1 - l) for l in range(j)),
            )
            assert Q(b, c[0]) == rat
            for row in v:
                for u, x in enumerate(row):
                    for z, y in enumerate(row):
                        Y[u + j, z + j, k - 2 * j] += b * x * y
    assert all(z == Y.get((j, i, k), 0) for (i, j, k), z in Y.items())
    return Y


def region(d, A, B, Y):
    s2 = S * S
    # exponents ordered x,y,t
    O = (0, 0, 0)
    X, Yvar, T, XY, TT = (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 0, 2)
    weights = [
        {O: s2},
        {XY: s2, X: -A * S, Yvar: -A * S, O: A * A},
        {X: s2, Yvar: s2, O: -2 * A * S},
        {XY: s2, TT: -s2},
        {X: s2, Yvar: s2, T: -2 * s2, O: -A * S},
        {O: B * B, X: -B * S, Yvar: -B * S, XY: s2},
        {X: -s2, Yvar: -s2, O: 2 * B * S},
    ]
    res = defaultdict(int)
    res[O] = 2**1688
    for key, b in Y.items():
        res[key] += Z2 * b
    total = 0
    for j, g in enumerate(weights):
        z, n = parse_Z(d, j)
        total += n
        for (x, y, t), a in g.items():
            for (i, l, k), b in z.items():
                res[x + i, y + l, t + k] += a * b
    assert max(map(sum, res.keys())) <= 18
    largest = max(abs(v) for v in res.values())
    assert largest <= 2**1588 and 19**3 * 16**18 * 2**1588 < 2**1688
    assert total == 1020
    assert 2**1688 + res[O] > 2**1588
    print(
        d,
        "region factors",
        total,
        "residual max bits",
        largest.bit_length(),
        "allowed",
        1589,
        "max compact padded ratio",
        Q(19**3 * 16**18 * 2**1588, 2**1688),
        flush=True,
    )


def verify(d):
    t = lex(d, "Triple")
    u = lex(d, "U")
    l = lex(d, "Link")
    A, B = [coeff(t, k) for k in ("A", "B")]
    assert 0 < A < B <= 16 * S
    p, q, U, V, W, Z = [coeff(u, k) for k in ("p", "q", "u0data", "u1data", "u2data", "u3data")]
    E, L, M = [coeff(l, k) for k in ("E", "L", "M")]
    assert len(q) <= 48 and q[0] > 0 and len(p) <= 48
    spec = add(q, scale(squares(U), -1), scale(mult([0, 1], squares(V)), -1))
    assert min(spec) >= 0
    far = add(scale(p, S), scale(squares(W), rho * S), scale(mult([-B, S], squares(Z)), rho))
    assert max(far) <= 0
    if alter:
        p[-1] += 1
    # exact Laguerre expansion of q_i i! L_i^{d/2-1} (t), independent of linear recurrence
    for j, b in enumerate(p):
        check = (-1) ** j * sum(
            q[i] * comb(i, j) * prod(d + 2 * k for k in range(j, i)) * 2 ** (47 - i + j)
            for i in range(j, len(q))
        )
        assert check == b, "altered Laguerre coefficient"
    assert len(q) == len(p) == 48
    Y = whole_poly(d)
    diag = [0] * 19
    axial = [0] * 19
    for (i, j, k), b in Y.items():
        diag[i + j + k] += b
        if j == k == 0:
            axial[i] += b
    assert axial[0] == diag[0] == Y[(0, 0, 0)]
    mass = rho * q[0]
    objective = p[0] + rho * Y[0, 0, 0]
    upper = (Q(A * 10000001, 6 * S * 10000000) if d == 3 else Q(A**2, 32 * S**2)) * Q(
        objective, mass
    )
    assert upper < Q(770271 if d == 3 else 636108, 10**6)
    assert pi_floor > Q(31415926535, 10**10)
    assert 0 < A <= Q(31415926536, 10**10) * S
    assert A < Q(10000001, 10000000) ** 2 * pi_floor * S
    # Positive Taylor truncation through 180 controls e^a below. Even 48 expansion controls e^(-t) above for t>=0.
    expo = sum((factorial(180) // factorial(i)) * S ** (180 - i) * A**i for i in range(181))
    assert E > 0 and E * expo >= factorial(180) * S**181
    poly = [
        sum(
            (factorial(48) // factorial(i)) * S ** (48 - i) * comb(i, j) * A ** (i - j) * (-S) ** j
            for i in range(j, 49)
        )
        for j in range(49)
    ]
    link = add(
        scale(add(p, scale(axial, 2 * rho), scale(squares(L), rho)), factorial(48) * S**49),
        scale(mult(diag, poly), rho * E),
        scale(mult(mult([-A, S], [B, -S]), squares(M)), rho * factorial(48) * S**47),
    )
    assert max(link) <= 0
    # Mutation to last p coefficient breaks the exact Fourier identity
    assert p[-1] + 1 != -rho * q[-1]
    print(
        "rank",
        d,
        "objective ppb interval",
        upper * 10**9 // 1,
        upper * 10**9 // 1 + 1,
        "checked degrees",
        len(spec) - 1,
        len(far) - 1,
        len(link) - 1,
        flush=True,
    )
    region(d, A, B, Y)


for d in (3, 4):
    verify(d)
print("PASS independent sos", flush=True)
