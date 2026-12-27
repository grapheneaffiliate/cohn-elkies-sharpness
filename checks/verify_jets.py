"""Direct jet ranks through weight 500. Independent of the Delta reduction."""

from math import isqrt

P = 65537
M = 42


def require(condition, error):
    if not condition:
        raise ValueError(error)


def multiply(f, g):
    return [sum(x * y for x, y in zip(f, g[i::-1])) % P for i in range(M + 1)]


def series(weight, first):
    return [1] + [
        first * sum(t ** (weight - 1) for t in range(1, n + 1) if n % t == 0) % P
        for n in range(1, M + 1)
    ]


def powers(base, degree):
    result = [[1] + [0] * M]
    for _ in range(degree):
        result.append(multiply(result[-1], base))
    return result


def jets(weight, length, table, corrupt=False):
    e, f, g = table
    for a in range(3):
        for b in range((weight + 2 - 2 * a) // 4 + 1):
            c, rem = divmod(weight + 2 - 2 * a - 4 * b, 6)
            if rem:
                continue
            modular = multiply(f[b], g[c])
            q = multiply(e[a], modular)[: length + 1]
            dq = [0] * length
            if a and not corrupt:
                dq = [a * t % P for t in multiply(e[a - 1], modular)[:length]]
            yield q + dq


def rank(rows):
    pivots = {}
    for row in rows:
        for i, x in enumerate(row):
            if not x:
                continue
            if i in pivots:
                for j in range(i + 1, len(row)):
                    row[j] = (row[j] - x * pivots[i][j]) % P
            else:
                inv = pow(x, -1, P)
                pivots[i] = [z * inv % P for z in row]
                break
    return len(pivots)


def main():
    require(all(P % i for i in range(2, isqrt(P) + 1)), "prime")
    table = (
        powers(series(2, -24), 2),
        powers(series(4, 240), 125),
        powers(series(6, -504), 83),
    )
    exceptional = []
    cases = 0
    for k in range(4, 501, 4):
        length = k // 12 + 1
        n = 2 * length + 1
        r = rank(jets(k, length, table))
        require(r == n - (k in (4, 12)), f"rank at k={k}")
        if r < n:
            exceptional.append(2 * k)
        cases += 1
    require(cases == 125 and exceptional == [8, 24], "dimension coverage")
    require(rank(jets(12, 1, table)) == 3, "rootful case")
    print("PASS direct jets modulo", P, "for 125 weights. Exceptions", exceptional)
    require(rank(jets(24, 3, table, True)) < 7, "accepted missing derivative block")
    print("PASS rejected deleted derivative block at k=24")


if __name__ == "__main__":
    main()
