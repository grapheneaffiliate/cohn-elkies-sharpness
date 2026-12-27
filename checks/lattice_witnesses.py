"""Integer checks for the two lattice witnesses in PackingBridge.tex.

The finite code, residue counts, minimum shell and altered cases are
checked independently of Lean. These tests do not estimate an LP value.
"""
from collections import Counter
from itertools import product


def require(test, message):
    if not test:
        raise ValueError(message)


def extend(p):
    return [(p << j) | ((p.bit_count() % 2) << 23) for j in range(12)]


def code(d, rows, expected):
    words = {0}
    for row in rows:
        require(0 < row < (1 << d), "word width")
        words |= {w ^ row for w in words}
    require(len(rows) == d // 2 and len(words) == 2**(d // 2), "rank")
    require((1 << d)-1 in words, "ones")
    weights = Counter(w.bit_count() for w in words)
    require(weights == expected, "weight enumerator")
    return weights


def residues(d, weight, a):
    """All allowed residues for one word, grouped by two invariants."""
    state = Counter({(0, 0): 1})
    for j in range(d):
        u = int(j < weight)
        values = [u] if d == 8 else [a + 2*u, a + 2*u + 4]
        nxt = Counter()
        for (s, q), count in state.items():
            for z in values:
                nxt[((s+z) % 8, (q+z*z) % 16)] += count
        state = nxt
    return state


def short_vectors(d, weight, a, cap, shift):
    """Count all integer lifts up to cap in unscaled squared norm."""
    state = Counter({(0, 0): 1})
    for j in range(d):
        u = int(j < weight)
        nxt = Counter()
        for z in range(-cap, cap+1):
            if z*z > cap:
                continue
            if d == 8 and z % 2 != u:
                continue
            if d == 24 and (z-a-2*u) % 4:
                continue
            for (s, q), count in state.items():
                if q + z*z <= cap:
                    nxt[((s+z) % 8, q+z*z)] += count
        state = nxt
    out = Counter()
    for (s, q), count in state.items():
        if d == 8 or s == shift*a % 8:
            out[q] += count
    return out


def verify(d, rows, shift=4):
    if d == 8:
        expected, scale, mod, cap, count = {0: 1, 4: 14, 8: 1}, 2, 2, 4, 240
    else:
        require(d == 24, "dimension")
        expected = {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
        scale, mod, cap, count = 8, 8, 32, 196560
    weights = code(d, rows, expected)
    nr = 0
    shell = Counter()
    for w, a in product(weights, range(1 if d == 8 else 2)):
        for (s, q), multiplicity in residues(d, w, a).items():
            if d == 8 or s == shift*a % 8:
                require(q % (2*scale) == 0, "even norm")
                nr += weights[w] * multiplicity
        for q, multiplicity in short_vectors(d, w, a, cap, shift).items():
            shell[q] += weights[w] * multiplicity
    require(nr * scale**(d//2) == mod**d, "covolume")
    require(shell == {0: 1, cap: count}, "minimum shell")
    return nr, cap//scale, count


def main():
    h = [255, 170, 204, 240]
    p = 0b101011100011
    for d, rows in [(8, h), (24, extend(p))]:
        nr, minimum, count = verify(d, rows)
        print(f"PASS d={d} residues={nr} covolume=1 minimum_squared={minimum} kissing={count}")
    for d, rows, shift, message in [
        (8, h[:-1]+[h[0]], 4, "rank"),
        (24, extend(p ^ 1), 4, "ones"),
        (24, extend(p), 0, "even norm"),
    ]:
        try:
            verify(d, rows, shift)
        except ValueError as exc:
            require(str(exc) == message, str(exc))
            print(f"REJECT d={d} {message}")
        else:
            raise RuntimeError("altered witness survived")
    print("PASS 3 integer negative controls")


if __name__ == "__main__":
    main()
