"""Exact controls for the high-dimensional bound, including half-integral k."""

from fractions import Fraction as Q


def require(test, label):
    if not test:
        raise ValueError(label)


def margins(n=500):
    # N=floor(k), k<=N+1/2. The omitted integral interval has length <=1/(2k).
    require(Q(1, 2*n-1) < Q(1, 500), "beta")
    require((Q(-569, 1000)+Q(548, 1000))/2 == -Q(1, 100)-Q(1, 2000), "center")
    require(Q(1, 32)+Q(1, 1000) < Q(n, 2000), "half interval")
    require(Q(113, 200)*(n+Q(1, 2))+Q(1, 1000) < Q(3*n, 5), "tail intercept")
    require(Q(113, 200) < Q(3, 5), "tail slope")
    require(Q(9*n, 20)-1 >= 224, "tail denominator")


def gaussian(d, corrupt=False):
    # t=pi |x|^2. Fourier(a+bt)e^{-ct} has polynomial
    # c^{-d/2} (a + b d/(2c) - b t/c^2) at width 1/c.
    k = Q(d, 2)
    width = Q(1, 4)
    mass = Q(1, 2**d)
    u = width * (1 if corrupt else 1-mass) / k
    require(u > 0, "positive cutoff")
    transform = ((1 - u*k/width) / mass, u / (width**2 * mass))
    require(transform[0] == 1 and transform[1] > 0, "normalization")
    round_trip = (
        mass * (transform[0] + k * transform[1] * width),
        -mass * transform[1] * width**2,
    )
    require(round_trip == (1, -u), "Gaussian involution")
    require(1/(Q(22, 7)*u) > Q(9*d, 100), "cutoff")


def reject(action, expected):
    try:
        action()
    except ValueError as exc:
        require(str(exc) == expected, "wrong control")
        print("PASS rejected altered", expected)
    else:
        raise RuntimeError("accepted control")


if __name__ == "__main__":
    margins()
    gaussian(1000)
    gaussian(1001)
    print("PASS half-integral strip margins and exact Gaussian witnesses at d=1000,1001")
    reject(lambda: margins(499), "tail denominator")
    reject(lambda: gaussian(1001, True), "normalization")
