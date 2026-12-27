"""Exact normalization of Li vs. Cohn-de Laat-Salmon in dimensions 3 and 4.

This arithmetic comparison takes four rational bounds as inputs.
Their independent proofs are in LowExact, SosUpper3 and SosUpper4.
"""
from fractions import Fraction as Q


def atan_partial(q, n):
    return sum(Q((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n))


def check(given_upper_4=636108):
    # Machin: pi=16 atan(1/5)-4 atan(1/239). Alternating below/above.
    p=Q(314159,100000)
    if 16*atan_partial(5,6)-4*atan_partial(239,3)<=p:
        raise ValueError("pi lower bound")
    margins=(Q(18398089,10**8)*4*p/3 - Q(770271,10**6),
             Q(12914461,10**8)*p*p/2 - Q(given_upper_4,10**6))
    if min(margins)<=0:
        raise ValueError("nonpositive separation")
    if margins!=(Q(2892742151,7500000000000),Q(2388058006260541,2000000000000000000)):
        raise ValueError("margin transcription")
    print("PASS exact packing-density lower margins", *(str(m) for m in margins))


if __name__=="__main__":
    check()
    try:
        check(638000)
    except ValueError as exc:
        if str(exc)!="nonpositive separation":
            raise
        print("PASS rejected dimension-four upper-bound mutation")
    else:
        raise RuntimeError("accepted mutation")
