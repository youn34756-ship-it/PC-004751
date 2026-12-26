"""Independent exact checks of the scalar inequalities in Proof.md, §§2-3."""
from fractions import Fraction as Q
from math import comb, factorial


def coeff(nu, i):
    return Q((-1)**i, 2**(nu+2*i)*factorial(i)*factorial(i+nu))


def value(nu, j):
    return sum(coeff(nu, i)*25**i for i in range(j+1))


def main():
    shifted = [sum(coeff(2, i)*comb(i, j)*25**(i-j)*(-1)**j
                   for i in range(j, 6)) for j in range(6)]
    assert min(shifted) > 0
    mass = sum(coeff(2, i)*Q(5**(2*i+3), 2*i+3) for i in range(6))
    assert mass > Q(63, 50)
    p_lo, p_hi = value(1, 7), value(1, 6)
    k_lo, k_hi = value(2, 5), value(2, 6)
    assert -Q(66, 1000) <= p_lo <= p_hi <= 0
    assert 0 <= k_lo <= k_hi <= Q(2, 1000)
    energy = 5*(Q(33, 100)**2 + Q(149, 1000)**2/Q(97, 100))
    assert energy < 1
    assert 4 < 5  # 2/sqrt(5) < 1
    norm = Q(5, 2) + 1
    correction = 2*norm/16
    assert correction < Q(1, 2)
    print("P(5) bracket:", p_lo, p_hi)
    print("K(5) bracket:", k_lo, k_hi)
    print("Modified energy bound at 5:", energy)
    print("Primitive L1 norm bound:", norm)
    print("Maximum correction relative to the applied field:", correction)
    print("Margin at first contact:", Q(1, 2)-correction)


if __name__ == "__main__":
    main()

