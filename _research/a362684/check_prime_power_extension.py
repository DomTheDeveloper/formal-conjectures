"""All-exponent obstruction to a two-step extension. Dom the Developer."""
from itertools import product
from math import isqrt

TARGET = 7678441
PERIOD = 60
MODULI = (5, 7, 13, 31, 61, 151, 331, 1321)


def check_higher_exponents():
    # G_e(q)=1+q+...+q^(e-1) divides TARGET-2, with positive quotient q-4*2^b.
    # Its parity forces e odd. At e>=3 it exceeds q^2.
    defect = TARGET - 2
    for q in range(3, isqrt(defect) + 1, 2):
        geometric_sum = q * q + q + 1
        while geometric_sum <= defect:
            quotient, remainder = divmod(defect, geometric_sum)
            gap = q - quotient
            assert remainder or gap < 4 or gap & (gap - 1)
            geometric_sum = q * geometric_sum + 1


def check_linear_exponent():
    residues = {l: {i*i % l for i in range(l)} for l in MODULI}
    for l in MODULI:
        assert l < TARGET
        assert all(l % i for i in range(2, isqrt(l) + 1))
        assert pow(2, PERIOD, l) == 1
    for a, b in product(range(PERIOD), repeat=2):
        u, v = 2**a, 2**b
        q = TARGET + 4*v - 2
        discriminant = (4*u + 1)**2 + 4*v*q - 8
        assert any(q % l == 0 or discriminant % l not in residues[l] for l in MODULI)


if __name__ == '__main__':
    check_higher_exponents()
    check_linear_exponent()
    print('Higher exponents excluded. All 3600 residue pairs excluded at exponent one.')
