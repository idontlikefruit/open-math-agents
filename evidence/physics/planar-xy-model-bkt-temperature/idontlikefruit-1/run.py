"""Verify the rational bounds in the contour-shift argument in README.md."""

import json
from fractions import Fraction
from math import factorial

beta_star = Fraction(221, 250)

# Bound sinh(beta_star) by the first five terms and a geometric tail.
sinh_lower = sum(
    beta_star ** (2 * n + 1) / factorial(2 * n + 1) for n in range(5)
)
sinh_upper = sinh_lower + 2 * beta_star**11 / factorial(11)


def complementary_modulus(sinh_beta):
    squared = sinh_beta**2
    return (squared - 1) / (squared + 1)


assert sinh_lower > 1
d_lower = complementary_modulus(sinh_lower)
d_upper = complementary_modulus(sinh_upper)

# coth(beta_star)^2 = 1 + 1 / sinh(beta_star)^2.
coth_upper = Fraction(353, 250)
assert coth_upper**2 > 1 + 1 / sinh_lower**2

# K(k) <= 1 + log(2 / d), where d is the complementary modulus.
elliptic_upper = Fraction(73, 10)
log_upper = elliptic_upper - 1
exp_lower = sum(log_upper**n / factorial(n) for n in range(21))
assert d_lower * exp_lower > 2

# Onsager's formula gives pi * beta_star * G_Ising(beta_star / 2)
# = (beta_star / 2) * coth(beta_star) * (pi + 2 * d * K(k)).
pi_upper = Fraction(22, 7)
energy_upper = beta_star / 2 * coth_upper * (pi_upper + 2 * d_upper * elliptic_upper)
decay_exponent_lower = Fraction(1, 2) - energy_upper / 8
assert decay_exponent_lower > Fraction(1, 4)

print(json.dumps({"interval": ["0", str(1 / beta_star)]}))
