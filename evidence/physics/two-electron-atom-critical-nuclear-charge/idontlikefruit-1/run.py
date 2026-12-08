"""Exact certificate for the weighted form bound in README.md."""

import json
from fractions import Fraction as F
from math import comb

z = F(653, 1000)
c = F(241, 200)
u0 = F(4, 5)
tangent_terms = [
    (j, F(comb(2 * j, j), 2**j) * u0**j) for j in range(1, 7)
]

# All bounds enclose a closed subinterval of 0 <= p <= 1/4.
cells = 1024
for k in range(cells):
    lo = F(k, 4 * cells)
    hi = F(k + 1, 4 * cells)
    d_lo = -F(17, 100) + F(18, 25) * lo
    d_hi = -F(17, 100) + F(18, 25) * hi
    pd_lo = min(lo * d_lo, hi * d_lo)
    pd_hi = max(lo * d_hi, hi * d_hi)

    g_lo = (
        c - F(1, 2) - c * c * hi + (5 - 2 * c) * pd_lo
        - hi * (2 - 4 * lo) * max(d_lo**2, d_hi**2)
    )
    # The tangent slope and its value at u=1 have positive coefficients.
    a_hi = sum(j * term * hi**j / u0 for j, term in tangent_terms)
    b_lo = 1 + sum(
        (1 + (1 - u0) * j / u0) * term * lo**j
        for j, term in tangent_terms
    )
    j_lo = z * z - a_hi**2 * hi / (2 * (1 - 2 * hi))
    rhs_hi = max(0, z * (2 + c + 4 * pd_hi) - b_lo)
    if g_lo <= 0 or j_lo <= 0 or 4 * g_lo * j_lo <= rhs_hi**2:
        raise ArithmeticError(f"Certificate inequality failed on [{lo}, {hi}]")

print(json.dumps({"interval": [str(z), "1"]}))
