# An upper bound on the square-lattice XY transition temperature

For the nearest-neighbour cosine model with free boundary conditions and unit
coupling, the certificate proves `beta_c >= 221/250`, hence
`0 <= T_c <= 250/221`. The argument uses the critical exponent from
Theorem 1.1 of the September 24, 2026 OpenAI preprint
[The critical correlation exponent of the planar XY model](https://github.com/openai/math/blob/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026/paper.pdf).
It supplies the lower estimate `C_{beta_c}(r) >= r^(-1/4-epsilon)` along a
coordinate axis for every `epsilon > 0` and all sufficiently large integer
`r`. Section 1.1 of that paper identifies its horizontal mass threshold
with the exponential-decay threshold in Theorem 1 of
[van Engelenburg and Lis](https://arxiv.org/html/2110.09465), which agrees with
the definition in the problem brief.

## A bound on the cost of a complex shift

Write `B = 221/250` and let `m_B` be the infinite-volume nearest-neighbour
Ising correlation with Ising bond coupling `B/2` (Ising spins take values
`+1` and `-1`). In a finite free box, allow the XY couplings `J_e` to vary
from bond to bond. When all `0 <= J_e <= B`, Ginibre monotonicity bounds
each XY bond expectation `<cos(theta_u-theta_v)>` by its value in the
homogeneous XY model at coupling `B` in that box.
[Aizenman and Simon, inequality (1)](https://doi.org/10.1016/0375-9601(80)90493-4)
bound the latter by the finite-volume Ising correlation at coupling
`B/2`. Ferromagnetic Ising monotonicity in the domain bounds the
finite-volume correlation by `m_B`.

Fix `0 < beta < B`. For a real field `a` on the vertices, with `a(x) > a(0)`,
shift every angular contour by `i*a(v)` in the numerator of
`<exp(i*(theta_x-theta_0))>`. The integrand is entire and periodic in
each angle. Taking its modulus gives the McBryan–Spencer bound
`exp(-(a(x)-a(0))) * Z(J)/Z(beta)`, with
`J_e = beta*cosh(a(u)-a(v))` and `Z(beta)` the unshifted partition function.
If `J_e <= B` on every edge, interpolate the couplings from `beta`
to `J_e`. The derivative of `log Z` with respect to a bond coupling is
its bond cosine expectation, so the correlation satisfies
```text
|C_beta(0,x)| <= exp(-(a(x)-a(0))
    + beta*m_B * sum_e [cosh(a(u)-a(v)) - 1]).
```
This holds in every free box containing the support of the shift and its
nearest neighbours. Its right-hand side then has the same value in the
infinite-volume limit.

## The logarithmic shift

For `x = (r,0)`, take `R = floor(r/3)` and a fixed integer `M >= 2`.
For `R > M` set
```text
f_R(z) = max(0, log(R / max(M, |z|)))
a(z)   = (f_R(z-x) - f_R(z))/4 .
```
Here `|z|` is the Euclidean norm. Each profile is Lipschitz with
constant `1/M`. Thus `|a(u)-a(v)| <= 1/(2M)` on nearest-neighbour
edges, and choosing `M` large enough that
`beta*cosh(1/(2M)) <= B` ensures the interpolation bound. The choice of
`M` is fixed as `r` grows. The shift at the sources satisfies
`a(x)-a(0) = (1/2)*log(R/M)`.

The Dirichlet sum of one profile is `2*pi*log(R) + O_M(1)), counting
each unoriented edge once. To see this, use the two positive coordinate
directions. Away from the cutoff annuli, the differences are
`-z_j/|z|^2 + O(|z|^(-2))`, uniformly for `j = 1,2`. Summing the
squares over the directions yields `|z|^(-2) + O(|z|^(-3))). The error
is summable in two dimensions. Comparing `sum 1/|z|^2` to the integral
over the corresponding unit squares introduces another summable
`O(|z|^(-3))` error. The inner cutoff contributes `O_M(1)` and the
outer cutoff contributes `O(1/R)`, since it has `O(R)` edges with
differences `O(1/R)`. The fourth powers of the differences also have
bounded sum, by the `O(1/|z|)` bound away from the inner cutoff.
For large `r` the two profiles have disjoint edge supports. Consequently
```text
sum_e (a(u)-a(v))^2             = (pi/4)*log(R) + O_M(1)
sum_e [cosh(a(u)-a(v)) - 1]    = (pi/8)*log(R) + O_M(1).
```
In the second line the Taylor remainder is bounded by a constant times
the fourth power on the bounded range of the differences.

Since `R` grows linearly in `r`, the shift gives
```text
C_beta(r) <= const(beta) * r^(-eta)
eta = 1/2 - pi*B*m_B/8 .
```
The rational computation below proves `pi*B*m_B < 2`, so
`eta > 1/4`. If `beta_c < B`, this upper estimate would hold at
`beta_c` and contradict Theorem 1.1 cited above, by taking
`0 < epsilon < eta - 1/4` in its lower estimate. Thus `beta_c >= B`.

## Exact numerical certificate

[Onsager's square-lattice Ising energy formula](https://doi.org/10.1103/PhysRev.65.117)
gives, with two bonds per spin, `s = sinh(B)`, `k = 2*s/(1+s^2)`, and
`d = (s^2-1)/(s^2+1) = sqrt(1-k^2)` on the `s > 1` side,
```text
m_B = (coth(B)/2) * [1 + (2/pi)*d*K(k)]
K(k) = integral from 0 to pi/2 of (1-k^2*sin(t)^2)^(-1/2) dt .
```
Equivalently, the formula follows by differentiating the square-lattice
free energy per site with respect to the Ising bond coupling `B/2`
and dividing by two. Convergence of the convex finite-volume pressures
and differentiability at `B/2` give convergence of the average bond
expectation to this value. By domain monotonicity, the average and the
central bond have the same limit. Away from a fixed-width boundary
strip, each edge expectation is bounded below by its value in a
translated box fitting inside the larger one, and bounded above by
the infinite-volume value.

Under `u = pi/2 - t`, the denominator of the elliptic integrand is
`sqrt(sin(u)^2 + d^2*cos(u)^2)`, which is at least both `d` and
`sin(u)`. Split at `u = d` and integrate the resulting bounds to
get `K(k) <= 1 + log(cot(d/2)) <= 1 + log(2/d)`.

The program uses exact fractions throughout. It bounds `sinh(B)` with
five Taylor terms and bounds the tail by twice its first term, since
successive term ratios are below `1/2`. It bounds `d` by monotonicity
and certifies an upper bound on `coth(B)` by squaring. A positive Taylor
partial sum for `exp(63/10)` and the lower bound on `d` imply
`K(k) < 73/10`. Finally the program uses `pi < 22/7` and checks the
strict bound on `pi*B*m_B`. The same lower bound `sinh(B) > 1`
shows that `B > log(1+sqrt(2))`, so the certified temperature endpoint
improves the Aizenman–Simon endpoint.

The argument and the verifier were developed using Codex (GPT-6).
The computation uses the Python standard library.
