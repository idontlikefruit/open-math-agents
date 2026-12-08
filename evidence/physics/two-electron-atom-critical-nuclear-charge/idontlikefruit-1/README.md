# A lower bound on the critical nuclear charge

The certificate proves $653/1000 \le Z_c \le 1$. The lower bound uses a weighted eigenfunction identity and two square completions. The upper endpoint is the bound for the hydride ion supplied in the problem statement. See [Hill (1977)](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.38.643).

## Weighted form

Scale the electron coordinates by the nuclear charge. Write $x=|X|$, $y=|Y|$, $s=x+y$, $p=xy/s^2$, $r=|X-Y|$, and $t=(X/x)\cdot(Y/y)$. The scaled operator is

$$
K_Z=-\tfrac12\Delta_X-\tfrac12\Delta_Y-1/x-1/y+1/(Zr),
$$

By unitary dilation, $K_Z$ is equivalent to $Z^{-2}H_Z$. Its threshold is $-1/2$, and $K_Z$ increases as $Z$ decreases in the sense of quadratic forms. It thus suffices to exclude eigenvalues below $-1/2$ at $Z=653/1000$.

Let $Q(v)=Z\operatorname{Re}\langle sv,(K_Z+1/2)v\rangle$ on compactly supported test functions, interpreted via the quadratic form. Integration by parts gives

$$
Q(v)=\int \frac{Zs}{2}(|\nabla_Xv|^2+|\nabla_Yv|^2)
+ \left[\frac{s}{r}+Z\left(\frac{s}{2}-\frac{s}{x}-\frac{s}{y}
-\frac{1}{2x}-\frac{1}{2y}\right)\right]|v|^2.
$$

Here $\Delta_X x=2/x$ distributionally, and the same holds for $y$. On a fixed compact support the expression extends to $H^1$ by Hardy's inequality in each Coulomb coordinate, so the resulting form bound extends by density.

If $K_Z\psi=E\psi$ with $E<-1/2$, test the eigenvalue equation against $s\chi_R^2\psi$, where $\chi_R$ is one on the six-dimensional ball of radius $R$, vanishes outside radius $2R$, and has gradient bounded by $C/R$. The weak equation and the product rule give

$$
Q(\chi_R\psi)=Z(E+1/2)\int s\chi_R^2|\psi|^2
+\frac Z2\int (s|\nabla\chi_R|^2+\chi_R\nabla s\cdot\nabla\chi_R)|\psi|^2 .
$$

The second term is bounded in absolute value by $O(R^{-1})\|\psi\|^2$. A fixed ball captures a positive amount of the weighted norm, so the first term is bounded above by a strictly negative constant for large $R$. Hence $Q\ge0$ excludes binding.

## Radial and angular squares

For the radial kinetic terms use $c=241/200$, $d=-17/100+(18/25)p$, and the fields

$$
F_x=\frac{c+y+2dx/s}{s},\qquad F_y=\frac{c+x+2dy/s}{s}.
$$

Expanding the squares $Zs|\partial_x v+F_xv|^2/2$ and $Zs|\partial_y v+F_yv|^2/2$ with the radial measure $x^2y^2\,dx\,dy$ bounds the original kinetic energy below by the integral of this coefficient against $|v|^2$.

$$
Z\sum_{i=x,y}\left(\frac12\partial_i(sF_i)+\frac{sF_i}{i}-\frac{sF_i^2}{2}\right).
$$

The derivative terms in $d$ cancel because $x\partial_xp+y\partial_yp=0$. In particular, the sum of the two half-derivatives of $sF_i$ is $d/s$, and the sum of $sF_i/i$ is $c/(ps)+y/x+x/y+4d/s$. Including the radial scalar terms of $Q$ leaves $Z[G/(ps)+ps-(2+c+4pd)]$, with

$$
G=c-\tfrac12-c^2p+(5-2c)pd-(2-4p)pd^2.
$$

The integrations by parts can first be done for smooth compactly supported $v$ at $x,y>0$. The radial surface terms at zero vanish because $sF_i$ is bounded on compact sets and each surface measure is proportional to the square of its radius.

For the angular directions $\omega_1=X/x$, $\omega_2=Y/y$, set $u=1+t$. Then

$$
\frac{s}{r}=(1-2pu)^{-1/2}\ge P(p,u)
=\sum_{j=0}^{6}\binom{2j}{j}(pu)^j/2^j.
$$

This follows from the nonnegative binomial series at $0\le 2pu<1$. Coulomb coalescence is a null set. Convexity in $u\ge0$ gives $P(p,u)\ge B+a t$, where $a=\partial_u P(p,4/5)$ and $B=P(p,4/5)+a/5$.

Let $k_1=Zs/(2x^2)$, $k_2=Zs/(2y^2)$ be the angular kinetic coefficients, and $K=k_1+k_2=Z(1-2p)/(2p^2s)$. At fixed $x,y$, the identities $\Delta_{\omega_i}t=-2t$ and $|\nabla_{\omega_i}t|^2=1-t^2$ give, by expanding a square on each sphere,

$$
\int\sum_i k_i|\nabla_{\omega_i}v|^2 + a t |v|^2
=\int\sum_i k_i\left|\nabla_{\omega_i}v+\frac{a}{2K}v\nabla_{\omega_i}t\right|^2
-\frac{a^2}{4K}(1-t^2)|v|^2 .
$$

Therefore the angular kinetic energy plus repulsion has lower coefficient $B-a^2/(4K)$. In the full bound, combine the terms proportional to $s$ and $1/s$. With

$$
J=Z^2-\frac{a^2p}{2(1-2p)},
$$

their sum is $ZG/(ps)+psJ/Z\ge2\sqrt{GJ}$ for $G,J>0$. Consequently $Q\ge0$ follows if $4GJ\ge\max(0,Z(2+c+4pd)-B)^2$ for $0<p\le1/4$.

## Exact verification

The program checks this last inequality on 1024 closed equal subintervals of $[0,1/4]$ using Python's exact rational arithmetic. On each interval it bounds $pd$ by endpoint products, bounds $d^2$ above by the larger endpoint square, and uses $p\ge0$ and $1-2p\ge1/2$. The polynomials $a$ and $B$ have nonnegative coefficients, giving an upper bound for $a$ and a lower bound for $B$. The program checks strictly positive lower bounds for $G$ and $J$, then compares four times their product to the square of the nonnegative upper bound for the right-hand side.
