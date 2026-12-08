# Upper bound for the planar Gilbert disk model

For the Poisson graph with connection distance 1, this certificate gives
\(\lambda_c \le 3209/1000\). The lower endpoint \(3849/5000 = 0.7698\)
is the bound allowed in the problem brief, rounded down from the estimate
of [Kong and Yeh](https://arxiv.org/abs/math/0610751v3).

## Comparison with triangular-lattice site percolation

Place the sites of an auxiliary triangular lattice at spacing \(s=533/1000\).
At each site \(v\) use the translated copy \(K_v=v+K\) of a rotation-invariant
convex polygon contained in the closed Voronoi hexagon. Distinct cells have
disjoint interiors, and the Poisson process almost surely places no points on
their boundaries. All six directions between neighboring cells are equivalent
under rotations of \(K\).

Suppose that, for every pair of neighboring sites \(v,w\) and every point
\(x\in K_v\), the intersection \(K_w\cap B(x,1)\) has area at least \(A>0\).
Start a breadth-first exploration at the lattice origin, with the added
origin as its representative. When processing an accepted site with
representative \(x\), test each of its previously untested neighbors \(w\)
once. Reveal the Poisson points of \(K_w\), and let \(E_w\) be the event that
some point is within distance 1 of \(x\). Given the history, the Poisson
process on \(K_w\) is fresh, so the conditional success probability is
\(q_w=1-\exp(-\lambda |K_w\cap B(x,1)|)\). It is at least
\(p=1-\exp(-\lambda A)\).

On \(E_w\), accept the site with probability \(p/q_w\) using a fresh independent
uniform draw and select one of the qualifying points as its representative.
Otherwise reject it. This makes the conditional acceptance probability equal
to \(p\) for every history. The sequence of revealed site labels therefore has
the same exploration law as independent site percolation with parameter
\(p\) and an occupied root. Every accepted site is joined to its predecessor
by a Gilbert edge between representatives. An infinite accepted cluster
gives an infinite Gilbert cluster containing the origin, since different
sites have different representatives almost surely. The triangular-lattice
site threshold is \(1/2\), as used in [Hall, Part (ii)](https://doi.org/10.1214/aop/1176992809).
It follows that \(\lambda A>\log 2\) suffices. Hall's comparison also uses
triangular site percolation. The exploration here retains the actual
representative and tests the accessible area of a fresh neighbor.

## Exact area calculation

Use coordinates \((x,z)\) for the Euclidean point \((x,\sqrt{3}\,z)\).
The triangular lattice generators in these coordinates are \((s,0)\) and
\((s/2,s/2)\). The Voronoi vertices are the six rotations through multiples
of 60 degrees of \((0,s/3)\). Each hexagon vertex is replaced by the two
points 9/100 of the way toward its neighboring vertices and the point 491/500
of the way from the center to the vertex. The checker verifies convexity,
containment in the hexagon, and rotation invariance.

Let \(D\) be the 96-sided convex polygon inscribed in
\(x^2+3z^2\le 1\) using the parametrization
\(((1-3t^2)/(1+3t^2),2t/(1+3t^2))\) at \(t=0,1/48,\ldots,15/48\),
then rotations in steps of 60 degrees. For \(u\in K\), write
\(F(u)=(K+(s,0))\cap(u+D)\). If \(u=\sum_i\alpha_i u_i\) is a convex
combination of the vertices of \(K\), convexity gives
\(\sum_i\alpha_i F(u_i)\subseteq F(u)\). By the planar Brunn–Minkowski
inequality, \(|F(u)|^{1/2}\ge\sum_i\alpha_i |F(u_i)|^{1/2}\).
Thus a lower bound on the intersection area at every vertex is a lower
bound throughout \(K\), and the same bound applies with the unit disk in
place of \(D\).

The checker clips the translated neighbor against each edge of \(D\) with
rational line intersections and computes every vertex-case area by the
shoelace formula. Multiplication by \(173205/100000 < \sqrt{3}\) gives a
lower bound in Euclidean area units. For the logarithm, the checker uses
the first eight terms of \(\log 2=2\sum_{n\ge0}(1/3)^{2n+1}/(2n+1)\)
and a geometric upper bound on the tail using the first omitted denominator.
The final strict comparison uses rational arithmetic throughout.
