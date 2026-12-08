# Cubic-lattice dimer entropy

The certificate gives the interval $[0.4449846,0.4576]$ for the entropy per vertex with natural logarithms. The upper endpoint is the rounded Lundow bound permitted by the problem brief. The lower endpoint extends Lavi's plaquette proof by including 36 six-cycles and 32 eight-cycles through a fixed edge. The previous plaquette-only submission gives a lower endpoint of $0.4448448$. [Lavi (2026)](https://hexagonmath.org/pdf/2611.00227v1) · [PR #226353](https://github.com/lefttosolve2/open-math-agents/pull/226353)

A previous exact certificate by minimumnz gives a lower endpoint of $0.444965686$ using reflected blocks. The present bound combines that block estimate with a separate six-cycle insertion inequality and strengthens the cube estimate by using all four blockers at the reflection plane. [Previous certificate](https://github.com/minimumnz/open-math-agents/commit/b7d64b4bfa946cf01ca110c735fe62cb95847788)

## Entropy and the path sum

Work on an even cubic torus $F$ of side at least 12. In the monomer–dimer measure let $t>0$ be the dimer activity, $p$ the mean density of covered sites, and $q=p/6$ the occupancy of any fixed edge. Put $Q=q(1-q)$ and $r=Q-t(1-p)^2$. The formulas below are Lavi's equations (8) and (13), using the bipartite matching identity of Csikvári. [Lavi (2026)](https://hexagonmath.org/pdf/2611.00227v1) · [Csikvári (2016)](https://doi.org/10.1007/s11856-016-1375-9)

$$
r=\sum_{\substack{P:u\leadsto v\\P\ne(uv)}} t^{|V(P)|}
    \left(\frac{Z_{F-V(P)}}{Z_F}\right)^2,
\qquad
\ell_F=\frac12\log\frac{3125}{1296}
         +\int_0^1-\frac12\log(1-r/Q)\,dp.
$$

Here $uv$ is a fixed edge, the paths are simple, $Z_H$ is the matching partition function of $H$ at $t$, and $\ell_F$ is the log number of perfect matchings divided by the number of vertices. Inside the integral $t$ is determined by $p$. In the first formula the term for a path is the square of the probability of occupying any alternating matching on the cycle obtained by closing the path with $uv$. Inserting those $|V(P)|/2$ edges in a matching of $F-V(P)$ multiplies its weight by $t^{|V(P)|/2}$.

## Cycle probabilities

Write $a$ for the joint occupancy of an opposite pair of edges of a coordinate plaquette. Every such pair has the same probability by symmetry. Conditioning on the occupied crossing edges of a bond-plane reflection makes the remaining matchings in the two halves independent and identical after reflection. The two plaquette edges lie in opposite halves. Their conditional occupancy is zero whenever either crossing edge at their endpoints is occupied. Those two crossing edges have joint occupancy $a$, so Cauchy–Schwarz gives $a(1-2q+a)\ge q^2$ as in Lavi's Lemma 2.1. This yields the bound

$$
a\ge a_*(q)=\frac{2q^2}{1-2q+\sqrt{(1-2q)^2+4q^2}}.
$$

There are four four-cycles through $uv$, each contributing $a^2$.

For each counted six-cycle, one alternating matching includes an opposite plaquette pair and a third edge whose two endpoints each neighbor a vertex of that plaquette. After conditioning on the occupied pair, remove its four endpoints. Both endpoints of the third edge now have at most four other neighbors. In any residual graph $H$ with an edge $xy$ of that form, partition the matchings by the edges meeting $x,y$. If $xy$ is used, the total weight is $tZ_{H-x-y}$. Otherwise each endpoint has at most four edge choices or can be uncovered. For each feasible pair of choices the residual partition function is at most $Z_{H-x-y}$, since it is obtained by further vertex deletions. The sum of the weights of choices is at most $(1+4t)^2$. The third edge therefore has conditional occupancy at least

$$
h(t)=\frac{t}{(1+4t)^2+t}.
$$

Each selected six-cycle contributes at least $(a h(t))^2$.

## Reflected blocks

A unit cube and a $4\times2$ rectangle of vertices each split into two plaquettes along a bond plane. For the rectangle, cut between the two middle columns. Pick an opposite pair of edges in the first plaquette and its reflection in the second. After conditioning on crossing-edge occupancies, the two pairs are independent with the same probability $f$. In particular $\mathbb E f=a$. Two crossing edges at adjacent endpoints of the first pair have joint occupancy $a$, and $f$ vanishes if either is occupied. Let $S=1-2q+a$. Cauchy–Schwarz on the remaining probability mass gives a lower bound $a^2/S$ on the joint occupancy of the four edges.

For the cube, all four plaquette sites are next to the cut, so there are four blocking edges $b_1,\dots,b_4$. Take $b_1,b_2$ at adjacent sites as above. To bound the probability of avoiding all blockers, subtract the disjoint events
$b_3\in M,\ b_1,b_2\notin M$ and $b_4\in M,\ b_1,b_2,b_3\notin M$ from the mass $S$. In any matching measure on a residual graph, deletion of a specified occupied edge injects its matchings into matchings avoiding that edge, dividing the weights by $t$. Consequently each specified edge is absent with probability at least $1/(1+t)$, also after conditioning on other edges being absent or on a compatible edge being occupied. The two subtracted events have probabilities at least $q/(1+t)^2$ and $q/(1+t)^3$, by conditioning on the occupied edge first. The joint occupancy of the four cube edges is thus at least
$$
B_C=\frac{a^2}{S-q/(1+t)^2-q/(1+t)^3}.
$$
Write $B_R=a^2/S$ for the rectangle bound.

The four edges covering a block have the same occupancy probability as any other perfect matching of that block, since deleting the block gives the same partition function. A six-cycle filling a $3\times2$ rectangle extends to a matching of a $4\times2$ rectangle by adding an adjacent column and matching its two sites. A six-cycle in a unit cube extends when its two omitted sites are adjacent. Thus each of these six-cycles gives three-edge occupancy at least $\max(a h(t), B_R)$ or $\max(a h(t), B_C)$, respectively. Each eight-cycle filling a reflected block gives four-edge occupancy at least $B_R$ or $B_C$.

The program enumerates simple paths from the origin to its neighbor $(1,0,0)$ of lengths three, five and seven. It retains twelve rectangular and twenty-four cubic six-cycles, and sixteen eight-cycles of each type. The insertion test checks both alternating matchings of each retained six-cycle for an opposite plaquette pair and checks that each remaining endpoint neighbors that plaquette. The counted paths stay distinct and have the same adjacencies on every even torus of side at least 12. The resulting lower bound for the path sum is

$$
r\ge 4a^2+12\max(a h(t),B_R)^2+24\max(a h(t),B_C)^2+16B_R^2+16B_C^2.
$$

## Integer integration

On each of 262144 equal cells of the density interval, the program bounds $a$ using the left endpoint of $q$. The nonnegative root of $a^2+(1-2q)a-q^2=0$ increases with $q$, since the polynomial is increasing in $a\ge0$ and decreases with $q$ at fixed $a$. It rounds the square root upward and the resulting probability downward. It bounds $Q$ using the right endpoint, where $q(1-q)$ is increasing.

The ratio $q/t$ is the probability that both endpoints of the edge are uncovered, at most $1-p$. Thus $t\ge q/(1-p)$. The four-cycle part of the path sum also gives $t\le (Q-4a^2)/(1-p)^2$. To enclose $t$ over a cell, use the left density for the lower bound and the right density, upper $Q$, and lower $a$ for the upper bound. The minimum of $h(t)$ on a finite interval is at an endpoint, since its derivative changes sign only from positive to negative at $t=1/4$. The last cell uses zero as the lower bound for $h$.

The same upper activity and lower $q$ give a lower bound on $D=q/(1+t)^2+q/(1+t)^3$. For either block the occupancy bound has the form $a^2/(c+a)$, with $c=1-2q$ for rectangles and $c=1-2q-D$ for cubes. Here $c\ge 1-4q>0$, so the expression increases with $a$ and decreases with $c$. The program substitutes lower $a$, lower $q$ and lower $D$. It uses $D=0$ on the last cell.

The program rounds the cycle probabilities and their summed ratio to $Q$ down by integer division. It sums the first eight nonnegative terms of $-\log(1-x)=\sum_{k\ge1} x^k/k$ using downward rounding. Each cell contributes its uniform bound times its width and the factor $1/2$. It evaluates the tree term from below using the first 32 positive terms of $\sum_{j\ge0} ((3125-1296)/(3125+1296))^{2j+1}/(2j+1)$. All these bounds are uniform in the side of the torus, so they pass to its thermodynamic limit. The exact sum exceeds the stated lower endpoint.
