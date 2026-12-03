# Linear growth in the randomized straightedge-and-compass process

At every draw there is at least a two-thirds conditional probability of marking a new point, and the conditional mean number of new points is at least $5/3$. Almost surely the number $N_t$ of marked points after $t$ draws satisfies $\liminf N_t/t\ge5/3$, and every fixed pair is drawn only finitely often. The original question asks whether the process eventually marks every constructible point. [MathOverflow question](https://mathoverflow.net/questions/406391/a-randomized-version-of-straight-edge-and-compass-construction)

## A uniform lower bound on growth

Let $S$ be the current set of $N$ marked points. Order it by a linear projection that separates the points. Write a drawn pair as $(A,B)$ with projections in increasing order. The line and two circles determined by the pair contain the two reflections $2A-B$ and $2B-A$ as intersection points. The draw marks a new point if either reflection is missing.

Call a pair exceptional if both reflections are already marked. For a point $A$ of rank $i$, the possible points $B$ in exceptional pairs give distinct reflections below $A$, so there are at most $i-1$ such pairs. Take $r=\lfloor(N+1)/3\rfloor$. The exceptional pairs with $A$ in the first $r$ ranks therefore number at most $\binom r2$. For all other exceptional pairs, count by the rank $j$ of $B$. There are at most $j-r-1$ possible ranks for $A$, and at most $N-j$ distinct reflected points above $B$. Adding the two bounds gives at most
$$
\binom r2+\sum_{j=r+1}^N\min(j-r-1,N-j)
=\binom r2+\left\lfloor\frac{(N-r-1)^2}{4}\right\rfloor
\le\frac13\binom N2
$$
exceptional pairs. The last inequality follows by writing $N$ in its three residue classes modulo $3$. The counting bound before the inequality is attained for points in a collinear arithmetic progression. Thus at least two thirds of the uniformly drawn pairs yield a new point from a reflection alone.

## Counting individual new reflections

Count a reflection as an ordered pair of drawn points, with the first point as its center. A center of rank $i$ has at most $\min(i-1,N-i)$ pairs of marked points reflected into each other. Every such pair accounts for two ordered pairs whose reflection is already marked. The total number of ordered pairs whose reflection is already marked is therefore at most

$$
2\sum_{i=1}^N\min(i-1,N-i)=2\left\lfloor\frac{(N-1)^2}{4}\right\rfloor.
$$

Each unordered draw has two distinct reflections. The conditional mean of the number of new reflections in a state of size $N$ is at least

$$
2-\frac{2\lfloor(N-1)^2/4\rfloor}{\binom N2}
\ \ge\ 1+\frac1N.
$$

## Counting equilateral vertices

The two circles from the draw intersect at the two possible third vertices of an equilateral triangle on the drawn pair. These vertices lie off the pair's line and are distinct from the two reflections. In a set $S$ of $N$ marked points, let $E(S)$ count the equilateral triangles with all three vertices in $S$. Each such triangle accounts for one already marked third vertex on each of its three sides. The conditional mean number of new third vertices is therefore $2-3E(S)/\binom N2$.

Ábrego, Fernández-Merchant, Katz and Kolesnikov prove that $E(S)\le\lfloor(4N-1)(N-1)/18\rfloor$. Substitution gives a conditional mean of at least $2/3+1/(3N)$ new third vertices. Let $X_t$ count all new points among the two reflections and two third vertices from draw $t$. Combining the two bounds gives a conditional mean of at least $5/3+4/(3N)$, with $0\le X_t\le4$. [Theorem 1.1 in Ábrego et al.](https://arxiv.org/pdf/1501.00076#page=3)

The differences between $X_t$ and their conditional means are bounded martingale differences. The Azuma–Hoeffding inequality and Borel–Cantelli imply that their running average converges to zero almost surely. As $N_t\ge N_0+\sum_{s=1}^t X_s$, it follows that $\liminf_{t\to\infty} N_t/t\ge5/3$ almost surely. The same concentration bound gives $\Pr(N_t<\alpha t)\le e^{-c_\alpha t}$ for any fixed $0<\alpha<5/3$ and some $c_\alpha>0$ for all sufficiently large $t$.

## Consequences for any fixed pair

Set $g(N)=2/(N-1)$. After a draw that starts at size $N$ and gives $X\in\{0,1,2\}$ new reflections, the size is at least $N+X$. The decrease in $g$ is at least

$$
g(N)-g(N+X)=\frac{2X}{(N-1)(N+X-1)}\ \ge\ \frac{2X}{(N-1)(N+1)}.
$$

By the reflection bound, the conditional expected decrease is at least $2/(N(N-1))=1/\binom N2$. This is an upper bound on the conditional probability of drawing any given pair, including a pair with a point yet to be marked. Summing the expected decreases telescopes, so from size $N$ the conditional expected number of future draws of that pair is at most $2/(N-1)$. For $N\ge4$, using all four possible new points and $h(N)=6/(5(N-3))$ gives another bound. Indeed, when $0\le X\le4$ the decrease in $h$ is at least $6X/(5(N-3)(N+1))$. Its conditional mean is at least $2/((N-3)(N+1))\ge1/\binom N2$. The same telescoping argument gives the upper bound $6/(5(N-3))$.

In particular each fixed pair is drawn finitely often almost surely. There are only countably many constructible pairs, so this holds for them simultaneously. From any state with $N\ge4$, the conditional probability that a given pair is never drawn again is at least $1-2/(N-1)$.

The estimate concerns draws of a pair. A point constructible from that pair can also be produced by intersections involving other pairs, so these conclusions leave the original question open.

## Repeat draws and when they stop

Let $R_T$ count the draws through time $T$ whose unordered pair had already been selected. Almost surely there are finitely many repeat draws exactly when $\sum_{t\ge1}t/N_t^2$ converges. On paths where the series diverges,

$$
R_T\sim 2\sum_{t=1}^{T-1}\frac{t}{N_t^2}.
$$

After $t$ draws there are exactly $t-R_t$ distinct drawn pairs. The conditional probability of a repeat on draw $t+1$ is $p_t=(t-R_t)/\binom{N_t}{2}$. Let $A_T=\sum_{t<T}p_t$ and let $J_{t+1}$ indicate a repeat. The martingale with increments $(J_{t+1}-p_t)/(1+A_{t+1})$ has predictable squared variation at most

$$
\sum_{t\ge0}\frac{p_t}{(1+A_{t+1})^2}\le\int_0^\infty\frac{dx}{(1+x)^2}=1.
$$

The denominator $1+A_{t+1}$ is known before the next draw. The $L^2$ martingale convergence theorem gives almost-sure convergence. If $A_T$ diverges, Kronecker's lemma gives $(R_T-A_T)/(1+A_T)\to0$. If $A_T$ converges, summation by parts gives convergence of $R_T-A_T$, because $1+A_{t+1}$ then increases to a finite limit. In this case the increasing integer count $R_T$ eventually stops increasing.

For any $0<\alpha<5/3$ and $c>2/\alpha^2$, the bound $p_t\le t/\binom{N_t}{2}$ gives $p_t\le c/t$ on histories with $N_t\ge\alpha t$ for all sufficiently large $t$. Almost surely those histories occur at every sufficiently large time. Thus $\limsup A_T/\log T\le18/25$ by taking $\alpha$ up to $5/3$ and $c$ down to $2/\alpha^2$. The same bound holds for $\limsup R_T/\log T$ almost surely. Summing $c/t$ plus the exponentially small size-tail probability gives $\limsup\mathbb E[R_T]/\log T\le18/25$ as well.

The bounds $R_t=O(\log t)$ and $N_t\ge\alpha t$ eventually imply that

$$
\sum_{t\ge1}\left|p_t-\frac{2t}{N_t^2}\right|
\le\sum_{t\ge1}\left(\frac{2R_t}{N_t(N_t-1)}+\frac{2t}{N_t^2(N_t-1)}\right)<\infty.
$$

This proves the criterion and the asymptotic. If $N_t/t$ converges to a finite positive $\lambda$, then $R_T/\log T\to2/\lambda^2$ almost surely on that event. If $N_t$ eventually exceeds $c\,t(\log t)^{1/2+\varepsilon}$ with constants $c,\varepsilon>0$, there are only finitely many repeat draws almost surely on that event. The growth bounds above leave the actual convergence of the series open.

## The chance of reaching a fixed point on the next draw

Fix an unmarked point $P$. A newly drawn circle centered at $A$ and passing through $B$ contains $P$ exactly when $A$ lies on the perpendicular bisector of $PB$. Distinct marked points $B$ give distinct bisectors, since reflecting $P$ in its bisector recovers $B$. Hence the number of ordered choices $(A,B)$ offering a circle through $P$ is bounded by the number of incidences between the $N$ marked points and these $N$ lines. The Szemerédi–Trotter theorem gives $O(N^{4/3})$ such incidences. The conditional probability that the draw offers any circle through $P$ is at most $O(N^{-2/3})$. [Szemerédi and Trotter, Theorem 1](https://trotter.math.gatech.edu/papers/38.pdf#page=3)

For lines through $P$ that have yet to be drawn, let $k_\ell$ be the number of marks on $\ell$. These lines share no marked points, since $P$ is unmarked. The number of unordered draws that offer one of them is $\sum_\ell\binom{k_\ell}{2}$. If $r$ is the maximum of 1 and their occupancies, then this sum is at most $(r-1)N/2$. Marking $P$ requires introducing a new curve through it, so the conditional probability of marking it on the next draw is at most

$$
\frac{r-1}{N-1}+O(N^{-2/3}).
$$

These bounds isolate two quantities relevant to the original question. The proved linear lower bound for $N_t$ leaves the circle bound nonsummable, and the line bound depends on how marks concentrate on undrawn lines through $P$.
