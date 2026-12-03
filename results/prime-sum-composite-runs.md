# Arbitrarily long composite runs among even-indexed prime sums

Let $S_m$ be the sum of the first $m$ primes. For every $L\ge1$, there are arbitrarily large $n$ for which all of
$$
S_{2n},\ S_{2(n+1)},\ \ldots,\ S_{2(n+L-1)}
$$
are composite. The result follows from Shiu’s theorem on strings of consecutive primes in a fixed reduced residue class. Meštrović’s conjecture about the asymptotic number of prime sums remains open. [Shiu’s theorem](https://doi.org/10.1112/S0024610799007863) · [Meštrović’s Conjecture 3.3](https://arxiv.org/abs/1804.04198) · [MathOverflow question](https://mathoverflow.net/questions/434111/are-prime-numbers-among-sums-of-prime-numbers-distributed-as-frac-n2-lnn)

Choose distinct odd primes $q_0,\ldots,q_{L-1}$ and set $M=\prod_{j=0}^{L-1}q_j$. By the Chinese remainder theorem, choose a residue $r$ modulo $M$ such that
$$
r+2j\equiv0\pmod{q_j}\qquad(0\le j<L).
$$

Shiu's theorem provides arbitrarily late blocks of $2(M+L)$ consecutive primes, all congruent to one modulo $M$. Take such a block and let $b$ be the number of primes preceding the block. Take $u$ to be the smallest even integer with $u\ge b$. The partial sum $S_u$ can have any residue. Within the block,
$$
S_{u+2k}\equiv S_u+2k\pmod M
\qquad(0\le k\le M+L-2).
$$
As $k$ ranges from zero to $M-1$, these residues cover all classes modulo $M$, since $M$ is odd. Choose $k$ with $S_{u+2k}\equiv r\pmod M$. Then $S_{u+2(k+j)}$ is divisible by $q_j$ for every $0\le j<L$. Take the block late enough that the sums exceed every $q_j$. This gives the desired composite run beginning at $n=(u+2k)/2$.

The companion Lean file checks this argument with Shiu’s theorem as an explicit hypothesis.

## Simultaneous shifted runs

The same argument works with any step $d\ge1$ and any finite list of fixed shifts $(b_i,c_i)$ with $b_i,c_i\ge0$. For every $L\ge1$ there are arbitrarily large $n$ such that every number
$$
S_{d(n+j)+b_i}+c_i\qquad(0\le j<L)
$$
is composite, simultaneously for all listed shifts. Choose a different prime $q_{i,j}$ coprime to $d$ for each pair $(i,j)$. With their product as modulus, use the Chinese remainder theorem to impose $r+dj+b_i+c_i\equiv0\pmod{q_{i,j}}$. Within a sufficiently long block from Shiu’s theorem, take $u$ to be a multiple of $d$ near the start. The residues of $S_{u+dk}$ cover all classes over one period of $k$. Choosing the residue $r$ realizes every assigned divisor at once.

## An explicit run of 171 composite sums

The run $S_{2n}$ for $862{,}372\le n\le862{,}542$ has 171 terms. Its endpoint values are $23{,}101{,}560{,}925{,}915$ and $23{,}110{,}984{,}764{,}845$. The companion script `prime-sum-gap-example.py` reconstructs every sum with a prime sieve and verifies a proper divisor for each term.
