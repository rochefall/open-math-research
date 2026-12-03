# The prime-square pole in Ferreira’s continuation argument

Proposition 2.18 of Ferreira’s *Real exponential sums over primes and prime gaps*, version 4, asserts that $\tau_\lambda(s)-1/s$ extends holomorphically across the imaginary axis for $0<\lambda<1$. It already fails at $s=0$ for every such parameter. The obstruction at $\lambda=1/2$ was reported in Formal Conjectures issue #8902. The calculation here extends it to all the parameters in the preprint. The eventual Legendre conjecture remains open. [Ferreira, Proposition 2.18](https://arxiv.org/pdf/2307.08725v4#page=15) · [Formal Conjectures issue #8902](https://github.com/google-deepmind/formal-conjectures/issues/8902)

## What regularity at the origin would imply

Fix $a=1-\lambda>0$ and use Ferreira’s function, for $s>0$,

$$
\tau_\lambda(s)=a\sum_p (\log p)p^{-\lambda}e^{-sp^a}.
$$

Put $\Phi(w)=\sum_p(\log p)p^{-w}$ for $\Re w>1$. Absolute convergence gives the Mellin transform

$$
M_\lambda(z)=\int_0^\infty \tau_\lambda(s)s^{z-1}\,ds
=a\Gamma(z)\Phi(\lambda+az)\qquad(\Re z>1).
$$

For $s\ge1$ the sum decays exponentially, so the integral over any interval $[r,\infty)$ with $r>0$ is entire in $z$. Suppose $f(s)=\tau_\lambda(s)-1/s$ were holomorphic at $0$. Choose $r>0$ inside its Taylor disk and write $f(s)=\sum_{k=0}^{N-1}c_k s^k+O(s^N)$ for $0<s\le r$. The integral over $(0,r)$ continues to $\Re z>-N$ as

$$
\frac{r^{z-1}}{z-1}+\sum_{k=0}^{N-1}c_k\frac{r^{z+k}}{z+k}+R_N(z),
$$

where $R_N$ is holomorphic on that half-plane. Consequently the only possible poles of $M_\lambda$ are simple poles at $1,0,-1,-2,\ldots$. The same conclusion would follow from a smooth one-sided extension of $f$ to $s=0$, since Taylor’s theorem would give the same remainders to every order.

## The actual pole

The logarithmic derivative of the Euler product gives, initially for $\Re w>1$,

$$
\Phi(w)=-\frac{\zeta'(w)}{\zeta(w)}-\Phi(2w)-\sum_{m\ge3}\Phi(mw).
$$

The full tail with $m\ge2$ converges normally for $\Re w>1/2$, giving a meromorphic continuation of $\Phi$ there. The tail with $m\ge3$ converges normally for $\Re w>1/3$. Using the first continuation in $\Phi(2w)$ therefore continues the displayed identity to $\Re w>1/3$.

Near $w=1/2$, $-\zeta'(w)/\zeta(w)$ is regular. Indeed, $\zeta(1/2)\ne0$ follows from the alternating eta series. The pole of $\Phi(w)$ at $w=1$ has residue 1, so the prime-square term $-\Phi(2w)$ gives $\Phi(w)$ a pole at $w=1/2$ of residue $-1/2$. Hence the Mellin transform has local expression

$$
M_\lambda(z)=\Gamma(z)\left(-\frac1{2(z-z_0)}+O(1)\right),\qquad
z_0=\frac{1/2-\lambda}{1-\lambda}<1,
$$

with the bounded part holomorphic. The two continuations agree by the identity theorem for meromorphic functions.

If $z_0$ is a nonpositive integer, the Gamma pole makes this a double pole. Otherwise Gamma is finite and nonzero there, giving a simple pole away from the permitted locations. Both cases contradict the proposed regularity of $f$.

For $\lambda=1/2$, this recovers the known double-pole coefficient $-1/2$ at $z=0$. More generally, a double pole occurs at $z=-k$ when $\lambda=1-1/(2(k+1))$, for integers $k\ge0$. Its leading coefficient is $(-1)^{k+1}/(2k!)$.

## Consequence for the cited proof

The obstruction concerns the analytic continuation asserted in Proposition 2.18. The short-interval prime asymptotic in Theorem 2.19 and the eventual Legendre statement in Proposition 4.6 depend on that step. The calculation leaves the truth of those prime-distribution statements open. [Ferreira, Theorem 2.19 and Proposition 4.6](https://arxiv.org/html/2307.08725v4)

## Further real Mellin poles

Möbius inversion of the Euler-product identity gives

$$
\Phi(w)=\sum_{q\ge1}\mu(q)\frac{-\zeta'(qw)}{\zeta(qw)}.
$$

The identity first holds by absolute convergence for $\Re w>1$. The series continues $\Phi$ meromorphically to $\Re w>0$. On a compact subset of that half-plane let $\delta$ be the minimum real part. For $q\delta>2$, the absolute value of the $q$th logarithmic derivative is bounded by $2^{2-q\delta}\sum_{n\ge2}\Lambda(n)n^{-2}$, so the tail converges locally uniformly. Here $\Lambda$ is the von Mangoldt function.

On the positive real axis, $\zeta$ has its pole at 1 and has no zeros. This follows from the alternating eta series below 1 and the Euler product above 1. Thus at $w=1/q$ only the $q$th summand can have a pole. For each squarefree $q$, its residue is $\mu(q)/q$. For each fixed $\lambda$ this gives Mellin poles at $z=(1/q-\lambda)/(1-\lambda)$, since Gamma has no zeros. These poles accumulate at $-\lambda/(1-\lambda)$ along the real axis and prevent a meromorphic continuation across that point.
