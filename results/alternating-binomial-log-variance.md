# Strict monotonicity of the alternating binomial logarithm sequence

For each positive integer $p$, let

$$
c_p=\frac1p\sum_{k=1}^{p}(-1)^{k+1}\binom pk\log k,
\qquad
w_p=\frac1p\sum_{k=1}^{p}(-1)^{k+1}\binom pk(\log k)^2,
$$

and set $a_p=\pi^2/6+p w_p-p^2c_p^2$. Then $a_{p+1}<a_p$ for every $p\ge1$. [Original conjecture](https://math.stackexchange.com/questions/5128694/monotonicity-of-a-sequence-involving-alternating-binomial-sums-and-logarithms)

## Variance of the log of an exponential maximum

Let $M_p$ be the maximum of $p$ independent exponential random variables of rate $1$. For $x>0$, its distribution function is $(1-e^{-x})^p$, with density

$$
\sum_{k=1}^p (-1)^{k+1}\binom pk k e^{-kx}.
$$

For real $s>-1$, integrate $x^s$ against this density to obtain

$$
\mathbb E[e^{s\log M_p}]=\Gamma(1+s)S_p(s),
\qquad
S_p(s)=\sum_{k=1}^p(-1)^{k+1}\binom pk k^{-s}.
$$

The moment generating function is finite on a neighborhood of zero, so the second derivative of its logarithm at zero is $\operatorname{Var}(\log M_p)$. The binomial theorem gives $S_p(0)=1$, and differentiation gives $S_p'(0)=-pc_p$ and $S_p''(0)=pw_p$. Since $(\log\Gamma(1+s))''\vert_{s=0}=\zeta(2)=\pi^2/6$, we obtain $\operatorname{Var}(\log M_p)=a_p$. [Log-gamma expansion](https://dlmf.nist.gov/5.7.E3) · [Value of $\zeta(2)$](https://dlmf.nist.gov/25.6.E1)

## The quantile map shrinks logarithmic distances

For $U$ uniform on $(0,1)$, the variable $X_p=-\log(1-U^{1/p})$ has the law of $M_p$. Using the same $U$ for $X_{p+1}$ gives $X_{p+1}=f(X_p)$, where

$$
\alpha=\frac{p}{p+1},\qquad
f(x)=-\log\bigl(1-(1-e^{-x})^\alpha\bigr).
$$

The function is continuous at zero with $f(0)=0$. For $x>0$, let $t=1-e^{-x}\in(0,1)$. Differentiation gives $f'(x)=\alpha t^{\alpha-1}(1-t)/(1-t^\alpha)>0$. Its reciprocal can be written as

$$
\frac{1}{f'(x)}
=\frac{1}{1-t}\int_t^1(u/t)^{\alpha-1}\,du
=\int_0^1\bigl(1+(t^{-1}-1)v\bigr)^{\alpha-1}\,dv.
$$

As $t$ increases, the integrand strictly increases for every $v>0$, since $\alpha-1<0$. Thus $f'$ is strictly decreasing. For $0<x<y$, the mean value theorem on $[0,x]$ and $[x,y]$ gives $f(x)/x>(f(y)-f(x))/(y-x)$, so $f(y)/y<f(x)/x$. Together with $f'>0$, this yields

$$
0<\log f(y)-\log f(x)<\log y-\log x.
$$

## Strict comparison of the variances

Take an independent copy $X_p'$ of $X_p$ and put $X_{p+1}'=f(X_p')$. Because $X_p$ has a continuous distribution, $X_p\ne X_p'$ almost surely. The logarithmic distance inequality therefore gives

$$
\tfrac12\mathbb E[(\log X_{p+1}-\log X_{p+1}')^2]
<\tfrac12\mathbb E[(\log X_p-\log X_p')^2].
$$

For independent copies $Z,Z'$ with finite second moments, $\tfrac12\mathbb E[(Z-Z')^2]=\operatorname{Var}(Z)$. The two sides are consequently $a_{p+1}$ and $a_p$, respectively.
