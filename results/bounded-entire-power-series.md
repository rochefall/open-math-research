# When an entire power series is bounded on the real line

Let \(a_0,a_1,\ldots\) be real numbers and suppose \(F(z)=\sum_{n\ge0}a_nz^n\) has infinite radius of convergence. A test that is linear in the coefficients recovers the exact real-axis supremum, including the value \(+\infty\). Rüdinger also asks whether every bounded real-entire function is a scalar multiple of a cosine of a real-entire function. The Gaussian disproves that claim, even if finite sums and products of such cosines are allowed. [Andreas Rüdinger’s original problem](https://www.openproblemgarden.org/op/criterion_for_boundedness_of_power_series)

## A linear coefficient criterion

For rational \(u<v\), define the weighted coefficient sum
\[
D(u,v)=\sum_{n\ge0} a_n\,\frac{v^{n+1}-u^{n+1}}{(n+1)(v-u)}.
\]
Then
\[
\sup_{x\in\mathbb R}|F(x)|=\sup_{\substack{u,v\in\mathbb Q\\u<v}}|D(u,v)|.
\]
The series converges absolutely by uniform absolute convergence of \(F\) on \([u,v]\). Integrating term by term gives \(D(u,v)=(v-u)^{-1}\int_u^v F(x)\,dx\), so \(|D(u,v)|\) is at most the real-axis supremum. Conversely, for any \(x\), continuity makes the averages over rational intervals containing \(x\) and shrinking to \(x\) converge to \(F(x)\).

The test reduces to one nondecreasing sequence. At level \(k\ge1\), take the maximum of \(|D(j2^{-k},(j+1)2^{-k})|\) over the \(2k\,2^k\) adjacent dyadic intervals in \([-k,k]\). Each interval splits into two at the next level, and a parent average is the mean of its two child averages. The maxima therefore increase to the real-axis supremum. The argument applies equally when the supremum is infinite.

Only finite sums are needed in each inequality. Write \(D_N(u,v)\) for the sum defining \(D(u,v)\) truncated to \(n<N\). Boundedness is equivalent to the existence of one \(B\) such that, for every rational \(u<v\), \(|D_N(u,v)|\le B\) for all sufficiently large \(N\). In the forward direction take \(B>\sup_{\mathbb R}|F|\) and use \(D_N\to D\) on each interval. In the converse direction pass to the limit and apply the supremum formula.

## An even-moment criterion

The project’s existing proof addresses a moment criterion. The following calculation gives the exact norm limit and a formulation with finite Taylor polynomials. [TaifengYi’s earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/52683)

For \(r>0\) and integers \(m\ge1\), form the even coefficients of the formal \(2m\)-th power and set
\[
C(r,m)=\sum_{j\ge0}\frac{r^{2j}}{2j+1}
   \sum_{n_1+\cdots+n_{2m}=2j} a_{n_1}\cdots a_{n_{2m}}.
\]
The outer sum converges absolutely. In fact, the sum of the absolute values of the individual products after weighting is at most \((\sum_{n\ge0}|a_n|r^n)^{2m}\).

Then \(F\) is bounded on \(\mathbb R\) if and only if the sequence \(C(m,m)^{1/(2m)}\) is bounded, and its limit is \(\sup_{x\in\mathbb R}|F(x)|\). More generally, \(M\ge0\) is a valid bound if and only if \(C(r,m)\le M^{2m}\) for every \(r>0\) and \(m\ge1\).

To prove this, expand \(F^{2m}\) and integrate uniformly on \([-r,r]\). Odd powers integrate to zero. The normalized integral of \(x^{2j}\) is \(r^{2j}/(2j+1)\). Thus
\[
C(r,m)=\frac{1}{2r}\int_{-r}^{r}|F(x)|^{2m}\,dx.
\]
In particular \(C(r,m)\ge0\). If \(U=\sup_{\mathbb R}|F|\) is finite, the \(2m\)-th root of the normalized integral is at most \(U\). Conversely, for any \(0<t<U\), continuity gives a closed interval \(J\) of length \(\ell>0\) on which \(|F|\ge t\). For all large \(m\), \(J\subset[-m,m]\), and
\[
C(m,m)^{1/(2m)}\ge t\left(\frac{\ell}{2m}\right)^{1/(2m)}\longrightarrow t.
\]
Taking every such \(t\) also proves divergence to infinity when \(U=+\infty\). If \(U=0\), every \(C(r,m)\) vanishes. When the radius is held fixed and an interval with \(|F|>M\) lies inside it, the same estimate disproves the bound from sufficiently large \(m\).

All tests can also be stated using finite coefficient sums. Put \(P_N(z)=\sum_{n=0}^{N-1}a_nz^n\), and define \(C_N(r,m)\) by the formula for \(C(r,m)\) with all \(n_i<N\). For fixed \(r,m\), \(C_N(r,m)\to C(r,m)\). Equivalently, boundedness holds if and only if there is a single \(B>0\) such that for each integer \(m\ge1\), the finite inequality \(C_N(m,m)\le B^{2m}\) holds for all sufficiently large \(N\). A bounded \(F\) lets us take any \(B>\sup_{\mathbb R}|F|\) and use convergence for each \(m\). In the other direction the eventual bounds survive the limit first in \(N\), and then in \(m\).

There is no test that decides boundedness from a fixed finite prefix for arbitrary entire series. For any prescribed prefix \(p(z)=\sum_{j=0}^N a_jz^j\), take \(q(z)\) to be the degree-\(N\) truncation of \(e^{z^2}p(z)\). The bounded real-entire function \(e^{-z^2}q(z)\) has that prefix. Adding \(z^{N+1}\) leaves the prefix identical and gives a function unbounded on the real line. The same construction rules out a test that must halt after reading finitely many coefficients on every input.

## A counterexample to the cosine representation

The function \(G(z)=e^{-z^2}\) is real on the real line and \(0<G(x)\le1\) there. Suppose \(G=a\cos h\) on the real line for a real constant \(a\) and an entire function \(h\). The identity theorem extends the equality to \(\mathbb C\). Since \(G(0)=1\), \(a\ne0\). Take a complex \(z\) satisfying \(-z^2=\log|a|+i\pi\). Then \(G(z)=-|a|\) and \(z\ne0\). On the right, \(\cos h(z)=\pm1\), hence \(\sin h(z)=0\) and \(a\cos h\) has derivative zero at \(z\). On the left, \(G'(z)=-2zG(z)\ne0\).

The same \(G\) is outside the real algebra generated by the functions \(\cos h\) with \(h\) real on \(\mathbb R\). The product-to-sum identity reduces every element of this algebra to a finite linear combination of such cosines, with constants included through \(\cos 0\). An equality \(G=\sum_j c_j\cos h_j\) would therefore give a finite linear relation among exponentials with exponents \(-z^2\) and \(\pm i h_j(z)\). Group exponents whose differences are constant, absorbing each constant difference into its coefficient. The class of \(-z^2\) is a singleton with coefficient \(1\), since the real part of \(-x^2\mp i h_j(x)\) varies with real \(x\). The grouped relation contradicts Borel’s linear independence theorem for exponentials of entire functions with pairwise nonconstant differences. [Borel’s theorem as stated by Brownawell](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/algebraic-independence-of-certain-exponential-functions/1250D3A9560C412092E1DD588C4B5FBF)

## Lean verification

Lean 4.33.1 checked `linear_coefficient_criterion`, `moment_coefficient_criterion`, and the single-cosine disproof `no_single_cosine`, along with the Gaussian’s analyticity and real-axis bound. The two criteria assume convergence at every real point and derive absolute convergence as needed. The Lean interval sums omit the normalization factor and put the corresponding interval length on the bound. The audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The exact norm limits and the extension using Borel’s theorem are proved in this write-up.
