# Exact degree of the sign-sum polynomial

For the polynomials \(P_n,Q_n,f_n\) in the question, let \(d=2^{n-1}\) and \(H_n(x)=f_n(x)-x^d\). Then \(H_n=0\) for \(n=1,2,3\). For every \(n\ge4\),
\[
\deg H_n=d-2n,\qquad
v_2(\operatorname{lc}H_n)=3n-4-v_2(n).
\]
In particular, the leading coefficient is a nonzero integer divisible by \(64\). The exact valuation settles the nonvanishing step left open in the original answer. [Original question and answer](https://math.stackexchange.com/questions/5019227/prove-that-f-n-x2n-1-has-degree-2n-1-2n-and-the-leading-coefficient/5020673#5020673)

## Which coefficients can survive

Write \(\zeta=e^{\pi i/n}\), \(z_j=\zeta^j\), and \(s_\mu=\sum_{j=1}^n\mu_j z_j\) for a sign vector \(\mu\in\{\pm1\}^n\). Let
\[
G_\pm(t)=\prod_{\prod_j\mu_j=\pm1}(1-s_\mu t),
\qquad
F(t)=\frac{G_+(t)+G_-(t)}2.
\]
Each sign class has \(d\) elements, so \(x^dF(x^{-1})=f_n(x)\). Multiplication of \(s_\mu\) by \(\zeta\) cyclically shifts the signs and negates the sign that wraps around, since \(\zeta^n=-1\). It therefore interchanges the two sign classes. Thus \(G_+(\zeta t)=G_-(t)\) and \(F(\zeta t)=F(t)\). Because \(\zeta\) has order \(2n\), only multiples of \(2n\) occur in \(F\), apart from its constant term \(1\). This proves the small cases and the degree upper bound. The same substitution shows that \([t^{2n}]G_+=[t^{2n}]G_-\).

The common coefficient \([t^{2n}]G_+\) is an algebraic integer, since every root sum is one. To see that it is rational, take any cyclotomic automorphism \(\zeta\mapsto\zeta^a\) with \(\gcd(a,2n)=1\). This permutes the pairs \(\{z_j,-z_j\}\). The sign changes on their chosen representatives multiply the sign product by a fixed sign independent of \(\mu\). Hence the automorphism either preserves both polynomials or swaps them. Their common coefficient is fixed by every automorphism, so it is an integer.

## Computing the first candidate

Write \(S_m=\sum_{\prod_j\mu_j=1} s_\mu^m\). The parity filter gives the formal identity
\[
\sum_{m\ge0}\frac{S_m}{m!}t^m
=2^{n-1}\left(\prod_j\cosh(tz_j)+\prod_j\sinh(tz_j)\right).
\]
The even series \(\log\cosh u\) and \(\log(\sinh u/u)\) have zero constant term. In a sum of either series over \(u=tz_j\), the powers \(t^{2r}\) with \(n\nmid r\) vanish because the \(z_j^2\) are the full set of \(n\)-th roots of unity. Consequently the cosh product has no terms in degrees \(1,\ldots,2n-1\). The sinh product is
\[
t^n\Big(\prod_j z_j\Big)
\exp\left(\sum_j\log\frac{\sinh(tz_j)}{tz_j}\right),
\]
so its only term through degree \(2n\) has degree \(n\).

Define the Bernoulli numbers by \(u/(e^u-1)=\sum_{m\ge0}B_m u^m/m!\). From \(\tanh u=2\coth(2u)-\coth u\) and \((\log\cosh u)'=\tanh u\), the coefficient in degree \(2n\) of \(\log\cosh u\) is
\[
\frac{2^{2n}(2^{2n}-1)B_{2n}}{2n(2n)!}.
\]
Summing over the \(z_j\) multiplies this coefficient by \(n\). Exponentiation preserves it because all lower positive degrees vanish. It follows that
\[
S_n=2^{n-1}n!\prod_j z_j,\qquad
S_{2n}=2^{3n-2}(2^{2n}-1)B_{2n}.
\]
Every other \(S_m\) for \(1\le m<2n\) is zero. This coefficient formula was previously proved using the same generating-function calculation. [HackR’s coefficient formula](https://math.stackexchange.com/a/5140972)

Since \(\log G_+(t)=-\sum_{m\ge1} S_mt^m/m\), the common coefficient in degree \(2n\) is
\[
C_n=\frac{S_n^2}{2n^2}-\frac{S_{2n}}{2n}
=(-1)^{n+1}2^{2n-3}((n-1)!)^2
-\frac{2^{3n-3}(2^{2n}-1)B_{2n}}{n},
\]
where \((\prod_j z_j)^2=(-1)^{n+1}\).

## The terms cannot cancel

The von Staudt–Clausen theorem gives \(v_2(B_{2n})=-1\) for \(n\ge1\). Its correction sum has one term \(1/2\), with all other terms having odd denominator. The Bernoulli term in \(C_n\) therefore has valuation \(3n-4-v_2(n)\), since \(2^{2n}-1\) is odd. [von Staudt–Clausen theorem](https://dlmf.nist.gov/24.10#i)

The factorial term has valuation \(2n-3+2v_2((n-1)!)\). At \(n=4\) the factorial and Bernoulli valuations are \(7\) and \(6\), respectively. For \(n\ge5\), count one factor of \(2\) for every even integer through \(n-1\), and a second factor from \(4\). This gives
\[
2v_2((n-1)!)\ge 2\left\lfloor\frac{n-1}{2}\right\rfloor+2\ge n.
\]
Thus the factorial valuation is at least \(3n-3\), strictly larger than the Bernoulli valuation. The valuation of the difference equals the smaller valuation, and \(C_n\) is nonzero. For \(n\ge5\) the bound \(v_2(n)\le n-1\) gives \(v_2(C_n)\ge2n-3\ge7\), while \(C_4=-64\). Together with the support calculation, this proves both parts of the original conjecture.

For the related symmetric-polynomial question, write the generic sign average as a polynomial in \(x\) and \(E_j=e_j(y_1^2,\ldots,y_n^2)\). Its invariance under sign flips and permutations of the \(y_j\) gives that representation. Give \(x\) weight \(1\) and \(E_j\) weight \(2j\). Subtracting the value at \(E_n=0\) leaves a weighted-homogeneous polynomial divisible by \(E_n\). Its highest possible \(x\)-term is \(cE_nx^{d-2n}\). The cyclotomic specialization gives \(E_1=\cdots=E_{n-1}=0\) and \(E_n=(-1)^{n+1}\), so \(c=(-1)^{n+1}C_n\). The exact degree and valuation therefore hold for that generic coefficient as well. [Related symmetric-polynomial question](https://math.stackexchange.com/questions/4898529/patterns-in-the-minimal-polynomial-of-sum-of-square-roots/5024129#5024129)

## Verification

Lean 4.33.1 verifies the Bernoulli valuation, nonvanishing and exact valuation of the coefficient formula, and the resulting integer divisibility using only standard axioms. The derivation of the coefficient from the original polynomial is given above. Independently, exact arithmetic in the cyclotomic quotient rings verifies the polynomial coefficients directly for \(1\le n\le15\). [Lean verification](mse-5019227-sign-polynomial-valuation.lean)
