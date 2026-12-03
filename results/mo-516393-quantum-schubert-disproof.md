# A counterexample to quantum Schubert Cauchy positivity

The correction factor in Daniel Gismirov’s conjecture is **negative at positive inputs already for \(n=3\)**, when \(w_0w\) uses ordinary function composition. In the convention that instead gives the classical Schubert Cauchy identity, the correction factor fails to be symmetric, which also rules out the claimed Schur expansion. The symmetry obstruction persists in every rank \(n\ge 3\) for both conventions. [MathOverflow #516393](https://mathoverflow.net/questions/516393/positivity-and-stabilization-of-coefficients-in-a-generalized-cauchy-identity-fo)

## The six-term counterexample

Use one-line notation for permutations, so \(w_0w\) reverses the values of \(w\) and \(ww_0\) reverses its positions. For \(S_3\), the Fomin–Gelfand–Postnikov polynomials only use \(q_1\). Write \(a=x_1\), \(b=x_2\), \(c=y_1\), \(d=y_2\), and write \(q=q_1\). Set \(D=(a+c)(a+d)(b+c)\), the denominator in the question. The six polynomial entries and the two complement maps are as follows. [Fomin, Gelfand, and Postnikov, Figure 1 and §14](https://math.mit.edu/~apost/papers/qschub_journal.pdf#page=12)

| \(w\) | \(\mathfrak S_w(x;q)\) | \(w_0w\) | \(ww_0\) |
|---|---|---|---|
| \(123\) | \(1\) | \(321\) | \(321\) |
| \(213\) | \(a\) | \(231\) | \(312\) |
| \(132\) | \(a+b\) | \(312\) | \(231\) |
| \(231\) | \(ab+q\) | \(213\) | \(132\) |
| \(312\) | \(a^2-q\) | \(132\) | \(213\) |
| \(321\) | \(a(ab+q)\) | \(123\) | \(123\) |

Take \(x=y=(1/4,1/2)\) and \(q=1\). The polynomials in the displayed row order then have values
\[
1,\quad \frac14,\quad \frac34,\quad \frac98,\quad -\frac{15}{16},\quad \frac9{32}.
\]
The left-complement sum is
\[
2\left(\frac9{32}+\frac14\cdot\frac98+
               \frac34\cdot\left(-\frac{15}{16}\right)\right)
=-\frac9{32}.
\]
The denominator is \(9/32\), so **\(\mathcal R_3=-1\)**. Any Schur polynomial evaluated in positive variables is nonnegative by its tableau formula. A sum of products of such polynomials with nonnegative coefficients and positive Laurent monomials in \(q\) cannot have this value. This disproves the universal positivity claim.

The calculation also gives the full left-complement formula in rank three:
\[
\mathcal R_3
=1+\frac{a^2d+bc^2-abd-bcd+q(a-d)+q^{-1}(c-b)}{D}.
\]
For the opposite convention, the classical terms do sum to \(D\), and the same table gives
\[
\mathcal R_3^{\mathrm{right}}
=1+\frac{q}{(a+c)(b+c)}
   +\frac{q^{-1}}{(a+c)(a+d)}.
\]
With \(q=1\) and \(x=(1,2)\), its values at \(y=(3,4)\) and \(y=(4,3)\) are \(11/10\) and \(13/12\), respectively. Every \(s_\lambda(x)s_\mu(y)\) is separately symmetric in \(x\) and \(y\). Hence the right-complement ratio has no such expansion, even with signed coefficients.

## Obstruction in every rank

The stabilization question asks for a family in the ordinary ring of symmetric functions. Under the usual specializations of that ring to finitely many variables, the images must be symmetric. The two obstructions below hold for every \(n\ge 3\), so passing to a tail of the family does not restore this property.

### Left complement

Let \(N=n(n-1)/2\), let \(D_n=\prod_{i+j\le n}(x_i+y_j)\), and let \(X^\delta=\prod_{i=1}^{n-1}x_i^{n-i}\). Give the \(x,y\) variables degree one and hold the quantum parameters fixed. The numerator’s component of degree \(N\) is its classical part, by the weighted homogeneity of quantum Schubert polynomials. Write \(R_0\) for this classical part divided by \(D_n\). If the full ratio were symmetric in \(y\), then \(R_0\) would be symmetric too, by extracting the degree-zero coefficient after the simultaneous scaling \((x,y)\mapsto(tx,ty)\). [Fomin, Gelfand, and Postnikov, Proposition 3.8](https://math.mit.edu/~apost/papers/qschub_journal.pdf#page=12)

At \(y=0\), both the classical numerator and \(D_n\) equal \(X^\delta\). The terms linear in \(y\) in the classical numerator come from \(w=w_0s_i\), where \(s_i\) exchanges positions \(i\) and \(i+1\). The two Schubert polynomials in the corresponding term are
\[
\mathfrak S_{w_0s_i}(x)=\frac{X^\delta}{x_i},
\qquad
\mathfrak S_{s_i}(y)=y_1+\cdots+y_i.
\]
The first identity follows by taking the \(i\)-th divided difference of \(X^\delta\), since its exponents at \(i,i+1\) differ by one. The second is the simple-reflection Schubert polynomial. Differentiating the numerator and the denominator gives
\[
\left.\frac{\partial R_0}{\partial y_j}\right|_{y=0}
= \sum_{i=j}^{n-1}\frac1{x_i}
  -\sum_{i=1}^{n-j}\frac1{x_i}.
\]
For \(j=1\) this is zero. For \(j=2\) it is \(1/x_{n-1}-1/x_1\), a nonzero rational function for \(n\ge3\). This violates symmetry under exchanging \(y_1\) and \(y_2\). [Fomin, Gelfand, and Postnikov, §2.2](https://math.mit.edu/~apost/papers/qschub_journal.pdf#page=5)

### Right complement

For the right complement, the classical Cauchy numerator equals \(D_n\). Consider the degree \(-2\) part of the ratio in \(x,y\) and take the coefficient of the Laurent monomial \(q_1\). Exactly one quantum parameter can occur before dividing by \(D_n\), because inserting one parameter lowers the \(x,y\) degree by two. A term involving both an \(x\)-side quantum parameter and a \(y\)-side inverse parameter has smaller degree. Thus only quantization in the \(x\) variables contributes to this coefficient. [Classical Cauchy formula](https://link.springer.com/content/pdf/10.1007/s10801-008-0125-4.pdf#page=36) · [Fomin, Gelfand, and Postnikov, §3.3](https://math.mit.edu/~apost/papers/qschub_journal.pdf#page=11)

Group the factors of \(D_n\) by \(y_j\). The factor indexed by \(j\) is
\[
\sum_{k=0}^{n-j} e_k(x_1,\ldots,x_{n-j})\,y_j^{n-j-k}.
\]
Each prefix length occurs once. The quantization map therefore replaces each \(e_k\) by its quantum elementary counterpart in that factor. The new factor is the tridiagonal determinant with diagonal \(x_i+y_j\), superdiagonal \(q_i\), and subdiagonal \(-1\). Its term linear in \(q_1\) uses the transposition of rows and columns \(1,2\), and removes the two diagonal factors \(x_1+y_j\) and \(x_2+y_j\). Hence the coefficient of \(q_1\) in the degree \(-2\) part of the ratio is
\[
\sum_{j=1}^{n-2}\frac{1}{(x_1+y_j)(x_2+y_j)}.
\]
It depends on \(y_1\) and is independent of \(y_{n-1}\). If the question uses one scalar \(q\) for all quantum parameters, the coefficient instead sums \(1/((x_i+y_j)(x_{i+1}+y_j))\) over \(i+j\le n-1\). That expression also depends on \(y_1\) and is independent of \(y_{n-1}\). Both formulas violate symmetry under exchanging these variables. [Fomin, Gelfand, and Postnikov, equation (3.5) and §3.3](https://math.mit.edu/~apost/papers/qschub_journal.pdf#page=10)

## Verification

Lean 4.33.1 checks the two permutations of the six entries, the symbolic product formulas, the negative value, and the right-complement symmetry obstruction in rank three, using only standard axioms. The every-rank argument above is a written proof. An independent exact calculation from the published rank-four table also agrees with both formulas used in that argument. Sam Hopkins and Matt Samuel raised the symmetry and divisibility questions in comments on the original post. [Lean file](mo-516393-quantum-schubert.lean) · [Original discussion](https://mathoverflow.net/questions/516393/positivity-and-stabilization-of-coefficients-in-a-generalized-cauchy-identity-fo)
