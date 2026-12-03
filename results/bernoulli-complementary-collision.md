# Entropy concavity for a single complementary collision

**Theorem.** Let \(X_1,\ldots,X_n\) be independent Bernoulli variables with freely varying biases \(p_1,\ldots,p_n\), where \(n\ge3\). Suppose an observation identifies exactly one pair of complementary outcomes of \((X_1,\ldots,X_n)\) and distinguishes every other outcome. Its Shannon entropy is strictly concave in the biases on the closed cube \([0,1]^n\).

In particular, for positive \(a\ne b\), the entropy of \(aX_1+bX_2+(a+b)X_3\) is strictly jointly concave in the three biases. This settles Case 2 for independently varying biases in Amir's MathOverflow answer. The only equal subset sums come from \((1,1,0)\) and \((0,0,1)\). For any weighted Bernoulli sum with exactly one colliding pair, the two configurations must be complementary. If they shared a bit, flipping that bit in both configurations would give a second colliding pair. [MathOverflow discussion, Case 2](https://mathoverflow.net/questions/514729/a-recursive-overlap-construction-of-finite-bernoulli-sum-laws-and-an-entropy-con/515134#515134)

## Entropy and its Hessian

Complementing selected bits is an affine change of the bias coordinates. It suffices to merge the all-zero and all-one outcomes. Put \(q_i=1-p_i\), \(A=\prod_i q_i\), \(B=\prod_i p_i\), and \(D=A+B\). Let \(h(p)=-p\log p-(1-p)\log(1-p)\). The entropy of the observation is
\[
H(p)=\sum_i h(p_i)+A\log A+B\log B-D\log D.
\]
The product outcomes initially have entropy \(\sum_i h(p_i)\), and merging replaces \(-A\log A-B\log B\) by \(-D\log D\).

Work on the open cube and write \(s_i=\sqrt{p_iq_i}\). Scale the Hessian on both sides by the diagonal matrix with entries \(s_i\) and call the resulting matrix \(M\). Define
\[
K=\frac{AB}{D},\qquad
\lambda=A\log(D/A),\qquad \mu=B\log(D/B).
\]
The entries are
\[
 M_{ii}=-1+\frac{K}{s_i^2},\qquad
 M_{ij}=\frac{K-\lambda p_i p_j-\mu q_i q_j}{s_i s_j}\quad(i\ne j).
\]
To obtain them, use \(h''(p_i)=-1/(p_iq_i)\) and the fact that \(A\) and \(B\) are affine in each bias separately. In any direction, the part from differentiating the logarithms once more is
\[
\frac{(A')^2}{A}+\frac{(B')^2}{B}-\frac{(A'+B')^2}{D}
=K\left(\frac{A'}A-\frac{B'}B\right)^2.
\]
The remaining terms are \(A''\log(A/D)+B''\log(B/D)\). Their scaled off-diagonal entries are the two negative logarithmic terms displayed above.

## Absolute row bounds

Fix \(i\ne j\), and write \(r=p_i\), \(x=p_j\), \(a=\prod_{k\ne i}q_k\), \(b=\prod_{k\ne i}p_k\), and \(s=\prod_{k\ne i,j}s_k\). Thus \(D=(1-r)a+rb\). The magnitude of the negative diagonal in row \(i\) is
\[
E_i=1-\frac{ab}{D}.
\]
In particular \(E_i>0\), since
\[
D-ab=(1-r)a(1-b)+rb(1-a)>0.
\]
Put \(c=2^{-(n-2)}\). We will bound separately the two positive quantities whose difference is \(M_{ij}\).

**The term with \(K\).** We have \(K/(s_i s_j)=s\sqrt{ab\,r(1-r)}/D\). Choose any \(k\) other than \(i,j\). Since \(a\le q_k\) and \(b\le p_k\), we have \(s_k^2\le(1-a)(1-b)\). All remaining factors in \(s\) are at most \(1/2\), so \(s\le 2c\sqrt{(1-a)(1-b)}\). The arithmetic–geometric mean inequality gives
\[
 D-ab\ \ge\ 2\sqrt{ab\,r(1-r)(1-a)(1-b)}.
\]
It follows that \(K/(s_i s_j)\le cE_i\).

**The logarithmic terms.** The inequality \(\log(1+z)\le\sqrt z\) holds for \(z\ge0\). Indeed, the derivative of \(t-\log(1+t^2)\) is \((t-1)^2/(1+t^2)\) for \(t\ge0\). Therefore \(\lambda,\mu\le\sqrt{AB}\), and
\[
\frac{\lambda p_i p_j+\mu q_i q_j}{s_i s_j}
   \le s\bigl(rx+(1-r)(1-x)\bigr).
\]
The weighted harmonic mean bound gives \(ab/D\le(1-r)b+ra\), because multiplying by \(D\) leaves the nonnegative difference \(r(1-r)(a-b)^2\). Since \(a\le1-x\), \(b\le x\), and \(s\le c\), the right-hand side is at most \(cE_i\).

Both quantities are strictly positive on the open cube, so \(|M_{ij}|<cE_i\). Summing over \(j\ne i\) gives
\[
\sum_{j\ne i}|M_{ij}| < (n-1)2^{-(n-2)}E_i\le E_i.
\]
Consequently \(M\) is negative definite. In detail, \(2|u_i u_j|\le u_i^2+u_j^2\) bounds its quadratic form by \(\sum_i(-E_i+\sum_{j\ne i}|M_{ij}|)u_i^2\), which is strictly negative for any nonzero \(u\). The diagonal scaling is invertible on the open cube, so the Hessian of \(H\) is also negative definite there.

Finally, entropy is continuous on the closed cube by the convention \(0\log0=0\). For any segment between distinct bias vectors, either its relative interior lies in the open cube or one bias is fixed at 0 or 1 throughout the segment. In the former case the second derivative along the segment is strictly negative on its relative interior. Continuity gives concavity through the endpoints, and equality at any interior point would make the function affine along the segment. In the latter case the two complementary outcomes cannot both occur, so the entropy on the segment is \(\sum_i h(p_i)\), which is strictly concave along every nonconstant segment.

## Lean verification

`ComplementaryCollision.entropy_concave` verifies joint concavity of the displayed entropy formula on the closed cube for every finite number of biases at least three. It includes the derivative formulas and the Hessian bound. The strict inequality and the identification of the formula with the entropy of the observation are proved above. Lean 4.33.1 checked the file with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The common-bias conjecture in the original post allows arbitrarily many simultaneous collisions and remains open. [Original conjecture](https://mathoverflow.net/questions/514729/a-recursive-overlap-construction-of-finite-bernoulli-sum-laws-and-an-entropy-con)
