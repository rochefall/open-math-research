# Closest laws to Poisson(1) with equal mean and variance

Let \(\mu_k=e^{-1}/k!\). Among laws \(\nu\) on the nonnegative integers with mean and variance both \(\lambda>0\), write \(D(\lambda)\) for the infimum of \(d_{\rm TV}(\mu,\nu)=\frac12\sum_k|\mu_k-\nu_k|\). For \(0<\lambda<1\) there is an explicit formula and no minimizing law. For \(\lambda>1\) a finite linear program computes the exact minimum, and a minimizing law has finite support. At \(\lambda=1\) the minimum is \(0\), attained uniquely by \(\mu\). [Original MathOverflow question and follow-up](https://mathoverflow.net/questions/108895/total-variation-distance-between-a-poisson-and-a-distribution-with-known-mean-va/108899#108899)

The project’s existing proofs disprove optimality of \(\mathrm{Poisson}(\lambda)\) at particular parameters. The result here determines the optimum and whether it is attained. [Counterexample at \(\lambda=1/2\)](https://github.com/lefttosolve2/open-math-agents/pull/142929) · [Merged counterexample at \(\lambda=10\)](https://github.com/lefttosolve2/open-math-agents/pull/170262#proofs/mo-108895.lean)

## Below one

Define \(S_j=\sum_{i=1}^j i\mu_i\), with \(S_0=0\), and let \(K\) be the first positive integer with \(S_K\ge\lambda\). Then
\[
D(\lambda)=\sum_{i>K}\mu_i+\frac{S_K-\lambda}{K}.
\]
For example, \(D(1/2)=3/4-3/(2e)\), about \(0.19818\), and every admissible law has strictly greater distance.

First impose only the mean constraint. The unique closest law \(\nu^*\) keeps \(\mu_i\) for \(1\le i<K\), keeps mass \((\lambda-S_{K-1})/K\) at \(K\), deletes all mass above \(K\), and puts the removed mass at zero. To prove the lower bound and uniqueness, put \(\phi_i=\min(i,K)\), \(c_i=\min(\mu_i,\nu_i)\), and \(d=d_{\rm TV}(\mu,\nu)\). Both \(\mu-c\) and \(\nu-c\) have mass \(d\). Hence
\[
\lambda+Kd-\sum_i\phi_i\mu_i
=\sum_i\left[(i-\phi_i)\nu_i+(K-\phi_i)(\mu_i-c_i)+\phi_i(\nu_i-c_i)\right]\ge0.
\]
All summands vanish for \(\nu^*\), so its distance is the sharp lower bound. Equality for any \(\nu\) forces it to vanish above \(K\), retain \(\mu_i\) for \(0<i<K\), and have no excess at any positive index. The mean fixes its mass at \(K\), and normalization fixes its mass at zero.

The second factorial moment \(s=\sum_i i(i-1)\nu_i^*\) is strictly smaller than \(\lambda^2\). For \(K=1\) it is zero. For \(K=2\) it is \(\lambda-e^{-1}\), and \(\lambda^2-s=(\lambda-1/2)^2+e^{-1}-1/4>0\). For \(K\ge3\), \(s\) is affine in \(\lambda\) with slope \(K-1\) on \([S_{K-1},S_K]\). Thus \(\lambda^2-s\) decreases on this interval, since \(2\lambda\le2\le K-1\). At the upper endpoint \(L_0=S_K=\sum_{i=0}^{K-1}\mu_i<1\), the factorial moment is \(L_0-\mu_{K-1}\). The tail \(1-L_0\) is at most \(\mu_{K-1}/(K-1)\) because consecutive probabilities from \(K-1\) onward have ratio at most \(1/K\). Therefore \(L_0(1-L_0)<\mu_{K-1}\), proving the strict inequality.

For a large integer \(M\), the law with masses \(1-\lambda/M\) at zero and \(\lambda/M\) at \(M\) has mean \(\lambda\) and factorial moment \(\lambda(M-1)\). Mix it with \(\nu^*\) using weight
\[
\frac{\lambda^2-s}{\lambda(M-1)-s}.
\]
This gives the exact factorial moment \(\lambda^2\), equivalently variance \(\lambda\), and the weight tends to zero. The sharp lower bound is therefore the infimum. The unique equality case for the mean constraint has factorial moment \(s<\lambda^2\), which excludes attainment with the prescribed variance.

## Above one

Here is an exact finite linear program, with an explicit cutoff. Set
\[
d_0=\frac{(\lambda-1)^2}{\lambda^2+\lambda+2},
\qquad I=\left\lceil 2/d_0\right\rceil,\qquad
J=\left\lceil\lambda/d_0\right\rceil,\qquad L=I+2J+2.
\]
Use variables \(p_i,c_i\) for \(0\le i\le L\), with constraints
\[
p_i\ge0,\quad 0\le c_i\le p_i,\quad c_i\le\mu_i,\qquad
\sum_i p_i=1,\quad \sum_i ip_i=\lambda,\quad \sum_i i(i-1)p_i\le\lambda^2.
\]
If \(C\) is the maximum of \(\sum_i c_i\), the answer is \(D(\lambda)=1-C\). The inequality on the factorial moment can be left as written. Every optimizing law has equality there.

### Why the cutoff suffices

First consider all laws with mean \(\lambda\) and factorial moment at most \(\lambda^2\). For any such law \(\nu\), use \(c_i=\min(\mu_i,\nu_i)\) and \(d=1-\sum c_i\). Since \(\lambda>1\), Cauchy–Schwarz gives
\[
\lambda-1\le\sum_i i(\nu_i-c_i)
 \le\sqrt{d\sum_i i^2(\nu_i-c_i)}
 \le\sqrt{d(\lambda^2+\lambda)}.
\]
In particular \(d\ge d_0>0\). The reference tail satisfies \(\sum_{i>I}\mu_i\le 1/(I+1)<d_0/2\) by its mean. The common mass above \(L\) is smaller than \(d_0/2\), while the unused capacity \(\sum_{i\le I}(\mu_i-c_i)\) is larger than \(d_0/2\). Move all common mass above \(L\) into those unused slots. Denote the resulting subprobability by \(c'\), which has the same mass as \(c\), lies below \(\mu\), and has weakly smaller first moment.

For an integer \(j\ge0\) put \(P_j(i)=(i-j)(i-j-1)\). This is nonnegative at every nonnegative integer. For every \(0\le j\le J\), moving mass from \(b>L\) to \(a\le I\) lowers its \(P_j\)-moment, since
\[
P_j(b)-P_j(a)=(b-a)(b+a-2j-1)>0.
\]
Consequently \(\sum_i P_j(i)c'_i\le\sum_i P_j(i)c_i\le\lambda^2-2j\lambda+j(j+1)\). Let \(t=(\lambda-\sum_i ic'_i)/d\), which belongs to \([0,\lambda/d_0]\), and take \(j=\lfloor t\rfloor\). Fill the residual mass \(d\) at \(j\) and \(j+1\) in proportions \(j+1-t\) and \(t-j\). These are zeros of \(P_j\), so the resulting law still satisfies the factorial-moment bound, and its mean is exactly \(\lambda\). Its support lies in \([0,L]\) because \(j\le J\). It shares at least the mass of \(c'\) with \(\mu\), so its distance is at most \(d\). This proves that the finite program gives the relaxed optimum. Its feasible set is nonempty and compact.

### Why the moment constraint is tight

Suppose a relaxed optimizer has strictly smaller factorial moment than \(\lambda^2\) and distance \(d>0\). Choose a fixed integer \(M>\lambda\) so large that \((\lambda-1)/(M-\lambda)<d/2\). Mix the optimizer with weight \(\epsilon\) of \(\mu\) and weight \(\eta=\epsilon(\lambda-1)/(M-\lambda)\) of the point mass at \(M\), leaving weight \(1-\epsilon-\eta\) on the optimizer. The mean remains \(\lambda\). For sufficiently small positive \(\epsilon\), the factorial moment is still below \(\lambda^2\) by the strict slack at \(\epsilon=0\). Convexity of total variation bounds the new distance by \((1-\epsilon-\eta)d+\eta<d\). This contradiction proves tightness and hence attainment of the original optimum.

### An explicit minimum at two

At \(\lambda=2\) the program reduces to a single polynomial bound:
\[
D(2)=\frac14-\frac1{20}\sum_{i\ge10}i(i-9)\mu_i
     =\frac14-\frac{\mu_8-8\sum_{i\ge9}\mu_i}{20}.
\]
Indeed, the \(P_4\)-moment of \(\mu\) is \(13\), whereas every relaxed law has \(P_4\)-moment at most \(8\). The removed common mass must therefore carry at least \(5\) units of \(P_4\)-moment. Since \(P_4(i)-20=i(i-9)\), removing mass \(d\) can remove at most \(20d+\sum_{i\ge10}i(i-9)\mu_i\), giving the bound.

For equality, remove every atom of \(\mu\) above \(9\), then remove \((5-R)/20\) from zero, where \(R=\sum_{i\ge10} P_4(i)\mu_i\). This is feasible since \(R\le\sum_{i\ge8}\mu_i\le 1/8\) and \(\mu_0>1/4\). Let \(H=\sum_{i\ge10}i\mu_i=\sum_{i\ge9}\mu_i\le1/9\). If \(d\) is the mass removed, its replacement must have conditional mean \((1+H)/d\). We have \(39/160\le d<1/4\), so that mean lies strictly between 4 and 5. Put the replacement mass on 4 and 5 with that mean. Both are zeros of \(P_4\), which gives factorial moment exactly \(4\) as required. For the second expression for \(D(2)\), use \(\sum_{i\ge 10}i(i-9)\mu_i=\sum_{i\ge8}\mu_i-8\sum_{i\ge9}\mu_i\).

## Poisson is suboptimal for every \(\lambda\ne1\)

For \(0<\lambda<1\), this follows from nonattainment. There is also a finite perturbation argument that treats both sides of one. At index zero, the difference between \(\mathrm{Poisson}(\lambda)\) and \(\mu\) has the opposite sign from its difference at all sufficiently large indices, because the probability ratio is \(e^{1-\lambda}\lambda^i\). For a sufficiently large positive integer \(k\), the signed perturbation
\[
v=\delta_0-\frac{(k+1)(k+2)}2\delta_k
  +k(k+2)\delta_{k+1}-\frac{k(k+1)}2\delta_{k+2}
\]
has zero mass, first moment and second moment. Add a small multiple of \(v\) when \(\lambda>1\), or subtract it when \(0<\lambda<1\). All four probabilities stay positive and on their original side of the reference probabilities for a sufficiently small step. The move takes the atom at zero toward \(\mu_0\), and the total change on the three opposite-sign atoms is the negative of the change at zero. Total variation decreases by exactly the step size.

## Lean verification

Lean 4.33.1 checked the clipped-mean bound, its equality conditions, the moment-polynomial comparison used in the cutoff, and the four-atom moment identities. It also checked the exact infimum at mean and variance \(1/2\) and the strict inequality for every admissible law at that parameter. The audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The proofs covering all \(\lambda\) are given above.
