# A complete solution to MathOverflow #516653

The conjecture is true. For integers \(a,b,c\ge2\), the equation
\[
a^c+c^b-b^a=c^a-b^c+a^b
\]
holds **if and only if \(a=c\)**. In particular, there are no pairwise distinct solutions. [Original conjecture](https://mathoverflow.net/questions/516653/on-the-non-existence-of-distinct-integer-solutions-for-ac-cb-ba-ca)

## Proof

The left side minus the right side is
\[
D(a,b,c)=(a^c-c^a)+(c^b-a^b)+(b^c-b^a).
\]
Swapping \(a\) and \(c\) negates \(D\), and \(D=0\) when \(a=c\). Assume \(a<c\).

If \(a\ge3\), then \(a^c\ge c^a\). Indeed, \(\log x/x\) decreases for \(x\ge3\), since its derivative is \((1-\log x)/x^2\). Thus \(\log(a)/a\ge \log(c)/c\), which gives the power comparison.

For \(a=2\) and \(c\ge4\), the same comparison is \(2^c\ge c^2\). It holds at \(c=4\), and \(2c^2\ge(c+1)^2\) for \(c\ge4\) gives the induction step. The sole exception is \((a,c)=(2,3)\), where \(a^c-c^a=-1\).

Consequently, the first difference in \(D\) is at least \(-1\). The other two differences are strictly positive integers, since \(a<c\) and \(b\ge2\). Hence \(D\ge1\), completing the proof.

## Boundary values

For all positive integers, the complete solution set consists of the following cases.

- \(a=c\), with \(b\) arbitrary.
- \(b=1\) and at least one of \(a,c\) equals \(1\).
- \(b=1\) and \(\{a,c\}=\{2,3\}\).

To see this, again take \(a<c\). If \(a=1\) and \(b\ge2\), then \(D=(c^b-c)+(b^c-b)>0\). If \(b=1\), the equation reduces to \(c^a-a^c=c-a\). This holds for \(a=1\). For \(a\ge2\) the power comparison above leaves only \((a,c)=(2,3)\), which satisfies it exactly.

Lean checks the original equation over the integers, its equivalent additive form, and the complete positive-integer classification. Both principal theorems depend only on the standard axioms propext, Classical.choice, and Quot.sound. [Lean proof](mo-516653.lean)
