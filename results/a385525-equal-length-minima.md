# Exact minima for equal-length lattice walks

Let $a(n)$ be OEIS A385525, the minimum total length of a closed walk using pairwise noncongruent primitive integer displacements of a common integer length, with every coordinate of every displacement nonzero. Congruence is by signed coordinate permutation. Left to Solve already has a Lean proof that a minimizer with three or four segments exists for each $n\ge3$. The result here determines the exact length. [OEIS A385525](https://oeis.org/A385525/internal) · [Existing Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/4fb7b5cd4f3274349795fa27ade94d416191036c/proofs/oeis-a385525.lean)

For every $n\ge445$, put $m=\lceil\sqrt n\rceil$ and $D=m^2-n$. Then
$$
a(n)=
\begin{cases}
4m,&D\ge44\ \text{or}\ D\in\{30,33,36,38,39,41,42\},\\
4(m+1),&\text{otherwise}.
\end{cases}
$$
The finite verifier computes $a(n)$ for every $3\le n\le1089$. It identifies $n=444$ as the last dimension before the formula takes over. There a triangle gives length $90$, while the shortest four-segment walk has length $92$. The last dimension in which a triangle attains the minimum is $642$, where it ties a four-segment walk at length $108$.

## Four-segment walks

A common step length is at least $m$. For $m\ge22$, there are four admissible closing steps of that length exactly for the deficits in the first line of the formula.

The earlier balanced-row construction gives four steps whenever the deficit is $30+3a+8b$ with $a,b\ge0$ and there is room for $13+a+b$ construction rows followed by at least one all-unit padding row. Below 44 this gives the seven listed deficits. Every deficit at least 44 has this representation. Choose $b\in\{0,1,2\}$ to match the residue of $D-30$ modulo three, and the remaining cost is a nonnegative multiple of three. For lengths $m$ and $m+1$, all deficits under consideration are at most $4m-1$. The number of construction rows is at most $13+(4m-31)/3<n$ for $m\ge22$. The small-deficit exclusions use the parity argument and exact enumeration in the companion lattice-walk proof. [Four-step construction and small-deficit exclusions](a386251-counterexample.md)

If length $m$ is unavailable for four steps, length $m+1$ is available. Its deficit is $D+2m+1\ge45$, and the same padding bound applies.

## Excluding cheaper walks for every dimension from 445 onward

One nonzero step cannot close a walk. Two closing steps are opposites and hence congruent. Any walk with at least five steps has length at least $5m>4(m+1)$ in the range $m\ge22$.

For a triangle of common length $s$, the three entries of every coordinate sum to zero and are nonzero integers. Their squared sum is at least six, so $s^2\ge2n$. The sum of the squared entries of each coordinate has the same parity as the sum of its entries, so $3s^2$ is even and $s$ is even.

When the four-step candidate costs $4m$, the bound $18n\ge18((m-1)^2+1)>16m^2$ rules out a cheaper triangle for every $m\ge22$. When the candidate costs $4(m+1)$, its deficit is at most 43, so $n\ge m^2-43$. For $m\ge30$, this gives $18n>16(m+1)^2$, again ruling out a cheaper triangle. For $m=23,\ldots,29$, the largest even $s$ with $3s<4(m+1)$ is respectively $30,32,34,34,36,38,38$. In each case its square is smaller than $2(m^2-43)$.

For $m=22$, a cheaper triangle requires $s=30$ and $445\le n\le450$. The only dimensions in this interval with the larger four-step candidate are $447$, $449$, and $450$. Their total squared-coordinate excess above $6n$ is respectively 18, 6, and 0. A nonzero zero-sum coordinate row has magnitudes $(a,b,a+b)$ with $1\le a\le b$. The only such rows with excess at most 18 have magnitudes $(1,1,2)$, $(1,2,3)$, and $(2,2,4)$, with excesses 0, 8, and 18.

- At $n=450$, all rows are of the first kind. The equal squared lengths force all three steps to have the same number of entries of magnitude 2, so the steps are congruent.
- At $n=449$, the available excesses cannot sum to 6.
- At $n=447$, one row has magnitudes $(2,2,4)$ and every other row has magnitudes $(1,1,2)$. The two steps that have a 2 in the exceptional row must have the same number of 2s in the other rows, so those two steps are congruent.

This proves the formula throughout $n\ge445$. Lean verifies the parity table, its application to lattice coordinates, and the explicit minimum formula for $m\ge34$ ($n\ge1090$). The argument above covers the earlier dimensions from 445. The separate verifier certifies the minima below the cutoff and checks the formula through dimension 1,089. [Lean certificates](lattice-triangle-counterexample.lean)

## Finite verification

Run `a385525-verify.py` alongside `a386251-finite-verification.py`. The default run prints the exact minimum, segment count, and common length for each dimension from 3 through 1,089.

The verifier searches triangles and quadrilaterals in increasing total length. It checks a witness’s closure, common length, primitivity and distinct coordinate shapes using integers. For a triangle, the side length must be even by closure parity, and its square must be at least $2n$. In dimension three an even-length step has all coordinates even and is nonprimitive. In dimension four an even-length primitive step has all coordinates odd, so three such steps cannot close. In other dimensions the triangle search enumerates the nonordinary coordinate rows and fills the remaining budgets with ordinary rows.

For four steps at small dimensions the verifier enumerates each possible set of four primitive shapes and exhausts the ways of assigning their remaining magnitudes to zero-sum coordinate rows. Choosing one largest unused entry fixes the order in which to visit the rows without losing a solution. Finally, for each common length that could allow a cheaper walk of at least five segments, the verifier checks that there are too few primitive shapes. An odd common length would require at least six segments. The finite results agree with all 63 published values from dimensions 3 through 65, and agree with the displayed formula from 445 through 1,089. [Published terms](https://oeis.org/A385525/internal)

For every full interval $((m-1)^2,m^2]$ with $m\ge34$, exactly 37 dimensions take the larger value $4(m+1)$. Thus there are $37\sqrt N+O(1)$ dimensions up to $N$ with that larger value.
