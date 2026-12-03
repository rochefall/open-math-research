# Four-segment counterexamples to the OEIS A386251 conjecture

The shortest walk in dimension 5,154 has length 288 and requires four segments. An exact finite search verifies that this is the first counterexample in dimensions $n\ge6$. The dimensions in which a three-segment walk fails to attain the minimum have natural density $1/6$. We also determine the exact minimum in every dimension with $\lceil\sqrt n\rceil\ge600$. In particular, for every integer $m\ge92$, the minimum in dimension $m^2-30$ is $4m$ and requires four segments. OEIS A386251 conjectures that three segments attain the minimum in every dimension $n\ge6$. [OEIS A386251](https://oeis.org/A386251)

Kolin Huang documented a refutation in a commit dated November 27, 2026. His construction gives a counterexample in every dimension $m^2-30$ for $m\ge92$, beginning at dimension 8,434. The construction below uses different coordinate rows. The smaller counterexample, finite minimality check, density and classification extend his result. [Huang's proof](https://github.com/kolinhuang0427/open-math-results/blob/8c1bb3ab2f2fa87735d4e5db802d3c4ede8532a5/targets/oeis-A386251/COUNTEREXAMPLE.md)

## The four-segment construction

An admissible step is an integer vector with all coordinates nonzero, greatest common divisor of its absolute coordinates equal to one, and integer Euclidean length. Two steps are congruent as lattice diagonals if their absolute coordinate multisets agree. The OEIS example in dimension three includes two diagonals of length nine with different absolute coordinate multisets. [OEIS A386251, examples](https://oeis.org/A386251)

Use the columns of the following matrix as four successive step vectors. Repeat each row the indicated number of times.

| Coordinate row | Multiplicity |
|---|---:|
| $(2,-2,1,-1)$ | 5 |
| $(-2,4,-1,-1)$ | 1 |
| $(2,1,-2,-1)$ | 2 |
| $(-2,-1,-1,4)$ | 2 |
| $(-1,-1,3,-1)$ | 3 |
| $(1,1,-1,-1)$ | $n-13$ |

Each row sums to zero, so the walk closes. Padding supplies a coordinate of absolute value one in every column. The four columns have respectively 10, 6, 5, and 2 coordinates of absolute value greater than one, so every pair is noncongruent. The four-step walk has distinct intermediate vertices because each step is nonzero and no two steps can be opposites. Each column has squared length $n+30=m^2$. The four excesses over $n$ are $10\cdot3$, $5\cdot3+15$, $2\cdot3+3\cdot8$, and $2\cdot15$.

## Three segments cannot match the length

Every step has squared length at least $n$ and integer length at least $m$, since $(m-1)^2<n$. Suppose three admissible steps closed a walk of total length at most $4m$. Each length would be at most $2m$. Equality for the largest would force lengths $m,m,2m$. Equality in the Euclidean triangle inequality would then make the two length-$m$ vectors identical, contrary to noncongruence. Thus each length is at most $2m-1$.

Write the lengths as $m+x,m+y,m+z$. The offsets are nonnegative integers, each at most $m-1$, with sum at most $m$. Their sum of squares is at most $(m-1)^2+1$. To see this, take $z$ to be the largest offset. If $z=0$ all three are zero. Otherwise $1\le z\le m-1$ and $x^2+y^2\le(x+y)^2\le(m-z)^2$. The quadratic $z^2+(m-z)^2$ attains its maximum on this interval at an endpoint. The three squared lengths therefore sum to at most

$$
3m^2+2m^2+(m-1)^2+1=6m^2-2m+2.
$$

On the other hand, the three nonzero entries for each coordinate sum to zero. They cannot all have absolute value one, so their squares sum to at least six. The three squared lengths must therefore sum to at least $6n=6m^2-180$. This exceeds $6m^2-2m+2$ whenever $m\ge92$.

A single admissible step cannot close a walk. Two closing steps are opposites and hence congruent. Every walk of four or more steps has length at least $4m$. The exhibited walk is therefore shortest, and it has no three-segment counterpart at the minimum.

## A positive density of counterexample dimensions

Replace the deficit 30 by $D=30+3a+8b$ for nonnegative integers $a,b$. Add $a$ rows $(2,2,-2,-2)$ and $b$ rows $(3,3,-3,-3)$ to the first five row types in the construction. Pad with $(1,1,-1,-1)$ up to dimension $n=m^2-D$. The added rows have zero sum, increase all four coordinate counts above one equally, and give every column squared length $n+D=m^2$. If $m\ge3D+2$, there is ample room for padding and $(m-1)^2<n$. The three-segment argument goes through with lower squared-length sum $6m^2-6D$, which is strictly above $6m^2-2m+2$ under the same bound on $m$.

Every integer $D\ge44$ has the form $30+3a+8b$. For $D-30\ge14$ choose $b\in\{0,1,2\}$ to match the residue modulo three. The smallest values of $D-30$ in those residue classes are 15, 14, and 16 for $b=0,1,2$ respectively. Thus for each sufficiently large $m$, every $D$ between 44 and $\lfloor(m-2)/3\rfloor$ gives a distinct counterexample dimension in $((m-1)^2,m^2]$. Summing over $m\le M$ gives $M^2/6+O(M)$ such dimensions up to $M^2$. The gap between consecutive squares is $O(M)$, giving lower natural density at least $1/6$.

## The matching upper density

Let $m=\lceil\sqrt n\rceil\ge100$ and $D=m^2-n\ge m/3+20$. A three-segment walk with lengths $m,m+1,2m-1$ then exists. Its total length is $4m$, so no walk with four or more segments can improve on it. If there is a shorter walk, it also uses three segments.

The target squared lengths exceed $n$ by

$$
B_A=D,\qquad B_B=D+2m+1,\qquad B_C=3m^2-4m+1+D.
$$

Use ordinary coordinate rows $(2,-1,-1)$, $(-1,2,-1)$, and $(-1,-1,2)$ to add three to one of these budgets at a time. We first use exceptional rows to fix their residues modulo three and the number of coordinates. Set $E=B_A+B_B+B_C-3n=6D-2m+2$. Since $E$ is even, choose $s\in\{0,1,2,3\}$ so that $18s\equiv E\pmod 8$. Put $e=(E-18s)/8\ge6$. For each $i\in\{A,B,C\}$ choose $r_i\in\{0,1,2\}$ with $8r_i\equiv B_i\pmod3$. Because $8e\equiv B_A+B_B+B_C\pmod3$, the integer $e-r_A-r_B-r_C$ is nonnegative and divisible by three.

| Exceptional row | Multiplicity |
|---|---:|
| $(-3,1,2)$ | $r_A$ |
| $(1,-3,2)$ | $r_B$ |
| $(1,2,-3)$ | $e-r_A-r_B$ |
| $(2,2,-4)$ | $s$ |

Every exceptional row sums to zero. Its squared coordinates exceed the all-ones baseline by 11 for each of the first three row types and by 21 for the last. The column costs match the residues of $B_A,B_B,B_C$ modulo three. The first column costs at most 25, below $D$. The second costs at most $25+3e\le25+(9D-3m+3)/4\le D+2m+1$, using $D\le2m-2$ and $m\ge100$. The third costs at most $8e+45\le E+45<B_C$. Fill each remaining column budget with the corresponding ordinary rows. Their multiplicities sum to $(B_A+B_B+B_C-11e-21s)/3=n-e-s$, giving exactly $n$ rows in total.

The positive remaining budgets in columns $A$ and $C$ supply ordinary rows with absolute value one in every column. Thus all three vectors are primitive, and their distinct lengths make them pairwise noncongruent. The upper range $D\ge m/3+20$ consequently gives no counterexamples. Together with the lower range above, this leaves only $O(1)$ undecided dimensions per interval $((m-1)^2,m^2]$, and gives $m/3+O(1)$ counterexamples in that interval. The natural density is exactly $1/6$.

## The counterexample in dimension 5,154

Set $m=72$. The four-segment construction still applies. For a triangle of length at most 288, all lengths are at least 72, and the longest is at most 143 by the equality argument above. If the longest is at most 142, the three offsets from 72 have sum at most 72 and maximum at most 70. When that maximum is at most 69, their squares sum to at most $69\cdot72$. When it equals 70, their squares sum to at most $70^2+2^2$, which is smaller. The squared lengths then sum to at most $3\cdot72^2+2\cdot72^2+69\cdot72=30888<6\cdot5154$.

The longest length must therefore be 143. The total length of a closed walk is even, because the length of each step and the sum of its coordinates agree modulo two. This follows by squaring and using $t^2\equiv t\pmod2$ for integers. The only possible lengths are consequently 72, 73, and 143. Their squared lengths sum to $6\cdot5154+38$.

In each coordinate the three absolute values have the form $r,s,r+s$ with $1\le r\le s$. The baseline is $(1,1,2)$ with squared sum six. A different coordinate has squared excess at most 38, so the only possibilities are $(1,2,3)$, $(2,2,4)$, $(1,3,4)$, $(2,3,5)$, and $(1,4,5)$, with excesses 8, 18, 20, 32, and 36. Only $18+20$ is a nonnegative combination of these numbers equal to 38. Thus there is exactly one entry of absolute value divisible by three anywhere in the three steps. In any one step the sum of the squares is then either $n$ or $n-1$ modulo three, both different from $73^2\equiv1\pmod3$ when $n=5154$. This rules out the three-step walk. The four-step minimum is $4\cdot72=288$.

## Checking smaller dimensions

The companion Python script, `a386251-finite-verification.py`, verifies a three-segment minimizer in every dimension from 6 through 5,153. In each dimension it enumerates the four shortest primitive diagonal shapes, counting shapes of the same length separately. The sum of these lengths, rounded up to the next even integer if necessary, bounds every walk with at least four steps from below.

When that bound is $4m$ and exactly four shapes have length $m$, a walk attaining the bound would have to use all four. A coordinate row of such a walk has an even number of even entries. The total number of even entries must therefore be even, and any one column has at most as many even entries as the other three columns combined. If the four shapes fail either condition, the script raises the lower bound to $4m+2$.

The script then constructs and independently validates a three-segment witness of length at most the lower bound in each dimension. It checks the squared lengths, coordinate sums, primitivity and pairwise noncongruence with integer arithmetic. This finite computation establishes the first counterexample claim. The constructions and exclusions in the proof above also have independent Lean certificates in `lattice-triangle-counterexample.lean`.

## Exact transition for large dimensions

For $m\ge600$ and $44\le D\le2m-2$, a three-segment walk attains the minimum exactly when $E=6D-2m+2$ is at least the threshold in this table. Use the row for $m\bmod9$ and the column for $D\bmod3$. The four-segment construction shows that the minimum is at most $4m$ throughout this range. Its $13+a+b$ unpadded rows fit because $a+b\le(D-30)/3$ and $D\le2m-2$.

| $m\bmod9$ | $D\equiv0$ | $D\equiv1$ | $D\equiv2$ |
|---:|---:|---:|---:|
| 0 | 56 | 44 | 32 |
| 1 | 0 | 60 | 48 |
| 2 | 16 | 40 | 64 |
| 3 | 32 | 56 | 8 |
| 4 | 48 | 72 | 24 |
| 5 | 28 | 16 | 40 |
| 6 | 44 | 32 | 20 |
| 7 | 24 | 48 | 36 |
| 8 | 40 | 28 | 52 |

The earlier bounds settle $E<0$ and $E\ge122$. For $0\le E\le120$, any triangle of length at most $4m$ must have lengths $m,m+1,2m-1$. Indeed, suppose the largest offset from $m$ is $z\le m-2$. If $z\le m/2$, the sum of the squared offsets is at most $zm\le m^2/2$. If $z>m/2$, it is at most $z^2+(m-z)^2$. Both bounds are at most $(m-2)^2+4$. The sum of squared lengths is then at most $6m^2-4m+8<6n$, which is impossible. The largest length is consequently $2m-1$, and the even total forces the other two lengths to be $m$ and $m+1$.

For each exceptional row with absolute values $(a,b,a+b)$, record its excess $a^2+b^2+(a+b)^2-6$ and the three residues of its costs $a^2-1,b^2-1,(a+b)^2-1$ in all column orders. An exceptional row costs at least 8 units of excess. To enumerate all achievable triples at excess $e$, start at excess zero with the triple $(0,0,0)$. For each row of excess $w\le e$, add its residue triple modulo three to every triple already reachable at excess $e-w$. This accounts for every multiset of exceptional rows by removing one member. The three target residues are $(D,D+2m+1,D-4m+1)$ modulo three.

Matching the residues suffices. The total cost of the exceptional rows is at most $E+3E/8\le165$, while $B_A,B_B,B_C$ are all greater than 165 when $m\ge600$ and $E\ge0$. Fill each positive remaining budget with ordinary rows. As before, the number of ordinary rows is $n$ minus the number of exceptional rows, and the ordinary rows guarantee primitivity. The three distinct lengths guarantee noncongruence.

For a fixed table entry, the admissible excesses lie in one residue class modulo 18. The recurrence gives the least feasible excess in that class. Adding a row $(2,2,-4)$ increases the excess by 18 and preserves all three residues, so every greater excess in the same class also works up to 120. The companion script computes the table directly.

For $0\le D<44$ and $m\ge600$, the failure dimensions in the same interval are exactly those with $D\in\{30,33,36,38,39,41,42\}$. In this range $E<0$, so a triangle cannot have length at most $4m$. The listed deficits have four steps of length $m$ by the $30+3a+8b$ construction.

For the other deficits, enumerate the possible multisets of coordinates with absolute value above one. The costs of these coordinates must add to $D$, and the only available costs are $3,8,15,24,35$. Each multiset is padded with ones. At least four different multisets are available only for the seven listed deficits and for $D\in\{24,27,32,35,40,43\}$. For $D=24,32,40$, the four shapes have respectively $8,4,0,0$ even entries. For $D=27$ the counts are $9,5,1,1$, and for $D=35,43$ the counts are $9,5,1,1,1$ across five shapes. In each case any choice of four has a column with more even entries than all the other columns combined. Thus no four-step walk of length $4m$ exists at any unlisted deficit.

Every deficit below 44 admits a triangle of length $4m+2$ with lengths $m+1,m+1,2m$. Use the exceptional rows in the upper-density construction with budgets $B_A=B_B=2m+1+D$ and $B_C=3m^2+D$, so their required excess is $E'=4m+2+6D$. Choose $s\in\{0,1,2,3\}$ so that $18s\equiv E'\pmod8$ and put $e=(E'-18s)/8$. Choose $r_B$ in $\{0,1,2\}$ so that $8r_B\equiv B_B\pmod3$, and set $r_A=r_B+3$. The third exceptional multiplicity $e-r_A-r_B$ is positive. As before, each column then matches its budget modulo three. The first column costs at most $49$ and the second at most $25+3e$. Since $e\le m/2+65/2$, both costs are below $B_A=B_B$ for $m\ge600$. The third column costs at most $8e+45\le4m+305<B_C$. Fill the remaining budgets with ordinary rows. The first two columns have different numbers of entries of absolute value three, making their equal-length steps noncongruent. The third step has a different length. This proves that every unlisted small deficit has a three-segment minimizer, and completes the classification for $m\ge600$.

In particular, for $m\ge600$ the exact number of failure dimensions in $((m-1)^2,m^2]$ is $\lfloor m/3\rfloor+c_{m\bmod9}$, where $(c_0,\ldots,c_8)=(-31,-32,-31,-33,-30,-33,-33,-32,-31)$. To obtain the constants, count the seven small deficits and the deficits $D\ge44$ below the tabulated threshold for each residue class. Increasing $m$ by 9 adds one qualifying deficit in each of the three classes modulo three, so the same count formula holds in every subsequent block of nine.

## Exact minimum lengths in large dimensions

For $m=\lceil\sqrt n\rceil\ge600$ and $D=m^2-n$, the actual minimum $a(n)$ is one of $4m-2,4m,4m+2$. It is $4m+2$ precisely for $D<44$ outside $\{30,33,36,38,39,41,42\}$. That gives exactly 37 such dimensions in each interval $((m-1)^2,m^2]$. For the remaining dimensions, set $F=6D-8m+4$. The minimum is $4m-2$ exactly when $F$ is at least the following threshold. Otherwise it is $4m$.

| $m\bmod9$ | $D\equiv0\pmod3$ | $D\equiv1\pmod3$ | $D\equiv2\pmod3$ |
|---:|---:|---:|---:|
| 0 | 40 | 64 | 34 |
| 1 | 32 | 56 | 44 |
| 2 | 24 | 66 | 36 |
| 3 | 34 | 58 | 28 |
| 4 | 26 | 50 | 56 |
| 5 | 18 | 60 | 48 |
| 6 | 28 | 52 | 40 |
| 7 | 20 | 44 | 50 |
| 8 | 48 | 72 | 42 |

To prove the lower bound, a walk of length below $4m$ must use three segments. If their total is at most $4m-4$, their nonnegative offsets above $m$ have sum at most $m-4$ and sum of squares at most $(m-4)^2$. Their squared lengths sum to at most $6m^2-16m+16<6n$, using $D\le2m-2$. The total length is even, so the only remaining candidate below $4m$ is $4m-2$.

For total $4m-2$, the offset sum is $m-2$. The same square-sum bound excludes a triangle when $F<0$. If $0\le F\le120$ and the largest offset is at most $m-3$, the bound on the sum of squared offsets improves to $(m-3)^2+1$. This uses the endpoint argument above with $m$ replaced by $m-2$. The squared lengths then sum to at most $6m^2-10m+10<6n$, since $2m-6>F$. Thus the only possible lengths in the transition are $m,m,2m-2$.

Those lengths have budgets $(D,D,3m^2-8m+4+D)$. For each exceptional row, add a record of the differences between the first two columns in the number of entries of each absolute value $3$ or greater. The recurrence adds these difference vectors along with the budget residues. Since the first two columns have equal squared length, they have the same shape if and only if all the recorded differences vanish. Indeed, once the counts at absolute values at least three agree, the equal sums of squares force the same count at absolute value two. The remaining counts at one agree since the columns have the same dimension. A state is therefore feasible precisely when its residues equal $(D,D,D-8m+4)$ modulo three and its difference vector is nonzero. As before, the total cost of exceptional rows is at most 165, below each budget in this range, and ordinary rows fill all remaining budgets. Adding a row $(2,2,-4)$ preserves both the residues and the difference vector, producing every larger excess in its class modulo 18. The companion script computes the least feasible excess in each class.

If $F\ge122$, use the explicit exceptional rows from the upper-density construction. Choose $s\in\{0,1,2,3\}$ with $18s\equiv F\pmod8$ and put $e=(F-18s)/8\ge9$. Choose $r_B\in\{0,1,2\}$ with $8r_B\equiv D\pmod3$ and set $r_A=r_B+3$. The multiplicities of the four exceptional rows are $r_A,r_B,e-r_A-r_B,s$. Their residues match the budgets. The first column costs at most $49<D$. The second costs at most $25+3e<D$, since $e\le F/8$ and
$$
D-25-3F/8=(12m-5D-106)/4>0.
$$
The third costs at most $F+45\le4m+37$, below its budget. The two short sides have different numbers of entries of absolute value three. The ordinary rows give a coordinate of absolute value one in every step, so the triangle is admissible.

As a consequence, $a(n)=4m-2$ on a set of natural density $1/3$, $a(n)=4m$ on a set of density $2/3$, and $a(n)=4m+2$ on a set of density zero. The table puts the transition to length $4m-2$ at $D=4m/3+O(1)$, giving $2m/3+O(1)$ dimensions with minimum $4m-2$ per interval between squares.
