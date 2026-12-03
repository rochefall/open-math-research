# The 60-prime-factor case of the even Giuga bound

An even Giuga number with exactly 60 distinct prime factors satisfies $\sum_{p\mid n}1/p<2$. This covers the first cardinality left by the existing Left to Solve reduction, which proves the bound through 59 factors. The reduction's hypothesis H1 asks for the same inequality for every even Giuga number with at least 60 prime factors. Higher cardinalities remain open in this work. [Exact assignment](https://lefttosolve.com/p/oeis-a007850.R1.H1) · [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/20229)

## Reduction to a finite search

A Giuga number is squarefree and satisfies $\sum_{p\mid n}1/p=a+1/n$ for a positive integer $a$. The 60 smallest primes give a reciprocal sum less than 3, so a counterexample with 60 factors would have $a=2$. Order its prime factors increasingly, starting with 2. For an initial segment with product $P$, define

$$
D=P\Bigl(2-\sum_{p\mid P}1/p\Bigr).
$$

This is an integer. If $r\ge1$ factors remain and their product is $R$, then

$$
D/P=\sum_{q\mid R}1/q-1/(PR)>0.
$$

For $r\ge2$ and next prime $x$, positivity after appending $x$ gives $x>P/D$. The tail sum also implies $x<rP/D$. The verifier checks every such next prime in order. It can stop the loop as soon as the sum of the $r$ smallest possible remaining reciprocals is at most $D/P$. The program rounds the reciprocals up to integer multiples of $10^{-12}$ before making this comparison, so the test preserves all possible solutions. When one prime remains, its only possible value is $(P-1)/D$. A nonintegral value, or one no larger than the last chosen prime, rules out the entire prefix. [Grau and Oller-Marcén, Giuga Numbers and the Arithmetic Derivative](https://cs.uwaterloo.ca/journals/JIS/VOL15/Oller/oller5.html)

## Two-factor congruence

With two remaining primes $x<y$, the equation reads $Dxy=P(x+y)-1$. Let $M$ be the product of the first 20 primes in the prefix. Every prime $p$ of the prefix satisfies $D\equiv-P/p\pmod p$, so $D$ is invertible modulo $M$. The product $xy$ has least positive residue $C=-D^{-1}\pmod M$.

Take $L=\max(1+\lfloor P/D\rfloor,1+p_{\mathrm{last}})$ and $U=\lfloor(2P-1)/D\rfloor$. If $L\le x\le U$, the equation for $y$ implies

$$
xy=\frac{x(Px-1)}{Dx-P}\le\frac{PU^2}{DL-P}.
$$

If this upper bound is below $C$, no completion is possible. Lean checks the pruning inequality and the congruence used to obtain the residue. A sieve cutoff is checked on every branch that might require more primes. The verifier raises an error if the cutoff would leave an unresolved branch. [Lean pruning lemma](giuga-two-factor-exclusion.lean)

## Verification

Run `python3 giuga-even-prefix-verifier.py`. The 60-factor run checked 2,880,866 prefixes and excluded 2,187,973 two-factor branches by the residue bound. No branch reached the final-prime test. An independent run with the residue test disabled checked 17,008,215 forced last-factor candidates and also found no completion. Both searches use exact integer arithmetic. This is a reproducible computational exclusion for cardinality 60. [Verifier](giuga-even-prefix-verifier.py)
