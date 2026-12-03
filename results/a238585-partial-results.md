# A238585 through ten million indices

Let $P_n$ denote the $n$th prime. Zhi-Wei Sun conjectures that every positive $n$ outside $\{1,2,3,6\}$ has a prime index $p<n$ for which $P_p^2+(P_n-1)^2$ is prime. The computation verifies this assertion through $n=10{,}000{,}000$. Over the same range, exactly one witness exists precisely at $n\in\{4,5,7,10,11,12,19,21,22,31,42,44\}$. The program checks prime indices in increasing order and stops upon finding a second witness. [Sun’s Conjecture 3.11(i)](https://arxiv.org/pdf/1402.6641v12) · [OEIS A238585](https://oeis.org/A238585)

The largest least witness index in this range is $p=1{,}523$, first attained at $n=4{,}434{,}021$. The prime values at those indices are $P_p=12{,}763$ and $P_n=75{,}718{,}823$, giving
$$
12{,}763^2+(75{,}718{,}823-1)^2=5{,}733{,}340{,}167{,}961{,}853.
$$

For an independent primality certificate, the candidate minus one factors as $2^2\cdot17\cdot2801\cdot30101330239$. The factors are prime by trial division. If the candidate is $x$, then $2^{x-1}\equiv1\pmod{x}$ and $\gcd(2^{(x-1)/q}-1,x)=1$ for every prime factor $q$ of $x-1$. These checks certify $x$ by the Lucas primality criterion.

Compile `a238585-verify.cpp` with Clang or GCC and C++17. The source uses a sieve for indexed primes and the first twelve prime bases for deterministic Miller–Rabin on the resulting 64-bit candidates. [Sorenson and Webster, *Strong pseudoprimes to twelve prime bases*](https://doi.org/10.1090/mcom/3134)

## No fixed set of witnesses works

Fix a bound $B$. Let $M$ be the product of the indexed prime values $P_p$ for prime indices $p\le B$. Infinitely many primes are congruent to one modulo $M$, so $P_n\equiv1\pmod M$ holds for arbitrarily large indices $n$. At each such index and every eligible $p\le B$, both $P_p^2$ and $(P_n-1)^2$ are divisible by $P_p^2$. The candidate is therefore composite. The result applies to any fixed finite list of candidate witnesses. It leaves open whether an eligible prime index in the full range $p<n$ always exists.

The Lean file `a238585-obstruction.lean` verifies this obstruction and proves $a(n)=0$ for every positive divisor of six.
