# A near-middle range for Erdős Problem 699

Let $4\le i<j\le n/2$ and write $d=n-2j$. There is a common prime divisor $p\ge i$ of $\binom ni$ and $\binom nj$ in either of the following ranges.

- $d\le\lfloor27(i-1)/20\rfloor$ for every $i\ge4$.
- $d\le2(i-1)$ for $4\le i\le76$.

The proof gives a slightly wider criterion depending on the parity of $d$. Throughout that criterion it gives $p>i$, with the single exception $(n,i,j)=(28,5,14)$, where the largest common prime is 5. The unrestricted desk assignment asks for the result at every $j\le n/2$. [Erdős Problem 699](https://www.erdosproblems.com/699) · [Exact desk assignment](https://lefttosolve.com/p/Erdos699.erdos_699.R2.H3)

## The residue obstruction

Suppose $p>i$ is prime, $p\ge i+d$, and $p\mid n-t$ for an offset $0\le t<i$ of parity opposite to $d$. Then $n\bmod p=t<i$, so $p\mid\binom ni$ by Kummer's theorem. If $p$ did not divide $\binom nj$, Kummer's theorem would force

$$
u+v=t,\qquad u=j\bmod p,\qquad v=(n-j)\bmod p.
$$

Since $n-j=j+d$ and $u+d\le i-1+d<p$, we get $v=u+d$. This would make $t=2u+d$, contradicting the choice of parity. Thus $p$ divides both coefficients. The Lean development also checks the prime-power carry test below for primes $p\ge i$ and integers $a\ge1$.

$$
p^a\mid\binom ni\quad\Longleftrightarrow\quad n\bmod p^{a+[p=i]}<i.
$$

The extra level at $p=i$ matters. For example, $11\bmod5<5$, but $5$ does not divide $\binom{11}{5}$. [Lean development](erdos699-kummer-localization.lean)

## Finding the prime

Put $e=1-(d\bmod2)$ and $k=\lfloor(i+1-e)/2\rfloor$. The offsets of parity opposite to $d$ are $e,e+2,\ldots,2(k-1)+e$. Subtracting these from $n$ gives a progression of $k$ odd integers of difference two. Its first term $m=n-2(k-1)-e$ satisfies $m\ge i+d+3>2k$ because $j\ge i+1$.

Define

$$
c(k)=\begin{cases}
6 & k\le38,\\
4.7 & 76\le k\le149\text{ or }152\le k\le155,\\
5 & \text{otherwise}.
\end{cases}
$$

Outside the 24 listed progression exceptions, Laishram, Nair and Shorey's Theorem 4 gives a prime factor $p$ of one of these odd terms with either $p\ge m$ or $p>c(k)k$. For $m\le3.5k$, use their $3.5k$ or $4k$ bounds. For $3.5k<m\le4.5k$, the $4.7k$ bound also gives $p>m$. Above those ranges, use the applicable $4.7k$, $5k$, or $6k$ bound. Therefore the residue argument applies whenever $i+d-1\le c(k)k$. Since $2k\ge i-1$, this gives both ranges above. [Laishram, Nair and Shorey, Theorem 4](https://www.isid.ac.in/~shanta/PAPERS/Lag-LNS.pdf#page=6)

For the listed progression exceptions, fix $(m,k)$ and the offset parity $e$. The value of $n$ is forced, and there are just two possible values of $i$. Checking each admissible $j$ in the band gives 547 distinct triples. Exact binomial gcds verify the common-prime claim for all of them and identify the strict-threshold exception above. [Exception verifier](erdos699-middle-verifier.py)

Lean checks the near-middle deduction with the published progression theorem as an explicit hypothesis. Its kernel verifies the finite exceptions independently using Kummer carries. [Lean development](erdos699-kummer-localization.lean)

## An explicit row bound at any fixed gap

For $d\ge i$, let $V$ be the part of $\binom ni$ supported on primes at least $i$. In a counterexample, any prime power $p^a$ dividing $V$ gives residues $r=j\bmod p^{a+[p=i]}$ and $s=(n-j)\bmod p^{a+[p=i]}$ with $r+s<i$. Their difference satisfies

$$
p^a\mid d+r-s,\qquad d-i+1\le d+r-s\le d+i-1.
$$

The product of the integers in this interval is therefore divisible by $V$. The proof in Lean uses the full shifted modulus for the residue calculation.

Write $b_i=\pi(i-1)$ for the number of primes below $i$. Kummer counts at most $\lfloor\log_p n\rfloor$ carries at any prime $p$, so the part of $\binom ni$ supported on those $b_i$ primes is at most $n^{b_i}$. Using $\binom ni\ge(n/i)^i$, any counterexample with $d\ge i$ satisfies the explicit bound

$$
n^{i-b_i}\le i^i\prod_{t=d-i+1}^{d+i-1} t\le i^i(d+i-1)^{2i-1}.
$$

Thus for each fixed $i\ge4$ and fixed gap $d$, either the near-middle result applies directly or this gives an explicit last row to check. [Lean divisibility lemma](erdos699-kummer-localization.lean)
