# A floor-count bound for four generators in Erdős Problem 488

Let \(A\) be a finite nonempty set of positive integers, \(G\) its set of divisibility-minimal members, and \(F_A(x)\) the number of positive integers at most \(x\) divisible by a member of \(A\). The sets \(A\) and \(G\) generate the same multiples. If \(|G|\le 4\), then for every integer \(n\ge\max G\),
\[
\sum_{g\in G}\left(\lfloor n/g\rfloor+1\right)\le 2F_A(n).
\tag{1}
\]
In particular, for every positive integer \(m\),
\[
\frac{F_A(m)}m
\le \sum_{g\in G}\frac{1}{g}
< \frac{2F_A(n)}n.
\]
The first step counts each progression separately and the second uses \(n/g<\lfloor n/g\rfloor+1\) in (1).

The unrestricted Erdős problem has counterexamples. Chojecki's report proves the density inequality for at most three primitive generators. Dunzelman's four-generator draft obtains (1) in a bounded cutoff range and then uses a density estimate to prove the density inequality at larger cutoffs. The argument below gives (1) for all cutoffs. It uses a three-generator overlap bound to reduce the four-generator calculation and the first-failure observation from Dunzelman's draft. [Erdős Problem 488](https://www.erdosproblems.com/488) · [Chojecki, Theorem 1.1 and Proposition 5.1](https://www.ulam.ai/research/erdos488.pdf) · [Dunzelman's four-generator proof and audit](https://github.com/dicnunz/erdos488-four-generators/blob/main/proof.md)

## Three generators

For a set \(G\) define its gap by
\[
H_G(n)=2F_G(n)-\sum_{g\in G}\lfloor n/g\rfloor.
\]
For incomparable \(a<b\), let \(L=\operatorname{lcm}(a,b)\), \(r=L/a\), \(t=L/b\), and \(z=\lfloor n/L\rfloor\). Then \(r>t\ge2\). Writing \(n=Lz+e\) gives
\[
\lfloor n/a\rfloor=rz+\lfloor e/a\rfloor,\qquad
\lfloor n/b\rfloor=tz+\lfloor e/b\rfloor.
\]
In particular, the pair intersection has size \(z\), and
\[
3z\le\lfloor n/a\rfloor,\quad 2z\le\lfloor n/b\rfloor,\quad
z+\lfloor n/b\rfloor\le\lfloor n/a\rfloor.
\tag{2}
\]
For one generator the gap is its floor count and is at least one. For two, write \(u\ge v\) for the two floor counts. If \(u\ge2\), (2) gives \(u+v-2z\ge u\ge2\). If \(u=v=1\), (2) gives \(z=0\) and the gap is two.

For three generators \(a<b<c\), write \(u\ge v\ge w\ge1\) for the floor counts and \(T\) for the sum of pair intersection sizes. Inclusion–exclusion gives \(H_{\{a,b,c\}}(n)\ge u+v+w-2T\). Summing the appropriate bounds from (2) gives \(2T\le v+2w\) and \(3T\le 2u+v\). With \(H=H_{\{a,b,c\}}(n)\) this implies
\[
H\ge u-w,\qquad 3H\ge3w-u+v,\qquad 4H\ge3w.
\tag{3}
\]
If \(u\ge w+3\) or \(w\ge3\), (3) and integrality give \(H\ge3\). In the other cases \(w\in\{1,2\}\) and \(w\le v\le u\le w+2\). For \(w=1\), only the first two generators can intersect, and their intersection has size at most one. An intersection requires \(u\ge3\) and \(v\ge2\). For \(w=2\), each pair intersects at most once. With at most two intersections, \(u+v+w\ge7\) suffices, and the only smaller total is \(u=v=w=2\), which has no intersections. With three intersections, (2) forces \(v\ge3\) and \(u\ge v+1\), giving \(u+v+w\ge9\). Thus \(H\ge3\) in each case.

Lean checks \(H\ge3\), \(H\ge u-w\), and \(4H\ge3w\), as well as the full density corollary for nonempty sets of at most three generators. [Lean proof](erdos488-three-generators.lean)

## Four generators

Let \(a<b<c<d\), with floor counts \(u\ge v\ge w\ge s\ge1\) at the cutoff \(n\). Write \(H_3=H_{\{a,b,c\}}(n)\) and let \(I\) count multiples of \(d\) at most \(n\) that also belong to at least one of the first three progressions. Then \(H_4=H_3+s-2I\).

A multiple \(jd\), for \(1\le j\le s\), belongs to the progression of \(g\in\{a,b,c\}\) precisely when \(j\) is divisible by \(g/\gcd(g,d)\). These three moduli are at least two by primitivity. Replacing them by prime divisors and removing repeats can only increase the count. For every \(s\) this gives
\[
I\le \frac{23}{30}s+1.
\tag{4}
\]
When the covering primes include 2 and 3, those two cover at most \(2s/3+1/3\) integers, by the six residue classes modulo 6. An additional odd prime \(p\ge5\) adds at most \(s/(2p)+1/2\) odd multiples. When 2 is present and 3 is absent, the same odd-multiple bound gives \(I\le s/2+2(s/10+1/2)\). When 2 is absent, the union bound gives \(I\le s(1/3+1/5+1/7)\). All three bounds imply (4).

By (3) and \(w\ge s\), (4) gives \(H_4\ge 13s/60-2\), so (1) holds when \(s\ge28\). For \(1\le s<28\) the checker computes \(I_{\max}(s)\) by taking unions of the divisibility masks for all triples of moduli in \(\{2,\dots,s+1\}\). The modulus \(s+1\) supplies an empty set, which also covers larger or absent moduli. Failure of (1) would require
\[
H_3\le B(s)=3+2I_{\max}(s)-s,\qquad
w\le \lfloor4B(s)/3\rfloor,\qquad
u\le \lfloor4B(s)/3\rfloor+B(s).
\]
Discarding a value of \(s\) when \(3s>4B(s)\) leaves \(s=1,\dots,10,12\). The largest bound for \(u\) is 21.

## Exact finite verification

At \(n=d\), the only multiple of \(d\) is \(d\), which belongs to none of the other progressions. Hence \(H_4=H_3+1\ge4\). If a failure occurs, take its first cutoff \(x>d\). If \(k\) generators divide \(x\), the gap changes by zero for \(k=0\) and by \(2-k\) for \(k>0\). The gap needs to decrease at a first failure, so at least three generators divide \(x\). Their quotients \(x/g\) are distinct integers in \([2,21]\) and no one divides another.

Let \(z\) be the fourth generator after choosing those three. If its progression has no intersection with the other three by \(x\), the gap is at least \(3+\lfloor x/z\rfloor\ge4\). Otherwise \(kz=j(x/t)\) for one quotient \(t=x/g\), where \(1\le j\le t\) and \(1\le k\le\lfloor x/z\rfloor\le21\). The checker generates the exact ratios \(z/x=j/(kt)\). It reconstructs an integer representative by using a cutoff that is a common multiple of the three quotients and the denominator of \(z/x\). Since the ratio of every generator to the cutoff is preserved, the floor counts, coincidences of multiples, and gap are preserved.

The earlier admissible counts \(s\) refer to the largest generator, regardless of which three generators divide \(x\). The checker uses the smallest of the four floor counts as \(s\) and the largest as \(u\). It checks each primitive configuration surviving those bounds and counts the actual union directly. Across 707 primitive quotient triples, 24,259 configurations passed the filters. Their smallest gap was 7, above the required 4. A separate enumeration of reduced fractions, with inclusion–exclusion instead of direct union counting, reproduced both the count and the minimum.

Run the companion checker with Python 3.10 or later. The four-generator result combines the analytic reduction with this exact computation. [Exact Python checker](erdos488-four-generators-check.py)

The constant 2 is sharp even for exactly four primitive generators. Take \(G=\{a,a+1,a+2,a+3\}\) with \(a>6\), \(n=2a-1\), and \(m=2a+6\). Up to \(n\) there are four multiples, and up to \(m\) there are eight. Their density ratio is \(2(2a-1)/(2a+6)\), which tends to 2.
