# A suffix certificate for the factorial digit conjecture

For every $0\le k\le10{,}000{,}000$, the decimal expansion of $k!$ has a number of sixes different from 24. In the assignment's range $10{,}001\le k\le10{,}000{,}000$, every checked 768-digit suffix contains at least 37 sixes. This minimum first occurs at $k=6{,}702{,}331$. The conjecture asks for exclusion over all $k>10{,}000$. [OEIS A072200](https://oeis.org/A072200) · [Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/30279)

## Reconstructing the suffix

Let $T_k=k!/10^{v_5(k!)}$, which removes exactly the trailing decimal zeros. The number of sixes is unaffected. With width $w=768$, we have $2^w\mid T_k$ whenever $k\ge3{,}076$. Indeed,

$$
v_2(k!)-v_5(k!)\ge\lfloor k/2\rfloor-k/4\ge k/4-1\ge w.
$$

Maintain the class $C_k=2^{-w}T_k\bmod 5^w$, taking its representative between 0 and $5^w-1$. Start with $C_0=2^{-w}\bmod 5^w$. Writing $k=5^e u$ with $5\nmid u$ gives the update $C_k=C_{k-1}u2^{-e}\bmod 5^w$. Division by two modulo $5^w$ is performed by adding $5^w$ to an odd representative before halving. Tracking the 5-adic unit part of a factorial this way is also used in calculations of its final nonzero digits. [OEIS A045555](https://oeis.org/A045555)

The integer $2^wC_k$ is between 0 and $10^w-1$. It agrees with $T_k$ modulo $5^w$ and modulo $2^w$, so it is the actual suffix modulo $10^w$. Leading zeros within the suffix contribute no sixes. The verifier performs this calculation in order and stops with an explicit inconclusive case if it encounters a suffix with at most 24 sixes.

## Reproducing the check

Run `python3 factorial-six-suffix.py 0 10000000`. The verifier checks the full decimal factorials through $k=3{,}075$ and uses their suffixes from $k=3{,}076$ onward. The suffix check from $10{,}001$ through ten million took about 93 seconds in the workspace. Seven suffixes also matched the corresponding exact full factorials, and a separate modular computation confirmed selected larger cases. The exclusion is finite. [Verifier](factorial-six-suffix.py)
