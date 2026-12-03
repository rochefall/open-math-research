# Local maxima of a two-harmonic interaction on the torus

Let \(w_1,\ldots,w_n>0\), let \(c>-1\), and write
\[
P_c(\theta)=\sum_{i<j} w_i w_j\, (c+\cos(\theta_i-\theta_j))^2,
\qquad \theta_i\in\mathbb R/(2\pi\mathbb Z).
\]
For \(c\ge 1\), the local maxima are exactly the configurations in which all phases coincide. For \(-1<c<1\), the local maxima are exactly the configurations supported on one phase or on two antipodal phases. The original problem is the case \(w_i=1\) and \(c=1\). [Original MathOverflow question](https://mathoverflow.net/questions/139700/finding-all-local-maximum-points-of-a-function)

The existing project proof characterizes the global maxima for \(c=1\). The additional step here excludes all other local maxima and gives the classification for \(c>-1\). [Earlier proof for global maxima](https://github.com/lefttosolve2/open-math-agents/pull/82290)

## A local maximum uses at most two phases

Set \(f(t)=(c+\cos t)^2\). At a local maximum \(\theta\), hold every coordinate except \(i\) fixed and let the \(i\)th coordinate vary. The resulting function of the new phase \(t\), up to an additive constant and multiplication by \(w_i>0\), is
\[
G_i(t)=\sum_{j\ne i}w_j f(t-\theta_j).
\]
Hence \(G_i'(\theta_i)=0\) and \(G_i''(\theta_i)\le0\). All of the coordinates can be compared through a single function
\[
H(t)=\sum_j w_j f(t-\theta_j).
\]
Since \(f'(0)=0\) and \(f''(0)=-2(c+1)<0\), we obtain
\[
H'(\theta_i)=0,\qquad H''(\theta_i)\le-2(c+1)w_i<0.
\]
Thus every occupied phase is a strict downward crossing of zero by \(H'\).

The identity \(f(t)=c^2+\tfrac12+2c\cos t+\tfrac12\cos 2t\) makes \(H'\) a trigonometric polynomial of degree at most two. It is nonzero because \(H''\) is strictly negative at an occupied phase. A nonzero trigonometric polynomial of degree at most two has at most four distinct zeros on the circle. Indeed, putting \(z=e^{it}\) and multiplying its Laurent polynomial by \(z^2\) yields a nonzero ordinary polynomial of degree at most four. Between consecutive downward crossings around the circle there is an additional zero, since \(H'\) is negative just after the first and positive just before the second. Three occupied phases would therefore force at least six distinct zeros. The empty configuration is vacuous.

## Two phases must be antipodal

If there are two phases, shift one whole group by a common small increment. Within-group differences stay at zero. The cross-group contribution is \(W_1W_2 f(t)\), where \(t\) is the new phase difference and \(W_1,W_2\) are the positive total weights of the two groups. The original difference must therefore be a local maximum of \(f\) on the circle.

As a function of \(u=\cos t\), \(f=(c+u)^2\) is strictly convex. At any \(t\) with \(\sin t\ne0\), nearby phases realize an open interval of \(u\)-values, which rules out a local maximum there. Thus a distinct pair must have difference \(\pi\). When \(c\ge1\), increasing \(\cos t\) from \(-1\) increases \((c+\cos t)^2\). At the boundary \(c=1\), shifting one antipodal group by \(\varepsilon\) gains exactly \(W_1W_2(1-\cos\varepsilon)^2\), which is positive for small nonzero \(\varepsilon\) despite the vanishing second derivative. When \(-1<c<1\), \(\pi\) is a strict local maximum of \(f\).

Conversely, \(0\) is a strict local maximum of \(f\) for every \(c>-1\). If all pair differences are local maxima of \(f\), each individual term weakly decreases in a common sufficiently small neighborhood, and their weighted sum does too. This proves sufficiency for both the aligned and the permitted antipodal configurations.

The same argument bounds the number of occupied phases by \(d\) for any even trigonometric polynomial interaction of degree \(d\) with \(f''(0)<0\) and positive weights of the form \(w_iw_j\). Its common field derivative has at most \(2d\) distinct zeros, and each downward crossing requires one more zero before the next crossing.

## Lean verification

Lean 4.33.1 checked the full weighted local-maxima classification and the original specialization directly on the quotient torus \((\mathbb R/(2\pi\mathbb Z))^n\). The audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The extension to arbitrary degree \(d\) is proved above.
