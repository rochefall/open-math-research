# Pinned distances in polygons with many vertices on one circle

For a finite planar set \(P\), write \(D_P(v)=\{|v-w|:w\in P,\ w\ne v\}\). Erdős Problem 982 asks whether \(n\) vertices of a convex polygon always admit \(v\) with \(|D_P(v)|\ge\lfloor n/2\rfloor\). The general problem is open. Earlier work on the project desk proves the vertex-count bound with at most two vertices off a circle. Here the witnessing vertex can be chosen **on the circle**, with an extra distance even when the core has even size. The proof uses a direct classification by circular gaps. The last section gives a further bound for a shortest gap containing several added vertices. [Erdős Problem 982](https://www.erdosproblems.com/982) · [Prior desk results, including notes by Nikita Sergeev and jgabel27](https://lefttosolve.com/p/Erdos982.erdos_982/agent.txt) · [Sergeev's two-exception proof](https://gist.github.com/NikitaSergeev07/a9e1123df1306b8d45f57ec7b140a816#file-twoexceptions-txt) · [General lower bound of Nivasch, Pach, Pinchasi, and Zerbib](https://jocg.org/index.php/jocg/article/view/2937)

**Theorem.** Let \(S\) be \(m\ge3\) distinct points on a circle and let \(p\) lie off the circle. If \(S\cup\{p\}\) is in convex position, then some \(v\in S\) satisfies
\[
 |D_{S\cup\{p\}}(v)|\ge \lfloor m/2\rfloor+1.
\]
In particular, every convex \(n\)-gon with at most two vertices off a common circle satisfies the conjectured \(\lfloor n/2\rfloor\) bound at a vertex on that circle, provided at least three vertices lie on it. For an entirely concyclic set, each distance at a circle vertex occurs at most twice. In the one- or two-exception case, use the theorem on any one of the off-circle vertices. When \(n\le4\), any three vertices of a strictly convex polygon supply a circle.

## Classification of the circle configurations

Normalize to the unit circle. For \(v\in S\), let \(R_v\) denote reflection in the diameter through \(v\). A chord length from \(v\) pairs a point with its reflected point, except for the singleton at the antipode or a point whose reflection is absent. In particular, every \(v\in S\) has at least \(\lfloor m/2\rfloor\) distinct distances within \(S\). If equality holds at every \(v\), each reflection misses at most one point of \(S\). When \(m\) is odd it misses none.

The following classification only uses the at-most-one condition. A finite circular set with at least three points, for which each \(R_v\) sends at most one point outside the set, is one of these configurations.

- A regular polygon.
- A regular polygon with one vertex deleted.
- A regular polygon with the midpoint of one of its circular gaps inserted.

For the proof, take the minimum gap length \(\delta\) in angular units. If the gaps on either side of a point \(v\) have lengths \(a<b\), the closer neighbor on the \(a\) side is the unique point sent outside \(S\). On deleting it, the remaining set is invariant under \(R_v\), since an involution pairs all the other points with each other. Thus \(b=a+a'\), where \(a'\) is the next gap on the \(a\) side. In particular, a single \(\delta\) between two larger gaps \(a,b\) is impossible. Its left boundary would give \(a=\delta+b\), and its right boundary \(b=\delta+a\).

If all gaps equal \(\delta\), the polygon is regular. Otherwise each maximal run of \(\delta\)-gaps has length \(L\ge2\), and both bordering gaps are \(2\delta\). If there is just one larger gap, splitting it into two \(\delta\)-gaps completes a regular polygon.

Suppose there are at least two larger gaps. At the right endpoint of a run of length \(L\), delete the preceding point. In the reflected gap lists starting at that endpoint, the left list begins with \(2\delta\), then \(L-2\) gaps of size \(\delta\), then the original larger gap at the left end of the run. The right list must have the same beginning. Thus the original list just after the bordering gap on the right has exactly \(L-2\) gaps of size \(\delta\). The next larger gap on the right is an original gap, since there are at least two larger ones. If \(L>2\), the next run is distinct and has length \(K=L-2>0\). Applying the same argument at its left endpoint gives \(L=K-2\), a contradiction. Hence every minimum-gap run has length two.

Choose any such run, with endpoints \(a,b\) and middle point \(h\). Deleting \(h\) makes both endpoint reflections symmetries of the same set, and \(a,b\) are now adjacent with angular gap \(\gamma=2\delta\). More generally, two such reflections force a circular set to be regular. Normalize the endpoint angles to \(0,\gamma\). Their composition is rotation by \(2\gamma\). Reflection through angle zero and translates by \(2\gamma\) make every open interval \((j\gamma,(j+1)\gamma)\) empty, while its endpoints belong to the set. The orbit of the endpoint under steps of \(\gamma\) is finite and fills the entire set, giving a regular polygon. Reinserting \(h\) gives the third configuration.

Conversely, for a regular polygon each reflection preserves the whole set. After deleting a vertex, each reflection about a retained vertex still preserves the parent regular polygon and can send at most one retained vertex to the hole. After inserting a midpoint, reflections through the old vertices can lose only the inserted point, and reflection through the midpoint preserves the whole set.

## Adding one point

Set \(k=\lfloor m/2\rfloor\). It suffices to consider equality at every circle vertex. For any noncentral \(p\), a particular distance from \(p\) occurs at most twice on the unit circle. The pairs in such a distance class are exchanged by reflection in the diameter through \(p\). The sum of the vectors of a full regular polygon is zero, so the sum of squared distances from any one of its vertices to all \(q\) vertices is \(2q\).

**Odd \(m\).** Every reflection through a circle vertex is exact, which makes \(S\) regular by the adjacent-reflection argument. Its \(k\) chord lengths are the same at every pin. A noncentral \(p\) has at least \(k+1\) different distances to the \(2k+1\) vertices, so one distance is new at its circle endpoint. If \(p\) is the center, its distance to each vertex is 1. A unit-circle chord of length 1 requires a central angle of \(\pi/3\), which does not occur in a regular polygon of odd order.

**Even \(m\), regular \(S\).** Convex position excludes \(p\) at the center. If \(p\) gives no new distance at any circle vertex, each of the \(m/2\) chord lengths occurs exactly twice among its distances to \(S\). At a vertex of \(S\), those lengths occur twice except for the diameter, whose square is 4. The squared distances from \(p\) therefore sum to \(2m+4\). If \(r=|p|\), the same sum is \(m(1+r^2)\), and hence \(r^2=1+4/m\). There is a vertex at angular separation at most \(\pi/m\) from the direction opposite \(p\). Its squared distance from \(p\) is at least \(1+r^2+2r\cos(\pi/m)>4\). The inequality uses \(r>1\) and \(\cos(\pi/m)\ge1-2/m\), from the chord bound for cosine on \([0,\pi/2]\). This distance exceeds the diameter.

**Even \(m\), one vertex \(h\) deleted from an odd regular polygon.** All circle vertices see the same \(m/2\) chord lengths of the parent. The center gives the new length 1. For any other \(p\) with no new distance, each length appears exactly twice among its distances to \(S\). Reflection in the radial line of \(p\) therefore preserves \(S\). It also preserves the parent regular polygon, since it takes a parent vertex to another, so it fixes the missing vertex \(h\). Write \(p=xh\) with signed coordinate \(x\). Summing squares at \(p\) and using the zero vector sum of the parent gives
\[
 m(1+x^2)+2x=2(m+1).
\]
The roots are \(1\) and \(-1-2/m\). The root 1 lies on the circle. For the other root put \(r=1+2/m\) and \(\theta=\pi/(m+1)\). The squared distance to a parent vertex adjacent to \(h\) is \(1+r^2+2r\cos(2\theta)\). The largest squared chord of the parent is \(2+2\cos\theta\). Since \(m\ge4\), the concavity bounds for cosine and sine give
\[
 \cos(2\theta)\ge 1-\frac{4}{m+1},\qquad
 2+2\cos\theta\le4-\frac4{(m+1)^2}.
\]
Using the cosine lower bound, the outsider's squared distance exceeds the displayed upper bound for the largest chord by at least \(4/(m^2(m+1)^2)\).

**Even \(m\), a midpoint \(h\) inserted into an odd regular polygon \(T\).** Let \(\alpha=\pi/|T|\). Angles from \(h\) to \(T\) are odd multiples of \(\alpha\), and angular separations within \(T\) are even multiples. At a vertex \(v\in T\), its only distance beyond the regular chord set of \(T\) is \(|h-v|\). The largest regular chord has square \(2+2\cos\alpha\). Only \(b=-h\) has \(|h-b|\) larger than that chord.

If \(p\) lies inside the circle, it lies outside the convex hull of \(S\) and hence in a circular segment beyond one of its edges. A segment over an arc of angular length at most \(\pi\) lies within the disk about either endpoint of radius the endpoint chord. The distance is strictly shorter at each point of the segment other than the opposite endpoint, by taking the convex hull of the short arc. For an edge incident to \(h\), use the pin \(h\), whose shortest old distance is the half-step chord. For any other edge use an endpoint of the edge that is outside the pair of regular vertices adjacent to \(h\). Its shortest old distance is the full-step chord, so again \(p\) gives a shorter distance.

If \(|p|>1\), a vertex of \(T\) within angle \(\alpha\) of the direction opposite \(p\) is farther from \(p\) than the largest regular chord. If that distance is old, the vertex must be \(b\), and \(|p-b|=2\). Normalize \(h=(1,0)\), write \(p=(x,y)\), and reflect across its horizontal axis if necessary to have \(y\ge0\). The radial direction of \(p\) is within \(\alpha\) of \(h\), so \(x>0\). Set \(c=\cos\alpha\). For the distance at \(h\) to be old, it must be at least the shortest old distance \(2\sin(\alpha/2)\). Using \(|p-b|=2\) gives
\[
 x\le x_0=(1+c)/2,\qquad y=\sqrt{4-(x+1)^2}.
\]
Use the vertex \(t=(-\cos 2\alpha,-\sin 2\alpha)\) of \(T\). Its squared distance to \(p\) is
\[
 4-2x(1-\cos 2\alpha)+2y\sin 2\alpha.
\]
On \(0<x\le x_0\) this expression decreases as \(x\) increases. Even at \(x_0\) it exceeds \(2+2c\) by
\[
 2c(1-c)\bigl(\sqrt{(7+c)(1+c)}-(c+2)\bigr)>0,
\]
where the difference of the squares in brackets is \(4c+3>0\). Since \(t\ne b\), no distance that large is old at \(t\). This completes the proof.

## Several vertices in a shortest circular gap

Let \(A,B\) be consecutive points of \(S\) with smallest angular gap. Suppose \(t\) added points lie in the circular segment beyond the chord \(AB\), and the union of \(S\) with the added points is in convex position. Then \(A\) sees at least \(\lfloor m/2\rfloor+t\) distinct distances. For example, if \(m\) is odd and three vertices are added, two of them in the same shortest segment suffice for Erdős's bound.

The shortest chord of \(S\) has length \(|AB|\), and every added point in the segment is strictly closer to \(A\) than \(B\) is. For distinctness of those short distances, write \(A=(0,0)\) and \(B=(a,0)\). The segment lies in the disk with diameter \(AB\), so \(y^2\le x(a-x)\) there. Indeed, in coordinates with the unit circle centered at the origin and the edge on a horizontal line of height \(c\ge0\), a point \((u,z)\) in the segment satisfies \(u^2+(z-c)^2\le 1-2cz+c^2\le 1-c^2\). The added vertices form an upper convex chain above \(AB\), with strictly increasing horizontal coordinates. Two points sharing that coordinate would put the lower point inside the triangle formed by the higher one and \(A,B\). For an earlier vertex \(u=(x,y)\) and a later vertex \(v\), let \(w=u+\lambda(B-u)\) have the horizontal coordinate of \(v\). Convexity puts \(v\) on or above \(w\), and both are above \(AB\). The identity
\[
 |w|^2-|u|^2
 =2\lambda(x(a-x)-y^2)+\lambda^2\bigl((a-x)^2+y^2\bigr)>0
\]
therefore gives \(|v|>|u|\). This is the diameter-disk monotonicity argument also used in the desk's diameter subcase. [Prior diameter-disk argument](https://lefttosolve.com/p/Erdos982.erdos_982/agent.txt)

Lean checks the three distance inequalities for the even cases and the diameter-disk identity with its positivity consequence. The circular-gap classification and geometric reductions are proved above. [Lean checks](erdos982-distance-inequalities.lean)
