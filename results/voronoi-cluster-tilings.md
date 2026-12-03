# Sublattice tilings by Voronoi clusters

Let \(L\) be a Euclidean lattice. Take the cluster consisting of its origin Voronoi cell and every cell sharing a facet with that cell. The cluster tiles by translations along a sublattice exactly when its cell centers represent the cosets of a lattice quotient bijectively. This gives a finite test in every dimension. Every lattice in dimensions one through three passes the test. In dimension four, thirteen of the sixteen Voronoi graph types pass. The three exceptions are \(111-\), \(211+\), and \(C_{2221}\). [Original MathOverflow question](https://mathoverflow.net/questions/477089)

## Criterion in every dimension

Write \(R\subset L\) for the strict Voronoi vectors, the centers of the cells that share a facet with the origin cell. Set \(S=\{0\}\cup R\) and \(m=|S|\). The translated cluster at \(k\) consists of the cells centered at \(k+S\). If the clusters tile, a point in the interior of the Voronoi cell of \(\ell\) has \(\ell\) as its unique closest lattice point, so precisely one translated cluster can contain that cell. Conversely, if every center is assigned to exactly one cluster, the closed cells cover space. An open overlap of cluster interiors would meet the interior of a Voronoi cell and contradict that cell's unique assignment.

For a sublattice \(K\le L\), this is the unique representation property \(\ell=k+s\) with \(k\in K\), \(s\in S\). Equivalently, \(S\to L/K\) is bijective. In that case \([L:K]=m\) and \(mL\subseteq K\) by Lagrange's theorem. Put \(G=L/mL\). The complete finite criterion is the existence of a subgroup \(H\le G\) of index \(m\) with
\[
(s-s')\bmod mL\notin H\qquad\text{for each distinct }s,s'\in S.
\]
Every such \(H\) gives a tiling sublattice by inverse image in \(L\).

In lattice coordinates one can instead enumerate all column Hermite normal forms of determinant \(m\). Reduce each center from the last coordinate to the first, using the diagonal entry and its column. The remainders lie in the diagonal box, which has \(m\) points and one representative per coset. Distinct remainders certify a tiling.

If the input is a positive-definite Gram matrix \(Q\), compute \(R\) by finding the minimum-length vectors in each nonzero class \(\varepsilon\) of \(\mathbb Z^n/2\mathbb Z^n\). Voronoi's criterion retains those classes whose minimizers consist of exactly one opposite pair. The binary representative \(\varepsilon\) gives an initial bound, so it suffices to enumerate \(z\equiv\varepsilon\pmod 2\) with
\[
|z_i|^2\le (\varepsilon^{\mathsf T}Q\varepsilon)(Q^{-1})_{ii}.
\]
This follows from Cauchy–Schwarz in the inner product given by \(Q\), applied to \(z\) and \(Q^{-1}e_i\). [Voronoi's facet criterion, Theorem 17](https://www.ihes.fr/~/vergne/LouisMichel/publications/LatticeGeometry.pdf#page=170)

## All lattices of dimension at most three tile

Every lattice of dimension \(n\le3\) has an obtuse superbase \(b_0,\ldots,b_n\), with \(b_1,\ldots,b_n\) a basis, \(\sum b_i=0\), and \(b_i\cdot b_j\le0\) for \(i\ne j\). Draw the edge \(ij\) when \(w_{ij}=-b_i\cdot b_j>0\). The graph is connected because \(\|\sum_i z_i b_i\|^2=\sum_{i<j}w_{ij}(z_i-z_j)^2\), with \(z_0=0\), is positive definite. [Conway and Sloane, Sections 5–7](https://neilsloane.com/doc/Me169.pdf)

The indicator of a nonempty \(T\subseteq\{1,\ldots,n\}\) minimizes the form in its parity class. It makes each squared difference zero within a parity and one between parities. If both sides of the bipartition are connected, the coordinates must be constant on each side, with value 0 on the side containing 0 and either 1 or −1 on the other. If the odd side is disconnected, changing one component from 1 to −1 gives another minimizer. If the even side is disconnected, changing one component away from 0 from value 0 to value 2 also gives another minimizer. The strict vector pairs are therefore \(\pm\sum_{i\in T}b_i\) for the connected bipartitions.

Each connected graph on two, three, or four vertices is isomorphic to one of the graphs below. The homomorphism to \(\mathbb Z/m\mathbb Z\) sends the basis vectors \(b_1,\ldots,b_n\) to the indicated values. The subset sums from connected bipartitions, with both signs and zero, give every residue once.

| Dimension | Edges | Modulus | Basis images |
|---:|---|---:|---|
| 1 | \(01\) | 3 | \(1\) |
| 2 | \(01,02\) | 5 | \(1,2\) |
| 2 | \(01,02,12\) | 7 | \(1,2\) |
| 3 | \(01,02,03\) | 7 | \(1,2,3\) |
| 3 | \(01,12,23\) | 7 | \(1,1,1\) |
| 3 | \(01,12,02,03\) | 9 | \(1,2,4\) |
| 3 | \(01,12,23,03\) | 13 | \(1,2,6\) |
| 3 | \(01,12,23,03,02\) | 13 | \(1,2,6\) |
| 3 | All six edges | 15 | \(1,2,4\) |

In the two bases used in the MathOverflow examples, the map is \((x,y)\mapsto x+2y\), modulo 5 for Gaussian integers and modulo 7 for Eisenstein integers.

## Four-dimensional classification

The numbering and representatives follow Tables 2.1–2.4 of Vallentin, Weißbach, and Zimmermann. The lattice isomorphisms between their representatives preserve the strict vectors and hence the number of tiling sublattices. [The chromatic number of 4-dimensional lattices, Section 2](https://arxiv.org/html/2407.03513v2#S2)

| Type | Representative | Cluster cells | Tiling sublattices |
|---:|---|---:|---:|
| 1 | \(K_5\) | 31 | 24 |
| 2 | \(K_{3,3}\) | 31 | 24 |
| 3 | \(111-\) | 31 | **0** |
| 4 | \(K_5-1\) | 29 | 12 |
| 5 | \(211+\) | 29 | **0** |
| 6 | \(K_5-1-1\) | 27 | 16 |
| 7 | \(221+\) | 27 | 8 |
| 8 | \(K_5-2-1\) | 25 | 16 |
| 9 | \(222+\) | 25 | 12 |
| 10 | \(C_{2221}\) | 23 | **0** |
| 11 | \(K_5-3\) | 21 | 20 |
| 12 | \(K_4+1\) | 17 | 48 |
| 13 | \(C_{221}+1\) | 15 | 84 |
| 14 | \(C_3+C_3\) | 13 | 24 |
| 15 | \(C_3+1+1\) | 11 | 48 |
| 16 | \(1+1+1+1\) | 9 | 72 |

The companion verifier exhausts the column Hermite normal forms. For each positive diagonal \((d_1,d_2,d_3,d_4)\) of product \(m\), an entry above \(d_i\) in row \(i\) ranges from 0 through \(d_i-1\). This visits one matrix for each sublattice of index \(m\). An independent shortest-vector enumeration reproduced all sixteen generator sets from their Gram matrices. A second tiling computation classifies existence by enumerating the abelian groups of order \(m\) and the possible images of the four basis vectors. It includes the noncyclic quotients needed for types 7 and 9.

## A short proof for the 23-cell obstruction

The Gram matrix for \(C_{2221}\) can be taken as
\[
Q=\begin{pmatrix}
2&0&0&-1\\
0&2&0&-1\\
0&0&2&-1\\
-1&-1&-1&4
\end{pmatrix}.
\]
The strict vectors are the signs of \(e_1,e_2,e_3\) and of \(e_4+\sum_{i\in T}e_i\) for \(T\subseteq\{1,2,3\}\). The connected-bipartition rule gives the same list directly. The superbase graph has edges between 0 and every other vertex and between 4 and each of 1, 2, and 3. [Strict vectors in Table 2.2](https://arxiv.org/html/2407.03513v2#S2.T2)

A tiling sublattice would have index 23. Call the images of the basis vectors \(a,b,c,d\in\mathbb F_{23}\) and put \(r=2d+a+b+c\). Doubling all the center residues gives zero, the six values \(\pm2a,\pm2b,\pm2c\), and the sixteen values \(\pm a\pm b\pm c\pm r\) with independent signs. This list would contain each element of \(\mathbb F_{23}\) once.

Let \(s=a^2+b^2+c^2\) and \(t=r^2\). The second and fourth power sums over \(\mathbb F_{23}\) vanish. Summing over the displayed list cancels the terms with odd sign exponents and yields
\[
24s+16t=0,\qquad 48s^2+96st+16t^2=0.
\]
The first equality gives \(s=7t\). Substitution into the second gives \(4t^2=0\), hence \(r=0\). Changing the sign of \(r\) then repeats a residue, a contradiction.

## Verification

The Left to Solve checker, run locally against the pinned Lean toolchain, accepted both example tilings in the registered statement. The companion Lean source also verifies the quotient criterion for a set in an additive group and the modular contradiction for the 23-cell cluster. The complete four-dimensional counts follow from the published generator classification and the finite enumerations above.
