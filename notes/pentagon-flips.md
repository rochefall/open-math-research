# Nonconvex pentagon flip example

reference question with a concrete example and two precise interpretations of flips.

For curved arcs, Fomin, Shapiro and Thurston, Cluster algebras and triangulated surfaces I (https://doi.org/10.1007/s11511-008-0030-7), Definition 2.2 and the flip discussion in Section 3, give the applicable construction. Arcs are taken up to isotopy. The closure of a simple polygon is an unpunctured disk with cyclically marked boundary points, so deforming the polygon preserves its topological arc and flip complexes. For a pentagon this gives the usual five-cycle of type A2.

For geometric straight diagonals, the flip graph of a simple polygon in general position is the induced subgraph of the convex polygon flip graph on triangulations whose diagonals are all interior. Topological compatibility is endpoint nonalternation. For interior straight segments with distinct endpoints, a proper intersection is transverse and unique, so the same criterion applies. A combinatorial triangulation using only interior segments thus gives an actual triangulation, and adjacency is exactly exchange of one diagonal in both graphs.

For example, take A=(0,0), B=(4,0), C=(4,4), D=(2,h), E=(0,4) in boundary order. At h=3, CE lies outside the interior and the other four diagonals lie inside. The three available triangulations are {AC,AD}, {AD,BD}, and {BD,BE}, with flips forming a path. At h=1, AC and BE also leave the polygon, already at x=2 where their ordinate is 2>h. Then {AD,BD} is the unique triangulation. To check interiority, the upper boundary consists of the segments ED and DC; comparing the piecewise-linear ordinates at their breakpoints suffices. A three-vertex path has degree-one seeds and cannot be the full rank-two exchange graph under ordinary seed mutation. This provides an explicit example of the deformation dependence mentioned in the question. The MathOverflow post asks for references; no new conjecture statement was submitted.

[Left to Solve problem](https://lefttosolve.com/p/mo-228281)
