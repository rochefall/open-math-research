# Paley graph sampling bounds

partial bounds for Bernoulli vertex sampling in mo-258891; the general uniform-in-retention question remains open here.

Write r for retention probability and Q for the q-by-q quadratic character matrix. For a vertex set S the adjacency matrix is (J_S + Q_S - I_S)/2. Cauchy interlacing on the full Paley adjacency spectrum bounds the magnitude of every nonleading adjacency eigenvalue by (sqrt(q)+1)/2. This proves the stated order for r bounded away from zero. The linked MathOverflow answer analyzes independent edge sampling; vertex sampling does not give independent edge indicators.

Sparse regime. Fix epsilon>0. If rq tends to infinity and rq <= (1-epsilon) log_2(q), the requested O(sqrt(rq)) bound holds with probability tending to one. More precisely, on m uniformly sampled distinct labeled vertices the Paley graph has total variation distance at most
  sum_{k=1}^{m-1} 2^(k/2) ((k-1)sqrt(q)+k) / (2(q-k))
from G(m,1/2). To see this, expose the vertices in order. Conditional on k distinct exposed vertices x_i, the next edge-sign vector is (chi(x-x_i))_i for x uniform outside them. Each nonempty Walsh coefficient indexed by T is the average of chi(prod_{i in T}(x-x_i)). Weil's bound gives magnitude at most ((|T|-1)sqrt(q)+k)/(q-k), where k accounts for the excluded points. The polynomial is squarefree because the x_i are distinct. Parseval and Cauchy-Schwarz bound the conditional total variation from uniform by the k-th summand above. Successive coupling gives the claim uniformly over the past vertices. The sum is O(m 2^(m/2)/sqrt(q)) when m <= q/2. Conditional on |S|=m, Bernoulli sampling is exactly uniform; binomial concentration gives m=(1+o(1))rq and m <= (1-epsilon/2)log_2(q) with probability tending to one.

For G(m,1/2), let W be the symmetric matrix with independent fair signs above the diagonal and zero diagonal. For a fixed unit vector x, Hoeffding's inequality gives P(|x^T W x|>t)<=2 exp(-t^2/4) since sum_{i<j}(2x_i x_j)^2<=2. A 1/4-net of size <=9^m gives P(||W||>8sqrt(m))<=2 exp(-(4-log(9))m). The min-max principle for (J+W-I)/2 bounds each nonleading adjacency eigenvalue in magnitude by (||W||+1)/2. Transfer this bound using the total variation estimate. This leaves r tending to zero with larger expected sample sizes untreated.

Exact fourth moment for comparison with the original trace approach: E tr(Q_S^4) = q(q-1)[r^2 + 2(q-2)r^3 + (3-q)r^4]. Closed walks with two distinct vertices contribute q(q-1); those with three contribute 2q(q-1)(q-2), with sign product 1 in both cases. Subtract these from tr(Q^4)=q^2(q-1), using Q^2=qI-J, for the coefficient with four distinct vertices. For q>=5 and rq growing, the three-vertex term dominates the two-vertex term. The prime cases q=5,13,17 were independently enumerated as a check.

Weil: https://doi.org/10.1073/pnas.34.5.204 . For related empirical spectral limits and a distinct extremal-eigenvalue question, see https://arxiv.org/abs/2303.16475 .

[Left to Solve problem](https://lefttosolve.com/p/mo-258891)
