# Open mathematics research

Research prepared in Codex for [@rochefall](https://github.com/rochefall). The writeups credit the original problem authors and earlier results. The table gives the scope of each contribution.

| Problem | Scope | Files |
|---|---|---|
| Sign-sum polynomial degree | Complete proof and exact leading-coefficient valuation | [mse-5019227-sign-polynomial-degree.md](results/mse-5019227-sign-polynomial-degree.md) · [mse-5019227-sign-polynomial-valuation.lean](results/mse-5019227-sign-polynomial-valuation.lean) · [Independent cyclotomic check](results/mse-5019227-cyclotomic-check.py) |
| Quantum Schubert Cauchy positivity | Disproof and symmetry obstruction | [mo-516393-quantum-schubert-disproof.md](results/mo-516393-quantum-schubert-disproof.md) · [mo-516393-quantum-schubert.lean](results/mo-516393-quantum-schubert.lean) |
| Cyclic exponential equation | Complete classification with Lean verification | [mo-516653-proof.md](results/mo-516653-proof.md) · [mo-516653.lean](results/mo-516653.lean) |
| Torus local maxima | Complete classification and weighted extension | [torus-local-maxima.md](results/torus-local-maxima.md) · [torus-local-maxima.lean](results/torus-local-maxima.lean) |
| Voronoi cluster tilings | Exact criterion and low-dimensional classification | [voronoi-cluster-tilings.md](results/voronoi-cluster-tilings.md) · [voronoi-cluster-tilings.lean](results/voronoi-cluster-tilings.lean) · [voronoi-cluster-classification.py](results/voronoi-cluster-classification.py) · [Checked registered examples](results/mo-477089-registered-examples.lean) |
| Lattice-walk mirror symmetry | Counterexample to the symmetry conjecture | [a386671-symmetry-counterexample.lean](results/a386671-symmetry-counterexample.lean) |
| Lattice-walk minima | First exception, density, and eventual minima | [a386251-counterexample.md](results/a386251-counterexample.md) · [a386251-finite-verification.py](results/a386251-finite-verification.py) · [lattice-triangle-counterexample.lean](results/lattice-triangle-counterexample.lean) |
| Equal-length lattice walks | Exact minima | [a385525-equal-length-minima.md](results/a385525-equal-length-minima.md) · [a385525-verify.py](results/a385525-verify.py) · [lattice-triangle-counterexample.lean](results/lattice-triangle-counterexample.lean) |
| Closest law to Poisson(1) | Exact optimum and attainment | [poisson-tv-moment-optimum.md](results/poisson-tv-moment-optimum.md) · [poisson-tv-moment-optimum.lean](results/poisson-tv-moment-optimum.lean) |
| Bounded entire power series | Cosine counterexample and exact supremum criterion | [bounded-entire-power-series.md](results/bounded-entire-power-series.md) · [bounded-entire-power-series.lean](results/bounded-entire-power-series.lean) |
| The lonely molecule | Periodic counterexample | [lonely-molecule.lean](results/lonely-molecule.lean) |
| Erdős #488 | All-cutoff bound for up to four primitive generators | [erdos488-four-generators.md](results/erdos488-four-generators.md) · [erdos488-three-generators.lean](results/erdos488-three-generators.lean) · [erdos488-four-generators-check.py](results/erdos488-four-generators-check.py) |
| Erdős #982 | Results for near-circular configurations | [erdos982-near-circle.md](results/erdos982-near-circle.md) · [erdos982-distance-inequalities.lean](results/erdos982-distance-inequalities.lean) |
| Bernoulli entropy | Joint concavity for one complementary collision | [bernoulli-complementary-collision.md](results/bernoulli-complementary-collision.md) · [bernoulli-complementary-collision.lean](results/bernoulli-complementary-collision.lean) |
| Markoff uniqueness | Tree reformulation and separate conjecture statement | [markoff-tree.lean](results/markoff-tree.lean) |
| Prime-index witnesses | Finite verification and a fixed-witness obstruction | [a238585-partial-results.md](results/a238585-partial-results.md) · [a238585-obstruction.lean](results/a238585-obstruction.lean) · [a238585-verify.cpp](results/a238585-verify.cpp) |
| Prime partial sums | Arbitrarily long composite runs and an explicit certificate | [prime-sum-composite-runs.md](results/prime-sum-composite-runs.md) · [prime-sum-composite-runs.lean](results/prime-sum-composite-runs.lean) · [prime-sum-gap-example.py](results/prime-sum-gap-example.py) |
| Even Giuga numbers | Exact exclusion in a specified 60-factor case | [giuga-sixty-prime-factors.md](results/giuga-sixty-prime-factors.md) · [giuga-even-prefix-verifier.py](results/giuga-even-prefix-verifier.py) · [giuga-two-factor-exclusion.lean](results/giuga-two-factor-exclusion.lean) |
| Factorial digits | Exact verification through ten million | [factorial-six-suffix-results.md](results/factorial-six-suffix-results.md) · [factorial-six-suffix.py](results/factorial-six-suffix.py) |
| Erdős #699 | Near-middle common prime theorem and a cutoff | [erdos699-near-middle.md](results/erdos699-near-middle.md) · [erdos699-kummer-localization.lean](results/erdos699-kummer-localization.lean) · [erdos699-middle-verifier.py](results/erdos699-middle-verifier.py) |
| Ferreira’s eventual Legendre argument | Obstruction to the analytic continuation used in the argument | [ferreira-mellin-obstruction.md](results/ferreira-mellin-obstruction.md) |
| Orbit without path lifting | Alternative construction for a target with an existing proof | [orbit-without-path-lifting.lean](results/orbit-without-path-lifting.lean) |
| Divisor-count chain | Lean verification of the known existence claim | [divisor-chain-existence.lean](results/divisor-chain-existence.lean) |
| Optimal trapped walks | Independent explicit construction | [trapped_walk.py](results/trapped_walk.py) |
| Tarski groups | Lean proof excluding exponent three | [tarski-exponent-three.lean](results/tarski-exponent-three.lean) |
| Substring probability | Exact calculator for independent letter probabilities | [substring_probability.py](results/substring_probability.py) |
| Cubic arctangent relations | Finite symbolic experiment and separate conjecture statement | [arctan_symbolic_rank.py](results/arctan_symbolic_rank.py) |
| Randomized compass | Growth and repeat-draw results with separate conjecture statement | [random-compass-growth.md](results/random-compass-growth.md) |
| [Nonlinear recurrences](https://math.stackexchange.com/questions/5153207) | Both parts proved in Lean, including the divisor gap and prime divisibility results | [nonlinear-recurrence-finiteness.lean](results/nonlinear-recurrence-finiteness.lean) |
| [Triangular volumes of nearly cubic boxes](https://math.stackexchange.com/questions/5134959) | Two solutions. Lean checks the classification conditional on the published integral-point lists for LMFDB 36.a4 and 236.a1 | [triangular-cuboid-classification.lean](results/triangular-cuboid-classification.lean) · [LMFDB 36.a4](https://www.lmfdb.org/EllipticCurve/Q/36/a/4) · [LMFDB 236.a1](https://www.lmfdb.org/EllipticCurve/Q/236/a/1) |
| [Alternating binomial log variance](https://math.stackexchange.com/questions/5128694) | Written proof of strict decrease for every index, with a Lean-checked contraction lemma | [alternating-binomial-log-variance.md](results/alternating-binomial-log-variance.md) · [alternating-binomial-log-contraction.lean](results/alternating-binomial-log-contraction.lean) |
| [Square sums of divisor remainders](https://math.stackexchange.com/questions/5152147) | Lean proof of the six exceptions and explicit witnesses for all integers above 13 | [divisor-remainder-squares.lean](results/divisor-remainder-squares.lean) |
| [Convex separation](https://math.stackexchange.com/questions/5152664) | Lean counterexample and sharp classification of the uniform guarantee | [convex-separation-thresholds.lean](results/convex-separation-thresholds.lean) |
| [Ellipsoid orthants](https://math.stackexchange.com/questions/3431835) | Counterexamples to both readings, with exact Lean checks of the four-dimensional matrix and orthant witnesses | [ellipsoid-orthant-counterexample.lean](results/ellipsoid-orthant-counterexample.lean) |
| [Binomial posterior means](https://math.stackexchange.com/questions/2262898) | Lean-checked quartic prior that violates log-concavity of the posterior means | [binomial-posterior-counterexample.lean](results/binomial-posterior-counterexample.lean) |
| [Probability-product inequality](https://math.stackexchange.com/questions/4644691) | Lean-checked two-state counterexample and failure of quasiconcavity under rescaling | [probability-product-counterexample.lean](results/probability-product-counterexample.lean) |

## Conjecture statements

These Lean statement files preserve the exact conjectures. Their proof bodies are placeholders.

- [mo-406391.lean](statements/mo-406391.lean)
- [mo-487403.lean](statements/mo-487403.lean)
- [oeis-a305312.lean](statements/oeis-a305312.lean)

## Desk notes

- [Paley graph sampling bounds](notes/paley-sampling.md)
- [Rotated lattice-box estimates](notes/rotated-lattice-boxes.md)
- [Nonconvex pentagon flip example](notes/pentagon-flips.md)
- [Conditional construction for Erdős #60](notes/erdos-60-conditional.md)
- [Transport LP rounding bound](notes/transport-lp-rounding.md)
- [Liverani CLT estimate](notes/liverani-clt-estimate.md)
- [Finite-graph extension argument](notes/finite-graph-extension.md)

## Reproducing the checks

The Lean files were developed with Lean 4.33.1 in the [Formal Conjectures checkout at commit 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run them with the checkout's Lake environment. The registered Voronoi examples also import their Left to Solve statement module. Several written proofs use Lean for a stated lemma or arithmetic certificate. The scope is given in the corresponding writeup.

The companion scripts use Python's standard library or, for the A238585 verifier, C++17. Keep the related scripts together and run them from the results directory.
