import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# A counterexample to the mirror-symmetry conjecture in OEIS A386671

Charles L. Hohn's entry conjectures that the walks are mirror-symmetric when
their steps are arranged by increasing angle. Its eight-step example at
length 40885 supplies the base walk for this construction.

Source: https://oeis.org/A386671

`IsSeg`, `Congr`, and `IsWalk` use the definitions from the Left to Solve
statement for A386671, credited there to Sudharsan Rajendiran. The symmetry
claim below concerns the vertices of the polygon after sorting the steps.
-/

namespace A386671Symmetry

abbrev Point := ℤ × ℤ

def IsSeg (k : ℕ) (v : Point) : Prop :=
  v.1 ^ 2 + v.2 ^ 2 = (k : ℤ) ^ 2 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ Int.gcd v.1 v.2 = 1

def Congr (v w : Point) : Prop :=
  (|v.1| = |w.1| ∧ |v.2| = |w.2|) ∨ (|v.1| = |w.2| ∧ |v.2| = |w.1|)

def IsWalk (k : ℕ) (l : List Point) : Prop :=
  l ≠ [] ∧ (∀ v ∈ l, IsSeg k v) ∧ l.Pairwise (fun v w => ¬ Congr v w) ∧
    (l.map Prod.fst).sum = 0 ∧ (l.map Prod.snd).sum = 0

instance (k : ℕ) (v : Point) : Decidable (IsSeg k v) := by
  unfold IsSeg
  infer_instance

instance (v w : Point) : Decidable (Congr v w) := by
  unfold Congr
  infer_instance

instance (k : ℕ) (l : List Point) : Decidable (IsWalk k l) := by
  unfold IsWalk
  infer_instance

def addPoint (v w : Point) : Point := (v.1 + w.1, v.2 + w.2)

def subPoint (v w : Point) : Point := (v.1 - w.1, v.2 - w.2)

def det (v w : Point) : ℤ := v.1 * w.2 - v.2 * w.1

private def upper (v : Point) : Prop :=
  0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)

/-- Strict order by counterclockwise polar angle, starting at the positive horizontal axis. -/
def AngleLT (v w : Point) : Prop :=
  (upper v ∧ ¬ upper w) ∨ ((upper v ↔ upper w) ∧ 0 < det v w)

instance (v w : Point) : Decidable (AngleLT v w) := by
  unfold AngleLT upper
  infer_instance

/-- The partial sums, with the repeated endpoint of a closed walk dropped. -/
def vertices (edges : List Point) : List Point :=
  (edges.scanl addPoint (0, 0)).dropLast

/-- Each side has every vertex other than its two endpoints strictly to its left. -/
def StrictlyConvex (points : List Point) : Prop :=
  ∀ side ∈ points.zip (points.drop 1 ++ points.take 1), ∀ w ∈ points,
    w ≠ side.1 → w ≠ side.2 → 0 < det (subPoint side.2 side.1) (subPoint w side.1)

instance (points : List Point) : Decidable (StrictlyConvex points) := by
  unfold StrictlyConvex
  infer_instance

def reflectionImage (a b u v : ℝ) (p q : Point) : Prop :=
  (q.1 : ℝ) = a * (p.1 : ℝ) + b * (p.2 : ℝ) + u ∧
  (q.2 : ℝ) = b * (p.1 : ℝ) - a * (p.2 : ℝ) + v

/-- An affine reflection preserving the vertex set. The linear part has matrix
`[[a, b], [b, -a]]`. The conditions on the translation make the map an involution. -/
def MirrorSymmetric (points : Finset Point) : Prop :=
  ∃ a b u v : ℝ, a ^ 2 + b ^ 2 = 1 ∧
    a * u + b * v + u = 0 ∧ b * u - a * v + v = 0 ∧
    ∀ p ∈ points, ∃ q ∈ points, reflectionImage a b u v p q

/-- The symmetry claim, with the order of the edges made explicit. -/
def SymmetryConjecture : Prop :=
  ∀ (k : ℕ) (edges : List Point), IsWalk k edges → edges.Pairwise AngleLT →
    MirrorSymmetric (vertices edges).toFinset

private def sqDistance (p q : Point) : ℤ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private theorem sqDistance_preserved {a b u v : ℝ} (h : a ^ 2 + b ^ 2 = 1)
    {p q x y : Point} (hp : reflectionImage a b u v p x)
    (hq : reflectionImage a b u v q y) : sqDistance x y = sqDistance p q := by
  have hreal : (sqDistance x y : ℝ) = (sqDistance p q : ℝ) := by
    unfold sqDistance
    push_cast
    rw [hp.1, hp.2, hq.1, hq.2]
    linear_combination (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 +
      ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) * h
  exact_mod_cast hreal

private def HasDistance (points : Finset Point) (p : Point) (d : ℤ) : Prop :=
  ∃ q ∈ points, sqDistance p q = d

private instance (points : Finset Point) (p : Point) (d : ℤ) :
    Decidable (HasDistance points p d) := by
  unfold HasDistance
  infer_instance

/-- Two squared distances characterize this vertex within the finite point set. -/
private def IsAnchor (points : Finset Point) (p : Point) (d e : ℤ) : Prop :=
  p ∈ points ∧ HasDistance points p d ∧ HasDistance points p e ∧
    ∀ q ∈ points, HasDistance points q d → HasDistance points q e → q = p

private instance (points : Finset Point) (p : Point) (d e : ℤ) :
    Decidable (IsAnchor points p d e) := by
  unfold IsAnchor
  infer_instance

private theorem hasDistance_image {points : Finset Point} {a b u v : ℝ}
    (h : a ^ 2 + b ^ 2 = 1) (hMap : ∀ p ∈ points, ∃ q ∈ points, reflectionImage a b u v p q)
    {p x : Point} (hp : reflectionImage a b u v p x) {d : ℤ}
    (hd : HasDistance points p d) : HasDistance points x d := by
  obtain ⟨q, hq, hqd⟩ := hd
  obtain ⟨y, hy, hqy⟩ := hMap q hq
  exact ⟨y, hy, (sqDistance_preserved h hp hqy).trans hqd⟩

private theorem anchor_fixed {points : Finset Point} {a b u v : ℝ}
    (h : a ^ 2 + b ^ 2 = 1) (hMap : ∀ p ∈ points, ∃ q ∈ points, reflectionImage a b u v p q)
    {p : Point} {d e : ℤ} (hp : IsAnchor points p d e) : reflectionImage a b u v p p := by
  obtain ⟨x, hx, hpx⟩ := hMap p hp.1
  have heq : x = p := hp.2.2.2 x hx
    (hasDistance_image h hMap hpx hp.2.1) (hasDistance_image h hMap hpx hp.2.2.1)
  simpa only [heq] using hpx

private def baseWalk : List Point :=
  [(38076, 14893), (35844, 19667), (11603, 39204), (-34387, 22116),
    (-37523, 16236), (-26093, -31476), (3636, -40723), (8844, -39917)]

private def multipliers : List Point := [(-660, 989), (1020, -611), (1020, 611)]

private def gaussianMul (z w : Point) : Point :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The 24 steps in increasing polar-angle order. -/
def witness : List Point :=
  [(37875287, 30473184), (35788704, 32898647), (33640873, 35091936),
    (29737897, 38455296), (24544343, 41961024), (-12118584, 47077513),
    (-21561864, 43568777), (-28353264, 39487273), (-39859337, 27827784),
    (-43107703, 22469496), (-48587616, 1547863), (-48193656, -6365833),
    (-46430736, -14399273), (-45846696, -16162697), (-21173033, -43759056),
    (-15368407, -46119024), (-7383024, -48048343), (822696, -48605303),
    (8707776, -47826007), (28590473, -39315864), (33410167, -35311656),
    (47937143, -8073576), (48351144, -5031817), (48577417, -1840344)]

private def constructedWalk : List Point :=
  multipliers.flatMap fun z => baseWalk.map (gaussianMul z)

theorem witness_construction : witness.toFinset = constructedWalk.toFinset := by decide +kernel

private def vertexSet : Finset Point := (vertices witness).toFinset

theorem witness_walk : IsWalk 48612265 witness := by decide +kernel

theorem witness_angle_order : witness.Pairwise AngleLT := by decide +kernel

theorem witness_length : witness.length = 24 := by decide +kernel

theorem witness_distinct_vertices : (vertices witness).Nodup := by decide +kernel

theorem witness_strictly_convex : StrictlyConvex (vertices witness) := by decide +kernel

private theorem anchor_origin : IsAnchor vertexSet (0, 0) 37527548155301090 58108477704234385 :=
  by decide +kernel

private theorem anchor_first :
    IsAnchor vertexSet (37875287, 30473184) 21164913055623317 37329222523492898 :=
  by decide +kernel

private theorem anchor_second :
    IsAnchor vertexSet (73663991, 63371831) 9426063821574724 21072631003772305 :=
  by decide +kernel

theorem witness_asymmetric : ¬ MirrorSymmetric (vertices witness).toFinset := by
  rintro ⟨a, b, u, v, hab, _, _, hMap⟩
  have h0 := anchor_fixed hab hMap anchor_origin
  have h1 := anchor_fixed hab hMap anchor_first
  have h2 := anchor_fixed hab hMap anchor_second
  rcases h0 with ⟨h0x, h0y⟩
  rcases h1 with ⟨h1x, h1y⟩
  rcases h2 with ⟨h2x, _⟩
  norm_num at h0x h0y h1x h1y h2x
  linarith

theorem disproof : ¬ SymmetryConjecture := by
  intro h
  exact witness_asymmetric (h 48612265 witness witness_walk witness_angle_order)

end A386671Symmetry
