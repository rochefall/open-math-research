import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# An ellipsoid that escapes the sphere in every orthant

Source: https://math.stackexchange.com/questions/3431835
-/

namespace EllipsoidOrthants

open Matrix
open scoped BigOperators

noncomputable def A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1 / 4, -1 / 4, 0;
     -1 / 4, 1, -1 / 4, 0;
     -1 / 4, -1 / 4, 1, 0;
     0, 0, 0, 1]

def squaredNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

private noncomputable def quadratic (x : Fin 4 → ℝ) : ℝ :=
  squaredNorm x - (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) / 2

private theorem quadratic_eq (x : Fin 4 → ℝ) : x ⬝ᵥ (A *ᵥ x) = quadratic x := by
  simp [A, quadratic, squaredNorm, dotProduct, mulVec, Fin.sum_univ_succ]
  ring

theorem diagonal_one (i : Fin 4) : A i i = 1 := by
  fin_cases i <;> norm_num [A]

theorem positive_definite : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro x hx
    have hx₁ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hx₁
    have hsum : 0 < squaredNorm x :=
      (sq_pos_of_ne_zero hi).trans_le
        (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
          (Finset.mem_univ i))
    have hlower : squaredNorm x / 2 ≤ quadratic x := by
      have hnorm : squaredNorm x = x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2)) := by
        simp only [squaredNorm, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        all_goals rfl
      rw [quadratic, hnorm]
      nlinarith only [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2),
        sq_nonneg (x 1 - x 2), sq_nonneg (x 3)]
    rw [star_trivial, quadratic_eq]
    linarith

/-- A Boolean sign encoding of an orthant. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

private def base (a b c d : Bool) : Fin 4 → ℝ :=
  if a = b then ![2 * sign a, 3 * sign b, sign c, sign d]
  else if a = c then ![2 * sign a, sign b, 3 * sign c, sign d]
  else ![sign a, 2 * sign b, 3 * sign c, sign d]

private theorem base_data (a b c d : Bool) :
    let v := base a b c d
    (∀ i, 1 ≤ sign (![a, b, c, d] i) * v i) ∧
    squaredNorm v = 15 ∧ quadratic v < 15 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [base, sign]
  · cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [base, sign, squaredNorm, Fin.sum_univ_succ]
  · cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [base, sign, squaredNorm, quadratic, Fin.sum_univ_succ, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]

/-- The same matrix refutes the conjecture in all 16 orthants, even with every
coordinate required to have absolute value strictly larger than one. -/
theorem witness_in_every_orthant (s : Fin 4 → Bool) :
    ∃ x : Fin 4 → ℝ, (∀ i, 1 < sign (s i) * x i) ∧
      x ⬝ᵥ (A *ᵥ x) = 16 ∧ 16 < squaredNorm x := by
  let v := base (s 0) (s 1) (s 2) (s 3)
  have hvec : (![s 0, s 1, s 2, s 3] : Fin 4 → Bool) = s := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨hsign, hnorm, hquad⟩ := base_data (s 0) (s 1) (s 2) (s 3)
  rw [hvec] at hsign
  have hv : v ≠ 0 := by
    intro h
    change squaredNorm v = 15 at hnorm
    simp [h, squaredNorm] at hnorm
  have hpos : 0 < quadratic v := by
    rw [← quadratic_eq]
    simpa only [star_trivial] using positive_definite.dotProduct_mulVec_pos hv
  let t := Real.sqrt (16 / quadratic v)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 16 / quadratic v := Real.sq_sqrt (by positivity)
  have hscale : t ^ 2 * quadratic v = 16 := by
    rw [ht2, div_mul_cancel₀ _ hpos.ne']
  have hquad' : quadratic v < 15 := hquad
  have hlarge : 1 < t := by
    have hdiv : 1 < 16 / quadratic v := (lt_div_iff₀ hpos).mpr (by linarith)
    by_contra! h
    nlinarith only [ht0, ht2, hdiv, mul_nonneg ht0 (sub_nonneg.mpr h), h]
  have hnormScale : squaredNorm (fun i => t * v i) = t ^ 2 * squaredNorm v := by
    simp [squaredNorm, mul_pow, Finset.mul_sum]
  have hquadScale : quadratic (fun i => t * v i) = t ^ 2 * quadratic v := by
    rw [quadratic, hnormScale, quadratic]
    ring
  refine ⟨fun i => t * v i, ?_, ?_, ?_⟩
  · intro i
    have hi : 1 ≤ sign (s i) * v i := hsign i
    calc
      1 < t := hlarge
      _ ≤ t * (sign (s i) * v i) := by nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr hi)]
      _ = sign (s i) * (t * v i) := by ring
  · rw [quadratic_eq, hquadScale, hscale]
  · rw [hnormScale, ← hscale]
    apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos (zero_lt_one.trans hlarge))
    change squaredNorm v = 15 at hnorm
    linarith

/-- The estimate used for the three-dimensional case with all coordinates at
least one and with the smallest off-diagonal magnitude on the negative edge. -/
theorem three_coordinate_bound {u v w r b c : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hr : 0 ≤ r) (hr1 : r < 1) (hb : r ≤ b) (hc : r ≤ c)
    (hQ : u ^ 2 + v ^ 2 + w ^ 2 + 2 * (-r * u * v + b * u * w + c * v * w) ≤ 9) :
    u ^ 2 + v ^ 2 + w ^ 2 ≤ 9 := by
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hbu := mul_le_mul_of_nonneg_right hb (mul_nonneg hu0 hw0)
  have hcv := mul_le_mul_of_nonneg_right hc (mul_nonneg hv0 hw0)
  have hsum : u + v ≤ 4 := by
    by_contra! hgt
    have hdiff := mul_nonneg (by linarith : 0 ≤ 1 + r) (sq_nonneg (u - v))
    have hh := mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hgt)
    have hh' := mul_pos hh (by linarith : 0 < u + v + 4)
    have hs := mul_nonneg hr (mul_nonneg (by linarith : 0 ≤ w - 1) (by linarith : 0 ≤ u + v))
    have hs' := mul_nonneg hr (sub_nonneg.mpr hgt.le)
    have hw' := mul_nonneg (sub_nonneg.mpr hw) (by linarith : 0 ≤ w + 1)
    nlinarith only [hQ, hbu, hcv, hdiff, hh', hs, hs', hw']
  have hp : u * v ≤ w * (u + v) := by
    have haux := mul_nonneg (sub_nonneg.mpr hsum) (by linarith : 0 ≤ u + v)
    have haux' := mul_nonneg (sub_nonneg.mpr hw) (by linarith : 0 ≤ u + v)
    nlinarith only [sq_nonneg (u - v), haux, haux']
  have hnonneg := mul_nonneg hr (sub_nonneg.mpr hp)
  nlinarith only [hQ, hbu, hcv, hnonneg]

#print axioms positive_definite
#print axioms witness_in_every_orthant
#print axioms three_coordinate_bound

end EllipsoidOrthants
