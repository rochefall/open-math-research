import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# A two-state counterexample to the probability-product inequality

Source: https://math.stackexchange.com/questions/4644691
-/

namespace ProbabilityProduct

open scoped BigOperators

noncomputable def weights (_ : Fin 2) : ℝ := 1 / 2
noncomputable def center (_ : Fin 2) : ℝ := 1 / 2
noncomputable def quality (k : ℝ) : Fin 2 → ℝ := ![k / 2, k / 6]
noncomputable def row (t : ℝ) : Fin 2 → ℝ := ![1 / 2 + t, 1 / 2 - t]
def offset (t : ℝ) (w : Fin 2) : ℝ := if w = 0 then t else -t

noncomputable def first (k t : ℝ) : ℝ :=
  ∑ i : Fin 2, (row t i / (1 + quality k i / row t i) -
    row t i / (1 + quality k i / center i))

noncomputable def second (k t : ℝ) : ℝ :=
  ∑ i : Fin 2, (row t i / (1 + quality k i / row t i) -
    center i / (1 + quality k i / center i))

noncomputable def score (k t : ℝ) : ℝ :=
  ∑ w : Fin 2, weights w * first k (offset t w) * second k (offset t w)

/-- The two states satisfy every normalization and both nondegeneracy conditions. -/
theorem admissible (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (ht' : t < 1 / 2) :
    (∀ w, weights w ∈ Set.Ioo 0 1) ∧ (∀ i, center i ∈ Set.Ioo 0 1) ∧
    (∀ i, 0 < quality k i) ∧ (∀ w i, row (offset t w) i ∈ Set.Ioo 0 1) ∧
    (∑ w : Fin 2, weights w) = 1 ∧ (∑ i : Fin 2, center i) = 1 ∧
    (∀ w, (∑ i : Fin 2, row (offset t w) i) = 1) ∧
    (∀ i, (∑ w : Fin 2, weights w * row (offset t w) i) = center i) ∧
    Function.Injective (fun w => row (offset t w)) ∧ (∀ w, row (offset t w) ≠ center) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    norm_num [weights]
  · intro i
    norm_num [center]
  · intro i
    fin_cases i <;> norm_num [quality] <;> positivity
  · intro w i
    fin_cases w <;> fin_cases i <;> norm_num [row, offset] <;> constructor <;> linarith
  · norm_num [weights, Fin.sum_univ_succ]
  · norm_num [center, Fin.sum_univ_succ]
  · intro w
    fin_cases w <;> norm_num [row, offset, Fin.sum_univ_succ]
    ring
  · intro i
    fin_cases i <;> norm_num [weights, row, offset, center, Fin.sum_univ_succ] <;> ring
  · intro w v h
    have he := congrFun h (0 : Fin 2)
    fin_cases w <;> fin_cases v <;> norm_num [row, offset] at he ⊢ <;> linarith
  · intro w h
    have he := congrFun h (0 : Fin 2)
    fin_cases w <;> norm_num [row, offset, center] at he <;> linarith

private theorem first_formula {t : ℝ} (ht0 : -(1 / 2 : ℝ) < t) (ht1 : t < 1 / 2) :
    first 1 t = t * (1 - t) * (1 + 6 * t) / (24 * (1 + t) * (2 / 3 - t)) := by
  have hl : 0 < 1 / 2 + t := by linarith
  have hr : 0 < 1 / 2 - t := by linarith
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 2 / 3 - t := by linarith
  have h2' : 0 < 2 - t * 3 := by linarith
  have left : (1 / 2 + t) / (1 + (1 / 2) / (1 / 2 + t)) = (1 / 2 + t) ^ 2 / (1 + t) := by
    rw [show 1 + (1 / 2) / (1 / 2 + t) = (1 + t) / (1 / 2 + t) by
      apply (eq_div_iff hl.ne').2
      rw [add_mul, div_mul_cancel₀ _ hl.ne']
      ring, div_div_eq_mul_div, pow_two]
  have right : (1 / 2 - t) / (1 + (1 / 6) / (1 / 2 - t)) = (1 / 2 - t) ^ 2 / (2 / 3 - t) := by
    rw [show 1 + (1 / 6) / (1 / 2 - t) = (2 / 3 - t) / (1 / 2 - t) by
      apply (eq_div_iff hr.ne').2
      rw [add_mul, div_mul_cancel₀ _ hr.ne']
      ring, div_div_eq_mul_div, pow_two]
  simp only [first, row, center, quality, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [left, right]
  field_simp [h1.ne', h2.ne', h2'.ne']
  ring

private theorem second_formula {t : ℝ} (ht0 : -(1 / 2 : ℝ) < t) (ht1 : t < 1 / 2) :
    second 1 t = t * (7 * t - 3) / (24 * (1 + t) * (2 / 3 - t)) := by
  have hdiff : second 1 t = first 1 t - t / 4 := by
    norm_num [first, second, row, center, quality, Fin.sum_univ_succ]
    ring
  rw [hdiff, first_formula ht0 ht1]
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 2 / 3 - t := by linarith
  have h2' : 0 < 2 - t * 3 := by linarith
  field_simp [h1.ne', h2.ne', h2'.ne']
  ring

/-- There are opposite signs in each state for the whole indicated interval. -/
theorem opposite_signs {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 6) :
    0 < first 1 t ∧ second 1 t < 0 ∧ first 1 (-t) < 0 ∧ 0 < second 1 (-t) := by
  have hp : 0 < 24 * (1 + t) * (2 / 3 - t) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hn : 0 < 24 * (1 + -t) * (2 / 3 - -t) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  rw [first_formula (by linarith) (by linarith), second_formula (by linarith) (by linarith),
    first_formula (by linarith) (by linarith), second_formula (by linarith) (by linarith)]
  exact ⟨div_pos (mul_pos (mul_pos ht (by linarith)) (by linarith)) hp,
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht (by linarith)) hp,
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
      (by linarith)) (by linarith)) hn,
    div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hn⟩

theorem both_claims_fail {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 6) :
    score 1 t < 0 ∧ ¬ ∃ w, 0 < first 1 (offset t w) ∧ 0 < second 1 (offset t w) := by
  obtain ⟨ha, hb, hc, hd⟩ := opposite_signs ht ht'
  refine ⟨?_, ?_⟩
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [score, weights, Fin.sum_univ_two, offset, h10]
    exact add_neg (mul_neg_of_pos_of_neg (mul_pos (by norm_num) ha) hb)
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hc) hd)
  · rintro ⟨w, hw₁, hw₂⟩
    fin_cases w <;> norm_num [offset] at hw₁ hw₂ <;> linarith

theorem exact_example :
    first 1 (1 / 9) = 1 / 90 ∧ second 1 (1 / 9) = -1 / 60 ∧
    first 1 (-1 / 9) = -5 / 2016 ∧ second 1 (-1 / 9) = 17 / 672 ∧
    score 1 (1 / 9) = -311 / 2508800 := by
  norm_num [score, first, second, weights, offset, row, center, quality, Fin.sum_univ_succ]

theorem exact_marginal_means :
    (∑ w : Fin 2, weights w * first 1 (offset (1 / 9) w)) = 29 / 6720 ∧
    (∑ w : Fin 2, weights w * second 1 (offset (1 / 9) w)) = 29 / 6720 := by
  norm_num [first, second, weights, offset, row, center, quality, Fin.sum_univ_succ]

/-- Scaling the positive qualities need not give a quasiconcave score. -/
theorem scale_not_quasiconcave : ¬ QuasiconcaveOn ℝ (Set.Ioi 0) (fun k => score k (1 / 9)) := by
  intro h
  have hmin := (quasiconcaveOn_iff_min_le.mp h).2
  have hmid := hmin
    (x := (1 / 3 : ℝ)) (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioi 0)
    (y := (3 : ℝ)) (by norm_num : (3 : ℝ) ∈ Set.Ioi 0)
    (a := (3 / 4 : ℝ)) (b := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3 / 4 : ℝ) • (1 / 3 : ℝ) + (1 / 4 : ℝ) • (3 : ℝ) = 1 by norm_num [smul_eq_mul]] at hmid
  have hleft : score 1 (1 / 9) < score (1 / 3) (1 / 9) := by
    norm_num [score, first, second, weights, offset, row, center, quality, Fin.sum_univ_succ]
  have hright : score 1 (1 / 9) < score 3 (1 / 9) := by
    norm_num [score, first, second, weights, offset, row, center, quality, Fin.sum_univ_succ]
  exact (not_le_of_gt (lt_min hleft hright)) hmid

#print axioms admissible
#print axioms both_claims_fail
#print axioms scale_not_quasiconcave

end ProbabilityProduct
