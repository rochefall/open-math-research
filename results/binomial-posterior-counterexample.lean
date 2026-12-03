import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# A counterexample to log-concavity of binomial posterior means

Source: https://math.stackexchange.com/questions/2262898
-/

namespace BinomialPosterior

open MeasureTheory
open scoped BigOperators

/-- The prior density on `[0,1]`, a mixture of `Beta(1,5)` and `Beta(5,1)`. -/
noncomputable def density (x : ℝ) : ℝ := (5 / 14) * (13 * (1 - x) ^ 4 + x ^ 4)

@[fun_prop] theorem continuous_density : Continuous density := by
  unfold density
  fun_prop

theorem density_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < density x := by
  obtain rfl | hpos := eq_or_lt_of_le hx.1
  · norm_num [density]
  · unfold density
    exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
      (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr hx.2) 4)) (pow_pos hpos 4))

noncomputable def moment (k : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ k * density x

private def coeff : Fin 5 → ℝ := ![13, -52, 78, -52, 14]

private theorem density_as_sum (x : ℝ) :
    density x = ∑ i : Fin 5, (5 / 14 : ℝ) * coeff i * x ^ i.val := by
  simp [density, coeff, Fin.sum_univ_succ]
  ring

private theorem moment_formula (k : ℕ) :
    moment k = ∑ i : Fin 5, ((5 / 14 : ℝ) * coeff i) / ((k + i.val + 1 : ℕ) : ℝ) := by
  have hterm (x : ℝ) : x ^ k * density x =
      ∑ i : Fin 5, ((5 / 14 : ℝ) * coeff i) * x ^ (k + i.val) := by
    rw [density_as_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  unfold moment
  simp_rw [hterm]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [Nat.cast_add, div_eq_mul_inv]
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1

theorem moments : moment 0 = 1 ∧ moment 1 = 3 / 14 ∧ moment 2 = 2 / 21 ∧ moment 3 = 3 / 49 := by
  simp only [moment_formula]
  norm_num [coeff, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

theorem density_integral : (∫ x in (0 : ℝ)..1, density x) = 1 := by
  simpa [moment] using moments.1

/-- The unnormalized moment after multiplying the prior by the likelihood
term `x^j * (1-x)^k`. -/
noncomputable def weight (j k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ j * (1 - x) ^ k * density x

/-- Bayes' formula for the mean given `j` successes in two trials. The binomial
coefficient cancels between numerator and denominator. -/
noncomputable def posteriorMean (j : ℕ) : ℝ := weight (j + 1) (2 - j) / weight j (2 - j)

private theorem integrableMoment (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ k * density x) volume 0 1 :=
  Continuous.intervalIntegrable (by fun_prop) 0 1

private theorem weight_zero (j : ℕ) : weight j 0 = moment j := by
  simp [weight, moment]

private theorem weight_one (j : ℕ) : weight j 1 = moment j - moment (j + 1) := by
  have heq (x : ℝ) : x ^ j * (1 - x) ^ 1 * density x =
      x ^ j * density x - x ^ (j + 1) * density x := by rw [pow_one, pow_succ]; ring
  simp_rw [weight, heq]
  exact intervalIntegral.integral_sub (integrableMoment j) (integrableMoment (j + 1))

private theorem weight_two (j : ℕ) : weight j 2 = moment j - 2 * moment (j + 1) + moment (j + 2) := by
  have heq (x : ℝ) : x ^ j * (1 - x) ^ 2 * density x =
      (x ^ j * density x - 2 * (x ^ (j + 1) * density x)) + x ^ (j + 2) * density x := by
    rw [pow_succ x j, pow_add x j 2]
    ring
  have hmul : IntervalIntegrable (fun x : ℝ => 2 * (x ^ (j + 1) * density x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  simp_rw [weight, heq]
  rw [intervalIntegral.integral_add ((integrableMoment j).sub hmul) (integrableMoment (j + 2)),
    intervalIntegral.integral_sub (integrableMoment j) hmul, intervalIntegral.integral_const_mul]
  all_goals rfl

theorem positive_evidence : 0 < weight 0 2 ∧ 0 < weight 1 1 ∧ 0 < weight 2 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := moments
  norm_num [weight_zero, weight_one, weight_two, h0, h1, h2, h3]

theorem posterior_values :
    posteriorMean 0 = 25 / 196 ∧ posteriorMean 1 = 2 / 7 ∧ posteriorMean 2 = 9 / 14 := by
  obtain ⟨h0, h1, h2, h3⟩ := moments
  norm_num [posteriorMean, weight_zero, weight_one, weight_two, h0, h1, h2, h3]

theorem violates_log_concavity : posteriorMean 0 * posteriorMean 2 - posteriorMean 1 ^ 2 = 1 / 2744 := by
  obtain ⟨h0, h1, h2⟩ := posterior_values
  norm_num [h0, h1, h2]

#print axioms density_integral
#print axioms positive_evidence
#print axioms violates_log_concavity

end BinomialPosterior
