import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
The arithmetic step for the degree conjecture in MSE 5019227.
The accompanying written proof identifies the polynomial coefficient with
`leadingCandidate`. This file verifies its nonvanishing, exact valuation and
divisibility when interpreted as an integer coefficient.
-/

namespace SignPolynomialDegree

open scoped BigOperators Nat

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem v_two : padicValRat 2 (2 : ℚ) = 1 := by
  exact padicValRat.self (by decide)

private theorem v_add_nonneg {a b : ℚ}
    (ha : 0 ≤ padicValRat 2 a) (hb : 0 ≤ padicValRat 2 b) :
    0 ≤ padicValRat 2 (a + b) := by
  by_cases h : a + b = 0
  · simp [h]
  · exact (le_min ha hb).trans (padicValRat.min_le_padicValRat_add h)

private theorem v_sum_nonneg (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ s, 0 ≤ padicValRat 2 (f i)) :
    0 ≤ padicValRat 2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact v_add_nonneg (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem add_of_lower_valuation {a b : ℚ}
    (ha : a ≠ 0) (hval : padicValRat 2 a < padicValRat 2 b) :
    a + b ≠ 0 ∧ padicValRat 2 (a + b) = padicValRat 2 a := by
  have hn : a + b ≠ 0 := by
    intro h
    have heq : b = -a := by linarith
    rw [heq, padicValRat.neg] at hval
    exact (lt_irrefl _ hval)
  refine ⟨hn, ?_⟩
  by_cases hb : b = 0
  · simp [hb]
  · exact padicValRat.add_eq_of_lt hn ha hb hval

/-- The von Staudt–Clausen correction has exactly one term of valuation -1. -/
theorem bernoulli_even_valuation (n : ℕ) (hn : 0 < n) :
    padicValRat 2 (bernoulli (2 * n)) = -1 := by
  let s := (Finset.range (2 * n + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ 2 * n)
  have h2 : 2 ∈ s := by
    dsimp [s]
    simp [Finset.mem_range, Nat.prime_two]
    omega
  let rest : ℚ := ∑ p ∈ s.erase 2, (1 : ℚ) / p
  have hvrest : 0 ≤ padicValRat 2 rest := by
    apply v_sum_nonneg
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hp' : p.Prime := (Finset.mem_filter.mp hmem).2.1
    have hnd : ¬2 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp').mp hd with h | h
      · omega
      · exact hne h.symm
    rw [padicValRat.div one_ne_zero (by exact_mod_cast hp'.ne_zero),
      padicValRat.one, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]
    simp
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen n
  have hsplit : rest + (1 : ℚ) / 2 = ∑ p ∈ s, (1 : ℚ) / p := by
    exact Finset.sum_erase_add s (fun p => (1 : ℚ) / p) h2
  have hEq : bernoulli (2 * n) = -(1 / 2 : ℚ) + ((z : ℚ) - rest) := by
    change (z : ℚ) = bernoulli (2 * n) + ∑ p ∈ s, (1 : ℚ) / p at hz
    rw [← hsplit] at hz
    linarith
  have hvz : 0 ≤ padicValRat 2 (z : ℚ) := by
    rw [padicValRat.of_int]
    positivity
  have hvrem : 0 ≤ padicValRat 2 ((z : ℚ) - rest) := by
    rw [sub_eq_add_neg]
    exact v_add_nonneg hvz (by simpa)
  have hvhalf : padicValRat 2 (-(1 / 2 : ℚ)) = -1 := by
    rw [padicValRat.neg, padicValRat.div one_ne_zero (by norm_num), padicValRat.one, v_two]
    norm_num
  rw [hEq, (add_of_lower_valuation (by norm_num) (by rw [hvhalf]; omega)).2, hvhalf]

noncomputable def factorialTerm (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n + 1) * 2 ^ (2 * n - 3) * ((n - 1)! : ℕ) ^ 2

noncomputable def bernoulliTerm (n : ℕ) : ℚ :=
  2 ^ (3 * n - 3) * ((2 : ℚ) ^ (2 * n) - 1) * bernoulli (2 * n) / n

noncomputable def leadingCandidate (n : ℕ) : ℚ := factorialTerm n - bernoulliTerm n

private theorem v_factorialTerm (n : ℕ) :
    padicValRat 2 (factorialTerm n) =
      ↑(2 * n - 3 : ℕ) + 2 * (padicValNat 2 (n - 1)! : ℤ) := by
  -- State the coercion before raising the factorial to a power.
  change padicValRat 2 (((-1 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (2 * n - 3)) *
      (((n - 1)! : ℕ) : ℚ) ^ 2) = _
  rw [padicValRat.mul (mul_ne_zero (by norm_num) (by positivity)) (by positivity),
    padicValRat.mul (by norm_num) (by positivity)]
  simp [padicValRat.pow, v_two]

private theorem v_bernoulliTerm (n : ℕ) (hn : 0 < n) :
    padicValRat 2 (bernoulliTerm n) = ↑(3 * n - 3 : ℕ) - 1 - padicValNat 2 n := by
  have hp : 2 ∣ (2 : ℕ) ^ (2 * n) := by
    have h : 1 ≤ 2 * n := by omega
    exact (by norm_num : 2 ∣ (2 : ℕ) ^ 1).trans (Nat.pow_dvd_pow 2 h)
  have hpos : 1 < (2 : ℕ) ^ (2 * n) := one_lt_pow₀ (by decide) (by omega)
  have hnd : ¬2 ∣ (2 : ℕ) ^ (2 * n) - 1 := by omega
  have hvodd : padicValRat 2 ((2 : ℚ) ^ (2 * n) - 1) = 0 := by
    have hc : (((2 : ℕ) ^ (2 * n) - 1 : ℕ) : ℚ) = (2 : ℚ) ^ (2 * n) - 1 := by
      rw [Nat.cast_sub hpos.le]
      norm_num
    rw [← hc, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero]
  have hodd : (2 : ℚ) ^ (2 * n) - 1 ≠ 0 := by
    have ht : (1 : ℚ) < 2 ^ (2 * n) := by exact_mod_cast hpos
    exact sub_ne_zero.mpr ht.ne'
  have hb : bernoulli (2 * n) ≠ 0 := by
    intro h
    have hv := bernoulli_even_valuation n hn
    rw [h] at hv
    norm_num at hv
  unfold bernoulliTerm
  rw [padicValRat.div (mul_ne_zero (mul_ne_zero (by positivity) hodd) hb)
    (by exact_mod_cast hn.ne'), padicValRat.mul (mul_ne_zero (by positivity) hodd) hb,
    padicValRat.mul (by positivity) hodd, hvodd, bernoulli_even_valuation n hn]
  simp [v_two, sub_eq_add_neg]

private theorem valuation_separated (n : ℕ) (hn : 4 ≤ n) :
    padicValRat 2 (bernoulliTerm n) < padicValRat 2 (factorialTerm n) := by
  rw [v_bernoulliTerm n (by omega), v_factorialTerm]
  have hfac : padicValNat 2 (n - 1)! =
      padicValNat 2 ((n - 1) / 2)! + (n - 1) / 2 := by
    rw [← padicValNat_mul_div_factorial (p := 2) (n - 1), padicValNat_factorial_mul]
  by_cases h4 : n = 4
  · subst n
    have hfour : 2 ≤ padicValNat 2 4 :=
      (padicValNat_dvd_iff_le (by decide : (4 : ℕ) ≠ 0)).mp (by decide)
    norm_num at hfac ⊢
    omega
  · have hhalf : 2 ≤ (n - 1) / 2 := by omega
    have hd : 2 ^ 1 ∣ ((n - 1) / 2)! :=
      (by decide : 2 ^ 1 ∣ 2!).trans (Nat.factorial_dvd_factorial hhalf)
    have hv : 1 ≤ padicValNat 2 ((n - 1) / 2)! :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hd
    omega

/-- The two summands have different valuations, so no cancellation is possible. -/
theorem leadingCandidate_nonzero_and_valuation (n : ℕ) (hn : 4 ≤ n) :
    leadingCandidate n ≠ 0 ∧
      padicValRat 2 (leadingCandidate n) = (3 : ℤ) * n - 4 - padicValNat 2 n := by
  have hb : bernoulliTerm n ≠ 0 := by
    intro h
    have hv := v_bernoulliTerm n (by omega)
    rw [h, padicValRat.zero] at hv
    have hd := padicValNat_add_le_self (p := 2) (by omega : 2 < n)
    omega
  have h := add_of_lower_valuation (neg_ne_zero.mpr hb)
    (by simpa using valuation_separated n hn)
  rw [padicValRat.neg, v_bernoulliTerm n (by omega), add_comm] at h
  unfold leadingCandidate
  rw [sub_eq_add_neg]
  exact ⟨h.1, h.2.trans (by omega)⟩

/-- An integer with this coefficient formula is divisible by 64. -/
theorem leadingInteger_dvd (n : ℕ) (hn : 4 ≤ n) (c : ℤ)
    (hc : (c : ℚ) = leadingCandidate n) : (64 : ℤ) ∣ c := by
  have hv := (leadingCandidate_nonzero_and_valuation n hn).2
  rw [← hc, padicValRat.of_int] at hv
  have hbound := padicValNat_add_le_self (p := 2) (by omega : 2 < n)
  have hval : 6 ≤ padicValInt 2 c := by omega
  change (2 : ℤ) ^ 6 ∣ c
  exact (padicValInt_dvd_iff 6 c).mpr (Or.inr hval)

end SignPolynomialDegree

#print axioms SignPolynomialDegree.bernoulli_even_valuation
#print axioms SignPolynomialDegree.leadingCandidate_nonzero_and_valuation
#print axioms SignPolynomialDegree.leadingInteger_dvd
