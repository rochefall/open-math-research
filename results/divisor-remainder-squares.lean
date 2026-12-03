import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Square sums of remainders over divisors

Source: https://math.stackexchange.com/questions/5152147
The prime-divisor case is due to lulu in comment 11127632.
-/

namespace DivisorRemainderSquares

/-- The sum of `x % d` over the positive divisors `d` of `y`. -/
def remainderSum (x y : ℕ) : ℕ := ∑ d ∈ y.divisors, x % d

def HasWitness (x : ℕ) : Prop :=
  ∃ y k : ℕ, 0 < y ∧ y < x ∧ 2 ≤ k ∧ remainderSum x y = k ^ 2

def exceptions : Finset ℕ := {2, 3, 4, 5, 6, 13}

private theorem remainderSum_mod (x y : ℕ) : remainderSum (x % y) y = remainderSum x y := by
  unfold remainderSum
  exact Finset.sum_congr rfl fun d hd => Nat.mod_mod_of_dvd x (Nat.dvd_of_mem_divisors hd)

private theorem mod_eq_four {x y : ℕ} (hx : 4 ≤ x) (hy : 4 < y)
    (hd : y ∣ x - 4) : x % y = 4 := by
  calc
    x % y = ((x - 4) + 4) % y := by rw [Nat.sub_add_cancel hx]
    _ = 4 := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add,
        Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy]

private theorem remaining_divides_36 {n : ℕ}
    (hprime : ¬ ∃ p : ℕ, p.Prime ∧ 4 < p ∧ p ∣ n)
    (h8 : ¬ 8 ∣ n) (h27 : ¬ 27 ∣ n) : n ∣ 36 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd 36 n).2
  intro p k hp hpow
  by_cases hk : k = 0
  · simp [hk]
  have hpd : p ∣ n := (dvd_pow_self p hk).trans hpow
  have hp4 : p ≤ 4 := by
    by_contra! h
    exact hprime ⟨p, hp, h, hpd⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp23 : p = 2 ∨ p = 3 := by
    have hpne : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    omega
  rcases hp23 with rfl | rfl
  · have hkle : k ≤ 2 := by
      by_contra! h
      exact h8 ((pow_dvd_pow 2 (show 3 ≤ k by omega)).trans hpow)
    exact (pow_dvd_pow 2 hkle).trans (by decide : 2 ^ 2 ∣ 36)
  · have hkle : k ≤ 2 := by
      by_contra! h
      exact h27 ((pow_dvd_pow 3 (show 3 ≤ k by omega)).trans hpow)
    exact (pow_dvd_pow 3 hkle).trans (by decide : 3 ^ 2 ∣ 36)

/-- Every `x > 13` admits a witness with square sum `4` or `9`. -/
theorem witness_of_large (x : ℕ) (hx : 13 < x) :
    ∃ y : ℕ, 0 < y ∧ y < x ∧ (remainderSum x y = 4 ∨ remainderSum x y = 9) := by
  have hx4 : 4 ≤ x := by omega
  have hpos : 0 < x - 4 := by omega
  by_cases hp : ∃ p : ℕ, p.Prime ∧ 4 < p ∧ p ∣ x - 4
  · obtain ⟨p, hp, hp4, hpd⟩ := hp
    have hp_le : p ≤ x - 4 := Nat.le_of_dvd hpos hpd
    refine ⟨p, hp.pos, by omega, Or.inl ?_⟩
    simp [remainderSum, hp.divisors, hp.ne_one.symm, mod_eq_four hx4 hp4 hpd, Nat.mod_one]
  by_cases h8 : 8 ∣ x - 4
  · refine ⟨8, by decide, by omega, Or.inl ?_⟩
    rw [← remainderSum_mod, mod_eq_four hx4 (by decide) h8]
    decide
  by_cases h27 : 27 ∣ x - 4
  · have hle : 27 ≤ x - 4 := Nat.le_of_dvd hpos h27
    refine ⟨27, by decide, by omega, Or.inr ?_⟩
    rw [← remainderSum_mod, mod_eq_four hx4 (by decide) h27]
    decide
  have hdvd := remaining_divides_36 hp h8 h27
  have hmem : x - 4 ∈ (36 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  rw [show (36 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hcases : x = 16 ∨ x = 22 ∨ x = 40 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨12, by decide, by decide, Or.inr (by decide)⟩
  · exact ⟨10, by decide, by decide, Or.inl (by decide)⟩
  · exact ⟨12, by decide, by decide, Or.inr (by decide)⟩

private theorem exception_sums {x y : ℕ} (hx : x ∈ exceptions) (hy : y < x) :
    remainderSum x y < 9 ∧ remainderSum x y ≠ 4 := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases y <;> decide

/-- The six original exceptions are exhaustive for `x ≥ 2`. -/
theorem classify (x : ℕ) (hx : 2 ≤ x) : HasWitness x ↔ x ∉ exceptions := by
  constructor
  · rintro ⟨y, k, _, hy, hk, hsum⟩ he
    obtain ⟨hlt, hne⟩ := exception_sums he hy
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact hne hsum
    · have hpow := Nat.pow_le_pow_left (show 3 ≤ k by omega) 2
      omega
  · intro he
    by_cases hlarge : 13 < x
    · obtain ⟨y, hy, hyx, hs | hs⟩ := witness_of_large x hlarge
      · exact ⟨y, 2, hy, hyx, by decide, hs⟩
      · exact ⟨y, 3, hy, hyx, by decide, hs⟩
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at he
    have hcases : x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨6, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨5, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨8, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨4, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨8, 2, by decide, by decide, by decide, by decide⟩

#print axioms witness_of_large
#print axioms classify

end DivisorRemainderSquares
