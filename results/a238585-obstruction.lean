import FormalConjectures.OEIS.«238585»
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Partial results for OEIS A238585

The stated zeros follow by a finite calculation. Primes in the progression
one modulo the product of any fixed set of candidate prime values give
arbitrarily large indices at which those candidates are all composite.
-/

open Finset
open scoped BigOperators

namespace A238585FiniteWitnesses

set_option maxRecDepth 4000 in
private theorem a_six : OeisA238585.a 6 = 0 := by
  have hIco : Ico 1 6 = {1, 2, 3, 4, 5} := by decide
  simp only [OeisA238585.a, hIco, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Nat.reduceSub, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, Nat.nth_prime_five_eq_thirteen]
  decide

/-- The zero cases asserted in A238585. -/
theorem zero_of_dvd_six (n : ℕ) (hn : 0 < n) (hdiv : n ∣ 6) :
    OeisA238585.a n = 0 := by
  have hn6 := Nat.le_of_dvd (by decide : 0 < 6) hdiv
  interval_cases n <;>
    norm_num [OeisA238585.a_1, OeisA238585.a_2, OeisA238585.a_3, a_six] at *

/-- No fixed finite range of indices can supply a prime witness for every large
index in A238585. This conclusion takes no position on the conjectured
existence of a witness from the full range below the index being tested. -/
theorem no_bounded_witnesses (bound start : ℕ) :
    ∃ n : ℕ, start < n ∧
      ∀ p : ℕ, p ≤ bound →
        ¬ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 +
                     (Nat.nth Nat.Prime (n - 1) - 1) ^ 2) := by
  let M := ∏ p ∈ Finset.range (bound + 1), Nat.nth Nat.Prime (p - 1)
  have hp (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hm : M ≠ 0 := by
    unfold M
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hp (i-1)).ne_zero)
  obtain ⟨q, hq, hgt, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (Nat.nth Nat.Prime start) hm
  let k := Nat.count Nat.Prime q
  have hk : Nat.nth Nat.Prime k = q := Nat.nth_count hq
  have hstart : start < k :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (hk ▸ hgt)
  have hM : M ∣ q - 1 := hmod.symm.dvd'
  refine ⟨k+1, by omega, ?_⟩
  intro p hpb hprime
  rw [Nat.add_sub_cancel, hk] at hprime
  let r := Nat.nth Nat.Prime (p - 1)
  have hr : r.Prime := hp _
  have hrdvd : r ∣ M :=
    Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime (i - 1))
      (Finset.mem_range.mpr (by omega : p < bound+1))
  have hrdvd' : r ∣ q - 1 := hrdvd.trans hM
  have hdiv : r ∣ r^2 + (q-1)^2 := by
    rw [pow_two, pow_two]
    exact dvd_add (dvd_mul_right r r) (dvd_mul_of_dvd_left hrdvd' (q-1))
  change Nat.Prime (r^2 + (q-1)^2) at hprime
  have heq := (Nat.dvd_prime_two_le hprime hr.two_le).mp hdiv
  have hsq : r < r^2 := by nlinarith [hr.two_le]
  omega

end A238585FiniteWitnesses
