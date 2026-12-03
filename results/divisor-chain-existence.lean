import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Existence of the infinite divisor-count chain

OEIS A259934 credits V. S. Guba (2015) with existence. The proof here is a
Lean formalization of the finite-branching argument. For each positive input
the number of divisors is subtracted, so positivity on the path matters.
-/

namespace DivisorCountChain

open Set Function Finset

/-- The parent of `n` in the tree of A259934. -/
def parent (n : ℕ) : ℕ := n - n.divisors.card

private theorem parent_lt {n : ℕ} (hn : 0 < n) : parent n < n := by
  have hmem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt hn)
  have hcard := Finset.card_pos.mpr (show n.divisors.Nonempty from ⟨1, hmem⟩)
  unfold parent
  omega

private theorem divisor_count_bound {n : ℕ} (hn : 0 < n) :
    n.divisors.card ≤ n / 2 + 1 := by
  have hsubset : n.divisors ⊆ insert n (Finset.Icc 1 (n / 2)) := by
    intro d hd
    by_cases he : d = n
    · simp [he]
    have hproper := Nat.mem_properDivisors.mpr
      ⟨(Nat.mem_divisors.mp hd).1, lt_of_le_of_ne (Nat.divisor_le hd) he⟩
    obtain ⟨q, hq, eq⟩ := (Nat.mem_properDivisors_iff_exists (Nat.ne_of_gt hn)).mp hproper
    have hmul : d * 2 ≤ d * q := Nat.mul_le_mul_left d (by omega)
    exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_properDivisors hproper, by omega⟩)
  have hcard := Finset.card_le_card hsubset
  have hnot : n ∉ Finset.Icc 1 (n / 2) := by
    simp only [Finset.mem_Icc]
    omega
  rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc] at hcard
  omega

private theorem children_finite (a : ℕ) : {b : ℕ | a < b ∧ parent b = a}.Finite := by
  refine (Set.finite_Iic (2 * (a + 1))).subset ?_
  intro b hb
  change a < b ∧ parent b = a at hb
  have hbound := divisor_count_bound (lt_of_le_of_lt (Nat.zero_le a) hb.1)
  have heq := hb.2
  change b - b.divisors.card = a at heq
  change b ≤ 2 * (a + 1)
  omega

/-- The vertices whose parent iterates reach `a`. -/
private def descendants (a : ℕ) : Set ℕ := {x | ∃ k : ℕ, (parent^[k]) x = a}

private theorem descendants_zero : descendants 0 = Set.univ := by
  ext x
  simp only [descendants, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · exact ⟨0, hx⟩
    obtain ⟨k, hk⟩ := ih (parent x) (parent_lt (Nat.pos_of_ne_zero hx))
    exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem descendants_decompose (a : ℕ) :
    descendants a ⊆ insert a (⋃ b ∈ {b : ℕ | a < b ∧ parent b = a}, descendants b) := by
  intro x hx
  obtain ⟨k, hk⟩ := hx
  induction k with
  | zero => exact Set.mem_insert_iff.mpr (Or.inl hk)
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hk
    by_cases he : (parent^[k]) x = a
    · exact ih he
    have hpos : 0 < (parent^[k]) x := by
      by_contra h
      have hz : (parent^[k]) x = 0 := by omega
      have ha : a = 0 := by simpa [hz, parent] using hk.symm
      exact he (hz.trans ha.symm)
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_iUnion₂.mpr
      ⟨(parent^[k]) x, ⟨hk ▸ parent_lt hpos, hk⟩, ⟨k, rfl⟩⟩))

private theorem infinite_child (a : ℕ) (ha : (descendants a).Infinite) :
    ∃ b, a < b ∧ parent b = a ∧ (descendants b).Infinite := by
  by_contra h
  have hfin := (children_finite a).biUnion (t := descendants) (by
    intro b hb
    by_contra hi
    exact h ⟨b, hb.1, hb.2, hi⟩)
  exact ha ((hfin.insert a).subset (descendants_decompose a))

/-- There is a strictly increasing infinite path from zero in the tree of A259934. -/
theorem exists_chain : ∃ a : ℕ → ℕ, a 0 = 0 ∧ StrictMono a ∧
    ∀ k : ℕ, parent (a (k + 1)) = a k := by
  have hzero : (descendants 0).Infinite := by
    rw [descendants_zero]
    exact Set.infinite_univ
  let next (a : {a : ℕ // (descendants a).Infinite}) : {a : ℕ // (descendants a).Infinite} :=
    ⟨Classical.choose (infinite_child a.1 a.2),
      (Classical.choose_spec (infinite_child a.1 a.2)).2.2⟩
  let path : ℕ → {a : ℕ // (descendants a).Infinite} := Nat.rec ⟨0, hzero⟩ fun _ a => next a
  refine ⟨fun k => (path k).1, rfl, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro k
    exact (Classical.choose_spec (infinite_child (path k).1 (path k).2)).1
  · intro k
    exact (Classical.choose_spec (infinite_child (path k).1 (path k).2)).2.1

end DivisorCountChain
