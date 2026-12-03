import Mathlib

/-!
# Vanishing linear combination of cubed arctangents

Source: https://mathoverflow.net/questions/487403
Credit: @rochefall
-/

open scoped BigOperators

namespace OMA.S_mo_487403

theorem main :
    ∃ (s : Finset ℕ) (a : ℕ → ℤ),
      s.Nonempty ∧
      (∀ n ∈ s, 0 < n ∧ a n ≠ 0) ∧
      (∑ n ∈ s, (a n : ℝ) * (Real.arctan (n : ℝ)) ^ 3) = 0 := by
  sorry

end OMA.S_mo_487403
