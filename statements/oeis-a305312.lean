import Mathlib

/-!
# Frobenius's uniqueness conjecture for Markoff triples

Source: https://oeis.org/A305312
Credit: @rochefall

The conjecture concerns positive Markoff triples in nondecreasing order.
-/

namespace OMA.S_oeis_a305312

/-- A positive Markoff triple in nondecreasing order. -/
def IsSortedMarkoffTriple (x y m : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m

theorem main :
    ∀ m x₁ y₁ x₂ y₂ : ℕ,
      IsSortedMarkoffTriple x₁ y₁ m → IsSortedMarkoffTriple x₂ y₂ m →
      x₁ = x₂ ∧ y₁ = y₂ := by
  sorry

end OMA.S_oeis_a305312
