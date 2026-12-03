import Mathlib

/-!
The rank-three computation for MathOverflow 516393.
The quantum Schubert polynomials are the six entries of Fomin–Gelfand–Postnikov,
"Quantum Schubert Polynomials", Figure 1 and Section 14.
-/

namespace QuantumSchubertCauchy

/-- The indices of the six permutations are in the order 123, 213, 132, 231, 312, 321. -/
def oneLine (w : Fin 6) : Fin 3 → Fin 3 :=
  (![![0, 1, 2], ![1, 0, 2], ![0, 2, 1], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] :
    Fin 6 → Fin 3 → Fin 3) w

def leftComplement (w : Fin 6) : Fin 6 := ![5, 3, 4, 1, 2, 0] w

def rightComplement (w : Fin 6) : Fin 6 := ![5, 4, 3, 2, 1, 0] w

theorem leftComplement_comp (w : Fin 6) (i : Fin 3) :
    oneLine (leftComplement w) i = oneLine 5 (oneLine w i) := by
  revert w i
  decide

theorem rightComplement_comp (w : Fin 6) (i : Fin 3) :
    oneLine (rightComplement w) i = oneLine w (oneLine 5 i) := by
  revert w i
  decide

/-- The rank-three table only uses the quantum parameter q₁. -/
def schubert {R : Type*} [CommRing R] (x₁ x₂ q : R) (w : Fin 6) : R :=
  ![1, x₁, x₁ + x₂, x₁ * x₂ + q, x₁ ^ 2 - q, x₁ * (x₁ * x₂ + q)] w

def classicalProduct {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ : R) : R :=
  (x₁ + y₁) * (x₁ + y₂) * (x₂ + y₁)

def numerator {R : Type*} [CommRing R] (complement : Fin 6 → Fin 6)
    (x₁ x₂ y₁ y₂ q r : R) : R :=
  ∑ w : Fin 6, schubert x₁ x₂ q w * schubert y₁ y₂ r (complement w)

theorem left_numerator {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ q r : R) :
    numerator leftComplement x₁ x₂ y₁ y₂ q r =
      classicalProduct x₁ x₂ y₁ y₂ +
        (x₁ ^ 2 * y₂ + x₂ * y₁ ^ 2 - x₁ * x₂ * y₂ - x₂ * y₁ * y₂) +
        q * (x₁ - y₂) + r * (y₁ - x₂) := by
  simp [numerator, classicalProduct, schubert, leftComplement, Fin.sum_univ_succ]
  ring

theorem right_numerator {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ q r : R) :
    numerator rightComplement x₁ x₂ y₁ y₂ q r =
      classicalProduct x₁ x₂ y₁ y₂ + q * (x₁ + y₂) + r * (x₂ + y₁) := by
  simp [numerator, classicalProduct, schubert, rightComplement, Fin.sum_univ_succ]
  ring

noncomputable def correction (complement : Fin 6 → Fin 6) (x₁ x₂ y₁ y₂ q : ℝ) : ℝ :=
  numerator complement x₁ x₂ y₁ y₂ q (q⁻¹) / classicalProduct x₁ x₂ y₁ y₂

theorem left_negative_value :
    correction leftComplement (1 / 4) (1 / 2) (1 / 4) (1 / 2) 1 = -1 := by
  norm_num [correction, left_numerator, classicalProduct]

/-- In particular, no Schur expansion with nonnegative coefficients can represent this ratio. -/
theorem original_positivity_refuted :
    ¬ ∀ x₁ x₂ y₁ y₂ q : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ → 0 < q →
      0 ≤ correction leftComplement x₁ x₂ y₁ y₂ q := by
  intro h
  have h' := h (1 / 4) (1 / 2) (1 / 4) (1 / 2) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [left_negative_value] at h'
  norm_num at h'

/-- With the complement that gives the classical Cauchy product, the ratio still
cannot have an expansion in products of ordinary Schur functions. -/
theorem opposite_convention_not_symmetric :
    ¬ ∀ x₁ x₂ y₁ y₂ : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ →
      correction rightComplement x₁ x₂ y₁ y₂ 1 =
        correction rightComplement x₁ x₂ y₂ y₁ 1 := by
  intro h
  have h' := h 1 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [correction, right_numerator, classicalProduct] at h'

end QuantumSchubertCauchy

#print axioms QuantumSchubertCauchy.leftComplement_comp
#print axioms QuantumSchubertCauchy.rightComplement_comp
#print axioms QuantumSchubertCauchy.original_positivity_refuted
#print axioms QuantumSchubertCauchy.opposite_convention_not_symmetric
