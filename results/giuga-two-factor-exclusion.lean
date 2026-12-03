import Mathlib

/-!
# A two-factor exclusion for the even Giuga search

A branch with numerator deficit `D`, prefix product `P`, and remaining primes
`x ≤ y` can only close if `D * (x * y) + 1 = P * (x + y)`. The product of the
remaining primes must satisfy the residue bound certified below.
-/

namespace GiugaPrefixSearch

/-- A prefix modulus divides `D * (x * y) + 1` for any completing pair. -/
theorem tail_product_mod {D P x y M : ℕ} (hmod : M ∣ P)
    (hclose : D * (x*y) + 1 = P * (x+y)) : M ∣ D * (x*y) + 1 := by
  rw [hclose]
  exact dvd_mul_of_dvd_left hmod _

/-- If the least residue of the remaining product is larger than the largest
product allowed by the interval for `x`, the branch cannot complete. -/
theorem two_factor_crt_exclusion {D P L U C M x y : ℕ}
    (hclose : D * (x*y) + 1 = P * (x+y)) (hresidue : x*y ≡ C [MOD M])
    (hC : C < M) (hlo : L ≤ x) (hhi : x ≤ U) (hgap : P < D*L)
    (hcut : P*U^2 < C*(D*L-P)) : False := by
  have hCprod : C ≤ x*y := by
    have heq : (x*y) % M = C := by
      calc
        _ = C % M := hresidue
        _ = C := Nat.mod_eq_of_lt hC
    exact heq ▸ Nat.mod_le (x*y) M
  have hL : (L : ℤ) ≤ x := by exact_mod_cast hlo
  have hU : (x : ℤ) ≤ U := by exact_mod_cast hhi
  have hcloseZ : (D : ℤ)*(x*y)+1 = (P : ℤ)*(x+y) := by exact_mod_cast hclose
  have hbound : (x : ℤ)*y*((D : ℤ)*L-P) ≤ (P : ℤ)*U^2 := calc
    _ ≤ (x : ℤ)*y*((D : ℤ)*x-P) := by gcongr
    _ = (x : ℤ)*((P : ℤ)*x-1) := by linear_combination (x : ℤ)*hcloseZ
    _ ≤ (P : ℤ)*x^2 := by nlinarith [show 0 ≤ (x : ℤ) by positivity]
    _ ≤ _ := by gcongr
  have hcast : ((D*L-P : ℕ) : ℤ) = (D : ℤ)*L-P := by
    rw [Nat.cast_sub hgap.le, Nat.cast_mul]
  have hboundNat : x*y*(D*L-P) ≤ P*U^2 := by
    exact_mod_cast (show (x : ℤ)*y*((D*L-P : ℕ) : ℤ) ≤ (P : ℤ)*U^2 by
      rw [hcast]
      exact hbound)
  exact (not_lt_of_ge ((Nat.mul_le_mul_right (D*L-P) hCprod).trans hboundNat)) hcut

end GiugaPrefixSearch
