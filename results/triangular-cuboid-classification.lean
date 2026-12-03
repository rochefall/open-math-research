import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic

/-!
# Triangular volumes of nearly cubic boxes

Source: https://math.stackexchange.com/questions/5134959

The first two residue classes use published integral-point results, passed as
explicit hypotheses. The third residue class and the final classification are
proved here.
-/

namespace TriangularCuboids

/-- The three factors are `⌈n/3⌉`, `⌈(n+1)/3⌉`, and `⌈(n+2)/3⌉`. -/
def volume (n : ℕ) : ℕ := ((n + 2) / 3) * ((n + 3) / 3) * ((n + 4) / 3)

def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

private theorem twice_triangular (k : ℕ) : 2 * triangular k = k * (k + 1) := by
  have hdvd : 2 ∣ k * (k + 1) := by
    by_cases heven : 2 ∣ k
    · exact heven.trans (dvd_mul_right k (k + 1))
    · have hnext : 2 ∣ k + 1 := by omega
      exact hnext.trans (dvd_mul_left (k + 1) k)
  obtain ⟨m, hm⟩ := hdvd
  unfold triangular
  rw [hm]
  omega

private theorem volume_first (t : ℕ) : volume (3 * t + 1) = (t + 1) ^ 3 := by
  unfold volume
  rw [show (3 * t + 1 + 2) / 3 = t + 1 by omega,
      show (3 * t + 1 + 3) / 3 = t + 1 by omega,
      show (3 * t + 1 + 4) / 3 = t + 1 by omega]
  ring

private theorem volume_second (t : ℕ) : volume (3 * t + 2) = (t + 1) ^ 2 * (t + 2) := by
  unfold volume
  rw [show (3 * t + 2 + 2) / 3 = t + 1 by omega,
      show (3 * t + 2 + 3) / 3 = t + 1 by omega,
      show (3 * t + 2 + 4) / 3 = t + 2 by omega]
  ring

private theorem volume_third (t : ℕ) : volume (3 * t + 3) = (t + 1) * (t + 2) ^ 2 := by
  unfold volume
  rw [show (3 * t + 3 + 2) / 3 = t + 1 by omega,
      show (3 * t + 3 + 3) / 3 = t + 2 by omega,
      show (3 * t + 3 + 4) / 3 = t + 2 by omega]
  ring

private theorem third_curve_has_no_solution {x y : ℕ} (hx : 3 ≤ x)
    (h : y ^ 2 + x = x ^ 3 + x ^ 2) : False := by
  let b := x ^ 2 + x - 1
  have hb : b + 1 = x * (x + 1) := by
    have hpred : b + 1 = x ^ 2 + x := by dsimp [b]; omega
    rw [hpred]
    ring
  have hgcd : IsUnit (gcd b x) := by
    have hleft : gcd b x ∣ b := gcd_dvd_left _ _
    have hright : gcd b x ∣ x := gcd_dvd_right _ _
    have hsum : gcd b x ∣ b + 1 := hb ▸ hright.trans (dvd_mul_right x (x + 1))
    exact isUnit_of_dvd_one ((Nat.dvd_add_iff_right hleft).mpr hsum)
  have hmul : b * x = y ^ 2 := by
    have hmuladd : (b + 1) * x = b * x + x := by ring
    rw [hb] at hmuladd
    zify at hmuladd h ⊢
    linear_combination -h - hmuladd
  obtain ⟨z, hz⟩ := exists_eq_pow_of_mul_eq_pow hgcd hmul
  have hlo : x ^ 2 < b := by dsimp [b]; omega
  have hhi : b < (x + 1) ^ 2 := by
    have hsq : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
    rw [hsq]
    dsimp [b]
    omega
  by_cases hzx : z ≤ x
  · exact (not_le_of_gt hlo) (hz ▸ Nat.pow_le_pow_left hzx 2)
  · have hxz : x + 1 ≤ z := by omega
    exact (not_le_of_gt hhi) (hz ▸ Nat.pow_le_pow_left hxz 2)

/-- `cube_points` follows from LMFDB 36.a4, whose integral x-coordinates are
`-1, 0, 2`. `mixed_points` follows from LMFDB 236.a1, whose integral x-coordinates
are `-1, 1, 2, 7`. Each premise uses only the x-coordinates in the specified range.

https://www.lmfdb.org/EllipticCurve/Q/36/a/4
https://www.lmfdb.org/EllipticCurve/Q/236/a/1
-/
theorem classify
    (cube_points : ∀ x y : ℕ, 2 ≤ x → y ^ 2 = x ^ 3 + 1 → x = 2)
    (mixed_points : ∀ x y : ℕ, 3 ≤ x → y ^ 2 + x ^ 2 + x = x ^ 3 + 2 → x = 7)
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    volume n = triangular k ↔ (n = 1 ∧ k = 1) ∨ (n = 8 ∧ k = 8) := by
  constructor
  · intro h
    have hprod : 2 * volume n = k * (k + 1) := by rw [h, twice_triangular]
    let t := (n - 1) / 3
    have hresidue : n = 3 * t + 1 ∨ n = 3 * t + 2 ∨ n = 3 * t + 3 := by
      dsimp [t]
      omega
    rcases hresidue with hfirst | hsecond | hthird
    · rw [hfirst, volume_first] at hprod
      have hcurve : (2 * k + 1) ^ 2 = (2 * (t + 1)) ^ 3 + 1 := by
        zify at hprod ⊢
        linear_combination -4 * hprod
      have ht := cube_points _ _ (by omega) hcurve
      have hkcurve : (2 * k + 1) ^ 2 = 3 ^ 2 := by
        rw [ht] at hcurve
        exact hcurve
      have hkvalue : k = 1 := by nlinarith
      exact Or.inl ⟨by omega, hkvalue⟩
    · rw [hsecond, volume_second] at hprod
      have hcurve : (2 * k + 1) ^ 2 + (2 * (t + 1) + 1) ^ 2 + (2 * (t + 1) + 1) =
          (2 * (t + 1) + 1) ^ 3 + 2 := by
        zify at hprod ⊢
        linear_combination -4 * hprod
      have ht := mixed_points _ _ (by omega) hcurve
      have hkcurve : (2 * k + 1) ^ 2 + 7 ^ 2 + 7 = 7 ^ 3 + 2 := by
        simpa only [ht] using hcurve
      have hkvalue : k = 8 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbound := Nat.pow_le_pow_left (show 2 * k + 1 ≤ 15 by omega) 2
          omega
        · have hbound := Nat.pow_le_pow_left (show 19 ≤ 2 * k + 1 by omega) 2
          omega
      exact Or.inr ⟨by omega, hkvalue⟩
    · rw [hthird, volume_third] at hprod
      have hcurve : (2 * k + 1) ^ 2 + (2 * (t + 1) + 1) =
          (2 * (t + 1) + 1) ^ 3 + (2 * (t + 1) + 1) ^ 2 := by
        zify at hprod ⊢
        linear_combination -4 * hprod
      exact (third_curve_has_no_solution (by omega) hcurve).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

#print axioms classify

end TriangularCuboids
