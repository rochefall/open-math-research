import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Prime divisibility and divisor gaps in two recurrences

Source: https://math.stackexchange.com/questions/5153207
-/

namespace NonlinearRecurrences

open scoped QuadraticAlgebra

/-- The source's linear recurrence. -/
def x : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | n + 2 => 6 * x (n + 1) - x n

abbrev PellAlgebra (R : Type*) [CommRing R] := QuadraticAlgebra R 2 0

private lemma omega_sq (R : Type*) [CommRing R] :
    (QuadraticAlgebra.omega : PellAlgebra R) ^ 2 = 2 := by
  simpa [pow_two, map_ofNat] using
    (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := R) (a := 2) (b := 0))

private def pellUnit (R : Type*) [CommRing R] : PellAlgebra R :=
  3 + 2 * QuadraticAlgebra.omega

private lemma pell_mul_conjugate (R : Type*) [CommRing R] :
    pellUnit R * (3 - 2 * QuadraticAlgebra.omega) = 1 := by
  unfold pellUnit
  linear_combination -4 * omega_sq R

private lemma pell_sq (R : Type*) [CommRing R] :
    pellUnit R ^ 2 = 6 * pellUnit R - 1 := by
  unfold pellUnit
  linear_combination 4 * omega_sq R

private lemma x_coeff (R : Type*) [CommRing R] (n : ℕ) : (x n : R) = (pellUnit R ^ n).im := by
  induction n using Nat.twoStepInduction with
  | zero => simp [x]
  | one => simp [x, pellUnit, QuadraticAlgebra.im_mul]
  | more n ih1 ih2 =>
    have hstep : pellUnit R ^ (n + 2) = 6 * pellUnit R ^ (n + 1) - pellUnit R ^ n := by
      rw [pow_add, pell_sq, pow_succ (pellUnit R) n]
      ring
    simp [x, hstep, ← ih1, ← ih2, QuadraticAlgebra.im_mul]

/-- Every odd prime divides (x_{p-1}x_{p+1}). -/
theorem prime_dvd_x_product (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ) ∣ x (p - 1) * x (p + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (PellAlgebra (ZMod p)) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim hp.ne_one hp2
  let t : ZMod p := (2 : ZMod p) ^ j
  have ht : t ^ 2 = 1 := by
    dsimp [t]
    rw [← pow_mul, show j * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one htwo
  let w : PellAlgebra (ZMod p) := QuadraticAlgebra.omega
  have hw : w ^ p = algebraMap (ZMod p) (PellAlgebra (ZMod p)) t * w := by
    calc
      w ^ p = (w ^ 2) ^ j * w := by
        rw [← pow_mul, ← pow_succ, show 2 * j + 1 = p by omega]
      _ = _ := by
        change ((QuadraticAlgebra.omega : PellAlgebra (ZMod p)) ^ 2) ^ j * w = _
        rw [omega_sq, show t = 2 ^ j by rfl, map_pow, map_ofNat]
  have h2p : (2 : PellAlgebra (ZMod p)) ^ p = 2 := by
    simpa only [map_pow, map_ofNat] using
      congrArg (algebraMap (ZMod p) (PellAlgebra (ZMod p))) (ZMod.pow_card (2 : ZMod p))
  have h3p : (3 : PellAlgebra (ZMod p)) ^ p = 3 := by
    simpa only [map_pow, map_ofNat] using
      congrArg (algebraMap (ZMod p) (PellAlgebra (ZMod p))) (ZMod.pow_card (3 : ZMod p))
  let u := pellUnit (ZMod p)
  let v := 3 - 2 * w
  have huv : u * v = 1 := pell_mul_conjugate (ZMod p)
  have hu : u ^ p = 3 + 2 * (algebraMap (ZMod p) (PellAlgebra (ZMod p)) t * w) := by
    change (3 + 2 * w) ^ p = _
    rw [add_pow_char, mul_pow, h3p, h2p, hw]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  rw [Int.cast_mul, x_coeff, x_coeff]
  change (u ^ (p - 1)).im * (u ^ (p + 1)).im = 0
  rcases sq_eq_one_iff.mp ht with he | he
  · have hup : u ^ p = u := by simpa [he, u, pellUnit, w] using hu
    have hp' : p - 1 + 1 = p := by have := hp.two_le; omega
    have hprev : u ^ (p - 1) = 1 := by
      calc
        u ^ (p - 1) = u ^ (p - 1) * (u * v) := by rw [huv, mul_one]
        _ = u ^ p * v := by rw [← mul_assoc, ← pow_succ, hp']
        _ = 1 := by rw [hup, huv]
    simp [hprev]
  · have hup : u ^ p = v := by simpa [he, v, sub_eq_add_neg] using hu
    have hnext : u ^ (p + 1) = 1 := by rw [pow_succ, hup, mul_comm, huv]
    simp [hnext]

/-- The source sequence extended to index zero by its defining recurrence. -/
def y : ℕ → ℕ
  | 0 => 3
  | n + 1 => 2 * y n ^ 2 - 1

lemma y_one : y 1 = 17 := rfl

lemma y_ge_three (n : ℕ) : 3 ≤ y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [y]
    have hsq : 3 ^ 2 ≤ y n ^ 2 := Nat.pow_le_pow_left ih _
    omega

lemma y_odd (n : ℕ) : y n % 2 = 1 := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [y]
    have hsq : 3 ^ 2 ≤ y n ^ 2 := Nat.pow_le_pow_left (y_ge_three n) _
    omega

lemma y_mono : Monotone y := by
  apply monotone_nat_of_le_succ
  intro n
  have hy := y_ge_three n
  simp only [y]
  apply Nat.le_sub_of_add_le
  nlinarith

lemma y_cast_succ {R : Type*} [CommRing R] (n : ℕ) :
    (y (n + 1) : R) = 2 * (y n : R) ^ 2 - 1 := by
  have hsq : 3 ^ 2 ≤ y n ^ 2 := Nat.pow_le_pow_left (y_ge_three n) _
  simp only [y, Nat.cast_sub (show 1 ≤ 2 * y n ^ 2 by omega), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

lemma power_sum {R : Type*} [CommRing R] {u v : R} (hsum : u + v = 6) (hprod : u * v = 1)
    (n : ℕ) : u ^ (2 ^ n) + v ^ (2 ^ n) = 2 * (y n : R) := by
  induction n with
  | zero =>
    simpa [y, show (2 : R) * 3 = 6 by norm_num] using hsum
  | succ n ih =>
    calc
      u ^ (2 ^ (n + 1)) + v ^ (2 ^ (n + 1)) =
          (u ^ (2 ^ n) + v ^ (2 ^ n)) ^ 2 - 2 * (u * v) ^ (2 ^ n) := by
        simp only [pow_succ (2 : ℕ) n, pow_mul, mul_pow]
        ring
      _ = 2 * (y (n + 1) : R) := by
        rw [ih, hprod, one_pow, y_cast_succ]
        ring

/-- Every prime divisor of $y_n$, for $n \ge 1$, is one modulo $2^{n+3}$. -/
theorem prime_sub_one_dvd (n p : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hd : p ∣ y n) :
    2 ^ (n + 3) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    simp [Nat.dvd_iff_mod_eq_zero, y_odd] at hd
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro ht
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast ht)
    exact ((Nat.dvd_prime Nat.prime_two).mp hd2).elim hp.ne_one hp2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hzero : (y (k + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let t : ZMod p := 2 * (y k : ZMod p)
  have ht : t ^ 2 = 2 := by
    rw [y_cast_succ] at hzero
    dsimp [t]
    linear_combination 2 * hzero
  let u : ZMod p := 3 + 2 * t
  let v : ZMod p := 3 - 2 * t
  let w : ZMod p := 1 + t
  have hwu : w ^ 2 = u := by
    dsimp [w, u]
    linear_combination ht
  have hsum : u + v = 6 := by dsimp [u, v]; ring
  have hprod : u * v = 1 := by
    dsimp [u, v]
    linear_combination -4 * ht
  have hw : w ≠ 0 := by
    intro he
    rw [← hwu, he, zero_pow (by decide), zero_mul] at hprod
    exact zero_ne_one hprod
  have hz : u ^ (2 ^ (k + 1)) + v ^ (2 ^ (k + 1)) = 0 := by
    rw [power_sum hsum hprod, hzero, mul_zero]
  have hunit : u ^ (2 ^ (k + 1)) * v ^ (2 ^ (k + 1)) = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hminusU : u ^ (2 ^ ((k + 1) + 1)) = -1 := by
    rw [pow_succ (2 : ℕ), pow_mul]
    linear_combination u ^ (2 ^ (k + 1)) * hz - hunit
  have hminus : w ^ (2 ^ (k + 1 + 3 - 1)) = -1 := by
    have he : k + 1 + 3 - 1 = ((k + 1) + 1) + 1 := by omega
    rw [he, pow_succ' (2 : ℕ), pow_mul, hwu, hminusU]
  have hindex : (k + 1 + 3 - 1) + 1 = k + 1 + 3 := by omega
  have hpow : w ^ (2 ^ (k + 1 + 3)) = 1 := by
    conv_lhs => rw [← hindex, pow_succ (2 : ℕ), pow_mul, hminus]
    ring
  have hne : w ^ (2 ^ (k + 1 + 3 - 1)) ≠ 1 := by
    rw [hminus]
    intro he
    apply htwo
    linear_combination -he
  have hord := orderOf_eq_prime_pow (p := 2) (n := k + 1 + 3 - 1) (x := w)
    hne (by rw [hindex]; exact hpow)
  rw [hindex] at hord
  simpa only [hord] using ZMod.orderOf_dvd_card_sub_one hw

lemma divisor_modEq_one (n : ℕ) (hn : 1 ≤ n) (d : ℕ) (hd : d ∣ y n) :
    d ≡ 1 [MOD 2 ^ (n + 3)] := by
  induction d using Nat.recOnMul with
  | zero =>
    have hy := y_ge_three n
    simp only [zero_dvd_iff] at hd
    omega
  | one => exact Nat.ModEq.refl 1
  | prime p hp =>
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).2 (prime_sub_one_dvd n p hp hn hd) |>.symm
  | mul a b ha hb =>
    have hda : a ∣ y n := (dvd_mul_right a b).trans hd
    have hdb : b ∣ y n := (dvd_mul_left b a).trans hd
    simpa using (ha hda).mul (hb hdb)

theorem gap_dvd (c d n : ℕ) (hn : 1 ≤ n) (h : c * (c + d) ∣ y n) :
    2 ^ (n + 3) ∣ d := by
  have hc := divisor_modEq_one n hn c ((dvd_mul_right c (c + d)).trans h)
  have hcd := divisor_modEq_one n hn (c + d) ((dvd_mul_left (c + d) c).trans h)
  simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right c d)).1 (hc.trans hcd.symm)

/-- The original finiteness statement, with the two prescribed shifts. -/
theorem finitely_many_pairs (a b : ℕ) (hab : a + 2 < b) :
    Set.Finite {cn : ℕ × ℕ | 0 < cn.1 ∧ 1 ≤ cn.2 ∧
      (cn.1 + a) * (cn.1 + b) ∣ y cn.2} := by
  refine ((Set.finite_le_nat (y (b - a))).prod (Set.finite_le_nat (b - a))).subset ?_
  rintro ⟨c, n⟩ ⟨hc, hn, h⟩
  have hadd : c + a + (b - a) = c + b := by omega
  have hgap := gap_dvd (c + a) (b - a) n hn (by simpa only [hadd] using h)
  have hbound := Nat.le_of_dvd (by omega : 0 < b - a) hgap
  have hnle : n ≤ b - a := (show n ≤ n + 3 by omega).trans
    (Nat.lt_two_pow_self.le.trans hbound)
  have hle : (c + a) * (c + b) ≤ y n := Nat.le_of_dvd (by have := y_ge_three n; omega) h
  have hc' : c ≤ (c + a) * (c + b) := by nlinarith
  exact ⟨hc'.trans (hle.trans (y_mono hnle)), hnle⟩

#print axioms prime_sub_one_dvd
#print axioms gap_dvd
#print axioms finitely_many_pairs
#print axioms prime_dvd_x_product

end NonlinearRecurrences
