import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Four-segment counterexamples to the OEIS A386251 triangle conjecture

For each integer m ≥ 92 use n = m² − 30 dimensions. The file verifies a
four-segment walk of total length 4m and rules out a three-segment walk of
length at most 4m, even if the three-step search permits nonprimitive steps.
Kolin Huang previously proved this infinite family with different rows.
The dimension-5154 example and the bounds for varying deficits are included below.
-/

namespace LatticeDiagonalWalk

open scoped BigOperators

def squareLength {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ i, (v i)^2

def Admissible {n : ℕ} (v : Fin n → ℤ) : Prop :=
  (∀ i, v i ≠ 0) ∧ ∀ d : ℕ, (∀ i, d ∣ (v i).natAbs) → d = 1

def Congruent {n : ℕ} (u v : Fin n → ℤ) : Prop :=
  ∃ p : Fin n ≃ Fin n, ∀ i, (u i).natAbs = (v (p i)).natAbs

private def heavy {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  ∑ i, if 2 ≤ (v i).natAbs then 1 else 0

private theorem heavy_eq {n : ℕ} {u v : Fin n → ℤ} (h : Congruent u v) :
    heavy u = heavy v := by
  obtain ⟨p, hp⟩ := h
  unfold heavy
  exact Fintype.sum_equiv p _ _ (fun i => by rw [hp i])

private def fixedRows (i : Fin 13) : Fin 4 → ℤ :=
  if i.val < 5 then ![2,-2,1,-1]
  else if i.val < 6 then ![-2,4,-1,-1]
  else if i.val < 8 then ![2,1,-2,-1]
  else if i.val < 10 then ![-2,-1,-1,4]
  else ![-1,-1,3,-1]

private def padding : Fin 4 → ℤ := ![1,1,-1,-1]

private def step (q : ℕ) (k : Fin 4) : Fin (13 + q) → ℤ :=
  Fin.addCases (fun i => fixedRows i k) (fun _ => padding k)

private theorem fixed_sq (k : Fin 4) : squareLength (fun i => fixedRows i k) = 43 := by
  fin_cases k <;> decide

private def heavyCounts : Fin 4 → ℕ := ![10,6,5,2]

private theorem fixed_heavy (k : Fin 4) : heavy (fun i => fixedRows i k) = heavyCounts k := by
  fin_cases k <;> decide

private theorem square_step (q : ℕ) (k : Fin 4) : squareLength (step q k) = 43 + q := by
  unfold squareLength
  rw [Fin.sum_univ_add]
  simp only [step, Fin.addCases_left, Fin.addCases_right]
  change squareLength (fun i => fixedRows i k) + ∑ _ : Fin q, (padding k)^2 = _
  rw [fixed_sq]
  have hpad : (padding k)^2 = 1 := by fin_cases k <;> decide
  simp [hpad]

private theorem heavy_step (q : ℕ) (k : Fin 4) : heavy (step q k) = heavyCounts k := by
  unfold heavy
  rw [Fin.sum_univ_add]
  simp only [step, Fin.addCases_left, Fin.addCases_right]
  change heavy (fun i => fixedRows i k) + ∑ _ : Fin q,
    (if 2 ≤ (padding k).natAbs then 1 else 0) = _
  have hpad : ¬ 2 ≤ (padding k).natAbs := by fin_cases k <;> decide
  simp [hpad, fixed_heavy]

/-- In dimension `13+q` the construction has squared length `43+q` for every step. -/
theorem four_step_certificate {q : ℕ} (hq : 0 < q) :
    ∃ v : Fin 4 → Fin (13+q) → ℤ,
      (∀ k, Admissible (v k) ∧ squareLength (v k) = 43 + q) ∧
      (∀ i, ∑ k, v k i = 0) ∧
      (∀ j k, j ≠ k → ¬ Congruent (v j) (v k)) := by
  refine ⟨step q, ?_, ?_, ?_⟩
  · intro k
    refine ⟨⟨?_, ?_⟩, square_step q k⟩
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [step, Fin.addCases_left]
        exact (by decide : ∀ (j : Fin 13) (k : Fin 4), fixedRows j k ≠ 0) j k
      · intro j
        simp only [step, Fin.addCases_right]
        exact (by decide : ∀ k : Fin 4, padding k ≠ 0) k
    · intro d hd
      have h := hd (Fin.natAdd 13 ⟨0, hq⟩)
      simp only [step, Fin.addCases_right] at h
      have ha : (padding k).natAbs = 1 := by fin_cases k <;> decide
      exact Nat.dvd_one.mp (ha ▸ h)
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [step, Fin.addCases_left]
      exact (by decide : ∀ j : Fin 13, ∑ k : Fin 4, fixedRows j k = 0) j
    · intro j
      simp only [step, Fin.addCases_right]
      decide
  · intro j k hne hcong
    have h := heavy_eq hcong
    rw [heavy_step, heavy_step] at h
    have hinjective : Function.Injective heavyCounts := by decide
    exact hne (hinjective h)

private theorem sq_ge_one {a : ℤ} (ha : a ≠ 0) : 1 ≤ a^2 := by
  have h : a ≤ -1 ∨ 1 ≤ a := by omega
  rcases h with h | h
  · nlinarith [mul_nonneg (show 0 ≤ -a-1 by omega) (show 0 ≤ -a+1 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a+1 by omega)]

private theorem sq_ge_four {a : ℤ} (ha : a ≤ -2 ∨ 2 ≤ a) : 4 ≤ a^2 := by
  rcases ha with h | h
  · nlinarith [mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]

private theorem minimum_square {n : ℕ} {v : Fin n → ℤ} (hv : ∀ i, v i ≠ 0) :
    (n : ℤ) ≤ squareLength v := by
  unfold squareLength
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => sq_ge_one (hv i)))

private theorem coordinate_square_min {u v w : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hclose : u+v+w=0) : 6 ≤ u^2+v^2+w^2 := by
  have su := sq_ge_one hu
  have sv := sq_ge_one hv
  have sw := sq_ge_one hw
  have hh : (u ≤ -2 ∨ 2 ≤ u) ∨ (v ≤ -2 ∨ 2 ≤ v) ∨ (w ≤ -2 ∨ 2 ≤ w) := by omega
  rcases hh with h | h | h <;> linarith [sq_ge_four h]

private theorem three_square_min {n : ℕ} {u v w : Fin n → ℤ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hclose : ∀ i, u i + v i + w i = 0) :
    6*(n : ℤ) ≤ squareLength u + squareLength v + squareLength w := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    coordinate_square_min (hu i) (hv i) (hw i) (hclose i))
  simpa [squareLength, Finset.sum_add_distrib, mul_comm] using h

private theorem length_ge {n : ℕ} {m a : ℤ} (hm : (m-1)^2 < n) (ha : 0 < a)
    (hsq : (n : ℤ) ≤ a^2) : m ≤ a := by
  by_contra h
  have h1 : 0 ≤ m-1-a := by omega
  have h2 : 0 ≤ m-1+a := by omega
  nlinarith [mul_nonneg h1 h2]

private theorem square_id {n : ℕ} {u v w : Fin n → ℤ}
    (hclose : ∀ i, u i + v i + w i = 0) :
    squareLength w + squareLength (fun i => u i - v i) =
      2*squareLength u + 2*squareLength v := by
  unfold squareLength
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : w i = -(u i + v i) := by have hi := hclose i; omega
  rw [h]
  ring

private theorem side_upper {n : ℕ} {u v w : Fin n → ℤ} {m a b c : ℤ}
    (ha : m ≤ a) (hb : m ≤ b) (hper : a+b+c ≤ 4*m)
    (hsa : squareLength u = a^2) (hsb : squareLength v = b^2) (hsc : squareLength w = c^2)
    (hclose : ∀ i, u i + v i + w i = 0) (hne : u ≠ v) : c ≤ 2*m-1 := by
  by_contra hi
  have ea : a = m := by omega
  have eb : b = m := by omega
  have ec : c = 2*m := by omega
  have h := square_id hclose
  rw [hsa, hsb, hsc, ea, eb, ec] at h
  have hzero : squareLength (fun i => u i - v i) = 0 := by nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin n) _ =>
    sq_nonneg (u i - v i))).mp hzero
  apply hne
  funext i
  have hi := hall i (Finset.mem_univ i)
  nlinarith

private theorem square_max_of_three {m x y z : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : x+y+z ≤ m)
    (hzmaxx : x ≤ z) (hzmaxy : y ≤ z) (hzm : z ≤ m-1) :
    x^2+y^2+z^2 ≤ (m-1)^2+1 := by
  by_cases h : z = 0
  · have ex : x = 0 := by omega
    have ey : y = 0 := by omega
    rw [ex, ey, h]
    nlinarith [sq_nonneg (m-1)]
  have hxy : 0 ≤ x*y := mul_nonneg hx hy
  have h1 : 0 ≤ m-z-(x+y) := by omega
  have h2 : 0 ≤ m-z+(x+y) := by omega
  have h3 : 0 ≤ z-1 := by omega
  have h4 : 0 ≤ m-1-z := by omega
  nlinarith [mul_nonneg h1 h2, mul_nonneg h3 h4]

private theorem length_square_upper {m a b c : ℤ} (hm : 1 ≤ m)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (ht : a+b+c ≤ 4*m)
    (hau : a ≤ 2*m-1) (hbu : b ≤ 2*m-1) (hcu : c ≤ 2*m-1) :
    a^2+b^2+c^2 ≤ 6*m^2-2*m+2 := by
  have hx : 0 ≤ a-m := by omega
  have hy : 0 ≤ b-m := by omega
  have hz : 0 ≤ c-m := by omega
  have hh {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z ≤ m)
      (xle : x ≤ z) (yle : y ≤ z) (zm : z ≤ m-1) :=
    square_max_of_three hx hy hz hs xle yle zm
  have bound : (a-m)^2+(b-m)^2+(c-m)^2 ≤ (m-1)^2+1 := by
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · exact hh hx hy hz (by omega) (by omega) (by omega) (by omega)
      · have h := hh hx hz hy (by omega) (by omega) (by omega) (by omega)
        linarith
    · by_cases hac : a ≤ c
      · exact hh hx hy hz (by omega) (by omega) (by omega) (by omega)
      · have h := hh hy hz hx (by omega) (by omega) (by omega) (by omega)
        linarith
  nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 4*m-(a+b+c) by omega)]

/-- A closed triangle with distinct steps cannot reach the four-step length. -/
theorem no_triangle {m deficit : ℤ} {n : ℕ} (hd : 0 ≤ deficit)
    (hm : 3*deficit+2 ≤ m) (hn : (n : ℤ) = m^2-deficit)
    (u v w : Fin n → ℤ) (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsu : squareLength u = a^2) (hsv : squareLength v = b^2) (hsw : squareLength w = c^2)
    (hclose : ∀ i, u i + v i + w i = 0) (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    4*m < a+b+c := by
  have hm' : (m-1)^2 < (n : ℤ) := by nlinarith
  have la := length_ge hm' ha (hsu ▸ minimum_square hu)
  have lb := length_ge hm' hb (hsv ▸ minimum_square hv)
  have lc := length_ge hm' hc (hsw ▸ minimum_square hw)
  by_contra h
  have hper : a+b+c ≤ 4*m := by omega
  have bc := side_upper la lb hper hsu hsv hsw hclose huv
  have ba := side_upper lb lc (by omega) hsv hsw hsu (fun i => by linarith [hclose i]) hvw
  have bb := side_upper lc la (by omega) hsw hsu hsv (fun i => by linarith [hclose i]) hwu
  have upper := length_square_upper (by omega) la lb lc hper ba bb bc
  have lower := three_square_min hu hv hw hclose
  rw [hsu, hsv, hsw, hn] at lower
  nlinarith

end LatticeDiagonalWalk

namespace LatticeDiagonalWalk

open scoped BigOperators

private abbrev allowedExcess (n : ℕ) : Prop :=
  n = 0 ∨ n = 8 ∨ n = 18 ∨ n = 20 ∨ n = 32 ∨ n = 36

private theorem finite_excess : ∀ i j : Fin 13,
    let x : ℤ := (i.val : ℤ)-6
    let y : ℤ := (j.val : ℤ)-6
    x ≠ 0 → y ≠ 0 → x+y ≠ 0 → x^2+y^2+(x+y)^2 ≤ 44 →
      allowedExcess (x^2+y^2+(x+y)^2-6).toNat ∧
      ((y : ZMod 3) = 0 →
        (x^2+y^2+(x+y)^2-6).toNat = 8 ∨
        (x^2+y^2+(x+y)^2-6).toNat = 20 ∨
        (x^2+y^2+(x+y)^2-6).toNat = 32) := by decide

private theorem classify_excess {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x+y ≠ 0) (hs : x^2+y^2+(x+y)^2 ≤ 44) :
    allowedExcess (x^2+y^2+(x+y)^2-6).toNat ∧
    ((y : ZMod 3) = 0 →
      (x^2+y^2+(x+y)^2-6).toNat = 8 ∨
      (x^2+y^2+(x+y)^2-6).toNat = 20 ∨
      (x^2+y^2+(x+y)^2-6).toNat = 32) := by
  have xl : -6 ≤ x := by
    by_contra h
    have hh : x ≤ -7 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -x-7 by omega) (show 0 ≤ -x+7 by omega),
      sq_nonneg y, sq_nonneg (x+y)]
  have xu : x ≤ 6 := by
    by_contra h
    nlinarith [mul_nonneg (show 0 ≤ x-7 by omega) (show 0 ≤ x+7 by omega),
      sq_nonneg y, sq_nonneg (x+y)]
  have yl : -6 ≤ y := by
    by_contra h
    nlinarith [mul_nonneg (show 0 ≤ -y-7 by omega) (show 0 ≤ -y+7 by omega),
      sq_nonneg x, sq_nonneg (x+y)]
  have yu : y ≤ 6 := by
    by_contra h
    nlinarith [mul_nonneg (show 0 ≤ y-7 by omega) (show 0 ≤ y+7 by omega),
      sq_nonneg x, sq_nonneg (x+y)]
  let i : Fin 13 := ⟨(x+6).toNat, by omega⟩
  let j : Fin 13 := ⟨(y+6).toNat, by omega⟩
  have hi : (i.val : ℤ)-6 = x := by dsimp [i]; omega
  have hj : (j.val : ℤ)-6 = y := by dsimp [j]; omega
  have h := finite_excess i j
  dsimp only at h
  rw [hi, hj] at h
  exact h hx hy hxy hs

private theorem length_parity {n : ℕ} {u v w : Fin n → ℤ} {a b c : ℤ}
    (hsu : squareLength u = a^2) (hsv : squareLength v = b^2)
    (hsw : squareLength w = c^2) (hclose : ∀ i, u i+v i+w i = 0) :
    ((a+b+c : ℤ) : ZMod 2) = 0 := by
  have hsq : ∀ x : ZMod 2, x^2 = x := by decide
  have castLength (t : Fin n → ℤ) (l : ℤ) (h : squareLength t = l^2) :
      (∑ i, (t i : ZMod 2)) = (l : ZMod 2) := by
    simpa [squareLength, hsq] using congrArg (fun x : ℤ => (x : ZMod 2)) h
  push_cast
  rw [← castLength u a hsu, ← castLength v b hsv, ← castLength w c hsw,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by
    simpa using congrArg (fun z : ℤ => (z : ZMod 2)) (hclose i)

private theorem length_options_5154 {n : ℕ} (hn : n=5154) {u v w : Fin n → ℤ} {a b c : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hper : a+b+c ≤ 288)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsu : squareLength u = a^2) (hsv : squareLength v = b^2) (hsw : squareLength w = c^2)
    (hclose : ∀ i, u i + v i + w i = 0) (huv : u ≠ v) :
    a=72 ∧ b=73 ∧ c=143 := by
  have amin : 72 ≤ a := length_ge (by norm_num [hn]) ha (hsu ▸ minimum_square hu)
  have bmin : 72 ≤ b := by omega
  have cmax : c ≤ 143 := by
    have h := side_upper amin bmin (show a+b+c≤4*72 by omega) hsu hsv hsw hclose huv
    omega
  have hlo := three_square_min hu hv hw hclose
  rw [hsu, hsv, hsw] at hlo
  norm_num [hn] at hlo
  have ec : c = 143 := by
    by_contra h
    have xx : 0 ≤ a-72 := by omega
    have yy : 0 ≤ b-72 := by omega
    have zz : 0 ≤ c-72 := by omega
    have bounds : (a-72)^2+(b-72)^2+(c-72)^2 ≤ 69*72 := by
      by_cases hz : c-72 ≤ 69
      · have hx := mul_nonneg xx (show 0 ≤ 69-(a-72) by omega)
        have hy := mul_nonneg yy (show 0 ≤ 69-(b-72) by omega)
        have hz := mul_nonneg zz (show 0 ≤ 69-(c-72) by omega)
        nlinarith
      · have hcc : c = 142 := by omega
        have hx := mul_nonneg xx (show 0 ≤ 2-(a-72) by omega)
        have hy := mul_nonneg yy (show 0 ≤ 2-(b-72) by omega)
        rw [hcc]
        nlinarith
    nlinarith
  have ea : a = 72 := by omega
  have eb : b = 73 := by
    have h : b=72 ∨ b=73 := by omega
    rcases h with h | h
    · have hp := length_parity hsu hsv hsw hclose
      rw [ea, h, ec] at hp
      norm_num at hp
      exact False.elim ((by decide : (287 : ZMod 2) ≠ 0) hp)
    · exact h
  exact ⟨ea, eb, ec⟩

set_option maxHeartbeats 900000 in
/-- In dimension 5,154 a length-288 triangle is impossible. The three
lengths can be ordered because permuting the displacements preserves closure. -/
theorem no_triangle_5154 {n : ℕ} (hn : n = 5154) (u v w : Fin n → ℤ) (a b c : ℤ)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsu : squareLength u = a^2) (hsv : squareLength v = b^2) (hsw : squareLength w = c^2)
    (hclose : ∀ i, u i + v i + w i = 0) (huv : u ≠ v) : 288 < a+b+c := by
  by_contra h
  have hper : a+b+c ≤ 288 := by omega
  obtain ⟨ea, eb, ec⟩ := length_options_5154 hn ha hab hbc hper hu hv hw hsu hsv hsw hclose huv
  rw [ea] at hsu
  rw [eb] at hsv
  rw [ec] at hsw

  let excess (i : Fin n) : ℕ := ((u i)^2+(v i)^2+(w i)^2-6).toNat
  have hexInt (i : Fin n) : (excess i : ℤ) = (u i)^2+(v i)^2+(w i)^2-6 := by
    apply Int.toNat_of_nonneg
    linarith [coordinate_square_min (hu i) (hv i) (hw i) (hclose i)]
  have sumInt : (↑(∑ i, excess i) : ℤ) = 38 := by
    push_cast
    simp only [hexInt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change squareLength u + squareLength v + squareLength w - (∑ _ : Fin n, (6 : ℤ)) = _
    rw [show (∑ _ : Fin n, (6 : ℤ)) = 6 * n by simp [mul_comm], hsu, hsv, hsw, hn]
    norm_num
  have sumEx : ∑ i, excess i = 38 := by exact_mod_cast sumInt

  have types (i : Fin n) : allowedExcess (excess i) ∧
      ((v i : ZMod 3) = 0 → excess i=8 ∨ excess i=20 ∨ excess i=32) := by
    have hb : excess i ≤ 38 := by
      rw [← sumEx]
      exact Finset.single_le_sum (f := excess) (fun j _ => Nat.zero_le (excess j)) (Finset.mem_univ i)
    have hx : u i+v i ≠ 0 := by have hi := hclose i; have hn := hw i; omega
    have he : w i = -(u i+v i) := by have hi := hclose i; omega
    have hsq : (u i)^2+(v i)^2+(u i+v i)^2 ≤ 44 := by
      have hs := hexInt i
      rw [he] at hs
      have hb' : (excess i : ℤ) ≤ 38 := by exact_mod_cast hb
      nlinarith
    have he' : (w i)^2 = (u i+v i)^2 := by rw [he]; ring
    simpa only [excess, he'] using classify_excess (hu i) (hv i) hx hsq

  let count (r : ℕ) : ℕ := ∑ i, if excess i=r then 1 else 0
  have tally : 8*count 8 + 18*count 18 + 20*count 20 + 32*count 32 + 36*count 36 = 38 := by
    rw [← sumEx]
    unfold count
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases (types i).1 with hi | hi | hi | hi | hi | hi <;> simp [hi]
  have hz8 : count 8 = 0 := by omega
  have hz32 : count 32 = 0 := by omega
  have hz20 : count 20 = 1 := by omega

  let thirds : ℕ := ∑ i : Fin n, if (v i : ZMod 3)=0 then 1 else 0
  have hthirds : thirds ≤ 1 := by
    calc
      thirds ≤ count 8+count 20+count 32 := by
        unfold thirds count
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases hv0 : (v i : ZMod 3)=0
        · rcases (types i).2 hv0 with h8 | h20 | h32
          · simp [hv0, h8]
          · simp [hv0, h20]
          · simp [hv0, h32]
        · simp [hv0]
      _ = 1 := by omega
  have hsquare : ∀ t : ZMod 3, t^2 = 1 - (if t=0 then 1 else 0) := by decide
  have third_cast : ∑ i : Fin n, (if (v i : ZMod 3)=0 then (1 : ZMod 3) else 0) =
      (thirds : ZMod 3) := by
    unfold thirds
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have hvmod := congrArg (fun z : ℤ => (z : ZMod 3)) hsv
  simp only [squareLength, Int.cast_sum, Int.cast_pow] at hvmod
  simp only [hsquare, Finset.sum_sub_distrib, third_cast] at hvmod
  rw [show (∑ _ : Fin n, (1 : ZMod 3)) = n by simp, hn] at hvmod
  rcases (show thirds=0 ∨ thirds=1 by omega) with h0 | h1
  · norm_num [h0] at hvmod
    exact (by decide : (5154 : ZMod 3) ≠ (73 : ZMod 3)^2) hvmod
  · norm_num [h1] at hvmod
    exact (by decide : (5154 : ZMod 3)-1 ≠ (73 : ZMod 3)^2) hvmod

/-- An explicit four-step walk of total length 288 in dimension 5,154. -/
theorem four_step_5154 :
    ∃ v : Fin 4 → Fin 5154 → ℤ,
      (∀ k, Admissible (v k) ∧ squareLength (v k) = (72 : ℤ)^2) ∧
      (∀ i, ∑ k, v k i = 0) ∧
      (∀ j k, j ≠ k → ¬ Congruent (v j) (v k)) := by
  exact four_step_certificate (q := 5141) (by decide)

end LatticeDiagonalWalk

namespace LatticeDiagonalWalk

open scoped BigOperators

private def balancedRow (r : ℤ) : Fin 4 → ℤ := ![r,r,-r,-r]

private def extendedStep (q a b : ℕ) (k : Fin 4) : Fin ((13+q)+(a+b)) → ℤ :=
  Fin.addCases (step q k) (Fin.addCases (fun _ : Fin a => balancedRow 2 k)
    (fun _ : Fin b => balancedRow 3 k))

private theorem balanced_square (r : ℤ) (k : Fin 4) : (balancedRow r k)^2 = r^2 := by
  fin_cases k <;> simp [balancedRow]

private theorem extended_square (q a b : ℕ) (k : Fin 4) :
    squareLength (extendedStep q a b k) = 43 + q + 4*a + 9*b := by
  unfold squareLength
  rw [Fin.sum_univ_add]
  simp only [extendedStep, Fin.addCases_left, Fin.addCases_right]
  rw [Fin.sum_univ_add (a := a) (b := b)]
  simp only [Fin.addCases_left, Fin.addCases_right, balanced_square]
  change squareLength (step q k) + ((∑ _ : Fin a, (2 : ℤ)^2) + ∑ _ : Fin b, (3 : ℤ)^2) = _
  simp [square_step, mul_comm]
  ring

private theorem extended_heavy (q a b : ℕ) (k : Fin 4) :
    heavy (extendedStep q a b k) = heavyCounts k + a + b := by
  unfold heavy
  rw [Fin.sum_univ_add]
  simp only [extendedStep, Fin.addCases_left, Fin.addCases_right]
  rw [Fin.sum_univ_add (a := a) (b := b)]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have h2 : 2 ≤ (balancedRow 2 k).natAbs := by fin_cases k <;> decide
  have h3 : 2 ≤ (balancedRow 3 k).natAbs := by fin_cases k <;> decide
  change heavy (step q k) + ((∑ _ : Fin a, if 2 ≤ (balancedRow 2 k).natAbs then 1 else 0) +
    ∑ _ : Fin b, if 2 ≤ (balancedRow 3 k).natAbs then 1 else 0) = _
  simp [h2, h3, heavy_step, add_assoc]

/-- Adding balanced rows of twos and threes increases the deficit by `3a+8b`. -/
theorem extended_four_step_certificate {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    ∃ v : Fin 4 → Fin ((13+q)+(a+b)) → ℤ,
      (∀ k, Admissible (v k) ∧ squareLength (v k) = 43 + q + 4*a + 9*b) ∧
      (∀ i, ∑ k, v k i = 0) ∧
      (∀ j k, j ≠ k → ¬ Congruent (v j) (v k)) := by
  refine ⟨extendedStep q a b, ?_, ?_, ?_⟩
  · intro k
    refine ⟨⟨?_, ?_⟩, extended_square q a b k⟩
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [extendedStep, Fin.addCases_left]
        refine Fin.addCases ?_ ?_ j
        · intro l
          simp only [step, Fin.addCases_left]
          exact (by decide : ∀ (l : Fin 13) (k : Fin 4), fixedRows l k ≠ 0) l k
        · intro l
          simp only [step, Fin.addCases_right]
          exact (by decide : ∀ k : Fin 4, padding k ≠ 0) k
      · intro j
        simp only [extendedStep, Fin.addCases_right]
        refine Fin.addCases ?_ ?_ j
        · intro l
          simp only [Fin.addCases_left]
          exact (by decide : ∀ k : Fin 4, balancedRow 2 k ≠ 0) k
        · intro l
          simp only [Fin.addCases_right]
          exact (by decide : ∀ k : Fin 4, balancedRow 3 k ≠ 0) k
    · intro d hd
      have h := hd (Fin.castAdd (a+b) (Fin.natAdd 13 ⟨0, hq⟩))
      simp only [extendedStep, step, Fin.addCases_left, Fin.addCases_right] at h
      have ha : (padding k).natAbs = 1 := by fin_cases k <;> decide
      exact Nat.dvd_one.mp (ha ▸ h)
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [extendedStep, Fin.addCases_left]
      refine Fin.addCases ?_ ?_ j
      · intro l
        simp only [step, Fin.addCases_left]
        exact (by decide : ∀ l : Fin 13, ∑ k : Fin 4, fixedRows l k = 0) l
      · intro l
        simp only [step, Fin.addCases_right]
        decide
    · intro j
      simp only [extendedStep, Fin.addCases_right]
      refine Fin.addCases ?_ ?_ j
      · intro l
        simp only [Fin.addCases_left]
        decide
      · intro l
        simp only [Fin.addCases_right]
        decide
  · intro j k hne hcong
    have h := heavy_eq hcong
    rw [extended_heavy, extended_heavy] at h
    exact hne ((by decide : Function.Injective heavyCounts) (by omega))

end LatticeDiagonalWalk

namespace LatticeDiagonalWalk

open scoped BigOperators

private structure TriangleProfile where
  onA : ℕ
  onB : ℕ
  onC : ℕ
  paired : ℕ
  ordinaryA : ℕ
  ordinaryB : ℕ
  ordinaryC : ℕ

private def TriangleProfile.size (p : TriangleProfile) : ℕ :=
  p.onA + p.onB + p.onC + p.paired + p.ordinaryA + p.ordinaryB + p.ordinaryC

private def TriangleProfile.budgetA (p : TriangleProfile) : ℤ :=
  8*p.onA + 3*p.paired + 3*p.ordinaryA

private def TriangleProfile.budgetB (p : TriangleProfile) : ℤ :=
  8*p.onB + 3*p.onC + 3*p.paired + 3*p.ordinaryB

private def TriangleProfile.budgetC (p : TriangleProfile) : ℤ :=
  3*p.onA + 3*p.onB + 8*p.onC + 15*p.paired + 3*p.ordinaryC

private theorem choose_triangle_profile {m deficit : ℤ} {n : ℕ}
    (hm : 100 ≤ m) (hlow : m + 60 ≤ 3*deficit) (hhigh : deficit ≤ 2*m-2)
    (hn : (n : ℤ) = m^2-deficit) :
    ∃ p : TriangleProfile, p.size=n ∧ 0 < p.ordinaryA ∧ 0 < p.ordinaryC ∧
      p.budgetA=m^2-n ∧ p.budgetB=(m+1)^2-n ∧ p.budgetC=(2*m-1)^2-n := by
  let a : ℤ := deficit
  let b : ℤ := deficit+2*m+1
  let c : ℤ := 3*m^2-4*m+1+deficit
  let excess : ℤ := 6*deficit-2*m+2
  let paired : ℤ := (excess/2)%4
  let exceptional : ℤ := (excess-18*paired)/8
  have count_excess : excess=8*exceptional+18*paired := by
    dsimp [exceptional, paired, excess]
    omega
  have hp0 : 0 ≤ paired := by dsimp [paired]; omega
  have hp3 : paired ≤ 3 := by dsimp [paired]; omega
  have he0 : 6 ≤ exceptional := by dsimp [excess] at count_excess; omega
  let x : ℤ := (2*a)%3
  let y : ℤ := (2*b)%3
  let z : ℤ := exceptional-x-y
  have hx : 0 ≤ x ∧ x ≤ 2 := by dsimp [x]; omega
  have hy : 0 ≤ y ∧ y ≤ 2 := by dsimp [y]; omega
  have hz : 0 ≤ z := by dsimp [z]; omega
  have total : a+b+c=3*(n : ℤ)+excess := by dsimp [a,b,c,excess]; rw [hn]; ring
  let restA : ℤ := a-8*x-3*paired
  let restB : ℤ := b-8*y-3*z-3*paired
  let restC : ℤ := c-3*x-3*y-8*z-15*paired
  have restA_pos : 3 ≤ restA := by dsimp [restA,a]; omega
  have restB_pos : 0 ≤ restB := by dsimp [restB,b,z]; dsimp [excess] at count_excess; omega
  have c_large : 10*m+38 ≤ c := by
    dsimp [c]
    nlinarith [mul_nonneg (show 0 ≤ m-100 by omega) (show 0 ≤ 3*m+286 by omega)]
  have restC_pos : 3 ≤ restC := by
    dsimp [restC,z]
    dsimp [excess] at count_excess
    omega
  have restA_mod : restA%3=0 := by dsimp [restA,x]; omega
  have restB_mod : restB%3=0 := by dsimp [restB,y]; omega
  have restC_mod : restC%3=0 := by dsimp [restC,z,x,y]; omega
  let p : TriangleProfile :=
    ⟨x.toNat,y.toNat,z.toNat,paired.toNat,(restA/3).toNat,(restB/3).toNat,(restC/3).toNat⟩
  have hxa : (p.onA : ℤ)=x := Int.toNat_of_nonneg hx.1
  have hya : (p.onB : ℤ)=y := Int.toNat_of_nonneg hy.1
  have hza : (p.onC : ℤ)=z := Int.toNat_of_nonneg hz
  have hpa : (p.paired : ℤ)=paired := Int.toNat_of_nonneg hp0
  have hraa : (p.ordinaryA : ℤ)=restA/3 := Int.toNat_of_nonneg (by omega)
  have hrba : (p.ordinaryB : ℤ)=restB/3 := Int.toNat_of_nonneg (by omega)
  have hrca : (p.ordinaryC : ℤ)=restC/3 := Int.toNat_of_nonneg (by omega)
  have ba : p.budgetA=a := by
    unfold TriangleProfile.budgetA
    rw [hxa,hpa,hraa]
    dsimp [restA] at restA_mod ⊢
    omega
  have bb : p.budgetB=b := by
    unfold TriangleProfile.budgetB
    rw [hya,hza,hpa,hrba]
    dsimp [restB] at restB_mod ⊢
    omega
  have bc : p.budgetC=c := by
    unfold TriangleProfile.budgetC
    rw [hxa,hya,hza,hpa,hrca]
    dsimp [restC] at restC_mod ⊢
    omega
  have card : p.size=n := by
    have sum := total
    rw [←ba,←bb,←bc] at sum
    unfold TriangleProfile.budgetA TriangleProfile.budgetB TriangleProfile.budgetC at sum
    have hzcount : (p.onA : ℤ)+p.onB+p.onC=exceptional := by rw [hxa,hya,hza]; dsimp [z]; omega
    unfold TriangleProfile.size
    omega
  refine ⟨p,card,by omega,by omega,?_,?_,?_⟩
  · rw [ba,hn]; dsimp [a]; ring
  · rw [bb,hn]; dsimp [b]; ring
  · rw [bc,hn]; dsimp [c]; ring

private def rowOnA : Fin 3 → ℤ := ![-3,1,2]
private def rowOnB : Fin 3 → ℤ := ![1,-3,2]
private def rowOnC : Fin 3 → ℤ := ![1,2,-3]
private def rowPaired : Fin 3 → ℤ := ![2,2,-4]
private def rowOrdinaryA : Fin 3 → ℤ := ![2,-1,-1]
private def rowOrdinaryB : Fin 3 → ℤ := ![-1,2,-1]
private def rowOrdinaryC : Fin 3 → ℤ := ![-1,-1,2]

private def triangleRows (p : TriangleProfile) : List (Fin 3 → ℤ) :=
  List.replicate p.onA rowOnA ++ List.replicate p.onB rowOnB ++ List.replicate p.onC rowOnC ++
  List.replicate p.paired rowPaired ++ List.replicate p.ordinaryA rowOrdinaryA ++
  List.replicate p.ordinaryB rowOrdinaryB ++ List.replicate p.ordinaryC rowOrdinaryC

private theorem triangle_row_ok (p : TriangleProfile) (r : Fin 3 → ℤ)
    (hr : r ∈ triangleRows p) : (∀ k, r k ≠ 0) ∧ ∑ k, r k = 0 := by
  simp only [triangleRows, List.mem_append, List.mem_replicate] at hr
  have cases : r=rowOnA ∨ r=rowOnB ∨ r=rowOnC ∨ r=rowPaired ∨
      r=rowOrdinaryA ∨ r=rowOrdinaryB ∨ r=rowOrdinaryC := by tauto
  rcases cases with h|h|h|h|h|h|h <;> subst r <;> decide

private theorem square_of_column (p : TriangleProfile) (k : Fin 3) :
    ((triangleRows p).map (fun row => (row k)^2)).sum = (p.size : ℤ) +
      (![p.budgetA,p.budgetB,p.budgetC] : Fin 3 → ℤ) k := by
  fin_cases k <;>
    simp [triangleRows, TriangleProfile.size, TriangleProfile.budgetA, TriangleProfile.budgetB,
      TriangleProfile.budgetC, rowOnA, rowOnB, rowOnC, rowPaired, rowOrdinaryA, rowOrdinaryB,
      rowOrdinaryC] <;> ring

private theorem congruent_square {n : ℕ} {a b : Fin n → ℤ} (h : Congruent a b) :
    squareLength a = squareLength b := by
  obtain ⟨p,hp⟩ := h
  unfold squareLength
  refine Fintype.sum_equiv p _ _ ?_
  intro i
  have h' := congrArg (fun z : ℕ => (z : ℤ)^2) (hp i)
  simpa using h'

/-- Beyond the lower-deficit range, a three-step walk of length `4m` exists. -/
theorem three_step_certificate_large_deficit {m deficit : ℤ} {n : ℕ}
    (hm : 100 ≤ m) (hlow : m+60 ≤ 3*deficit) (hhigh : deficit ≤ 2*m-2)
    (hn : (n : ℤ)=m^2-deficit) :
    ∃ v : Fin 3 → Fin n → ℤ,
      (∀ k, Admissible (v k) ∧
        squareLength (v k) = ((![m,m+1,2*m-1] : Fin 3 → ℤ) k)^2) ∧
      (∀ i, ∑ k, v k i=0) ∧ (∀ j k, j ≠ k → ¬ Congruent (v j) (v k)) := by
  obtain ⟨p,hsize,ha,hc,hba,hbb,hbc⟩ := choose_triangle_profile hm hlow hhigh hn
  let rows := triangleRows p
  have nrows : n=rows.length := by
    have hr : rows.length=p.size := by simp [rows, triangleRows, TriangleProfile.size, add_assoc]
    omega
  let equiv : Fin n ≃ Fin rows.length := finCongr nrows
  let vec (k : Fin 3) (i : Fin n) : ℤ := (rows.get (equiv i)) k
  have valid_row (i : Fin n) := triangle_row_ok p (rows.get (equiv i)) (List.get_mem _ _)
  have vc (k : Fin 3) : squareLength (vec k) = ((![m,m+1,2*m-1] : Fin 3 → ℤ) k)^2 := by
    have hsum : squareLength (vec k) = (rows.map fun r => (r k)^2).sum := by
      unfold squareLength vec
      calc
        _ = ∑ i : Fin rows.length, (rows.get i k)^2 :=
          Fintype.sum_equiv equiv _ _ (fun _ => rfl)
        _ = _ := by
          rw [← List.sum_ofFn]
          have hlist := List.ofFn_comp' (List.get rows) (fun r : Fin 3 → ℤ => (r k)^2)
          rw [List.ofFn_get] at hlist
          exact congrArg List.sum hlist
    rw [hsum, square_of_column p k, hsize]
    fin_cases k <;> simp [hba,hbb,hbc]
  have one_in_each (k : Fin 3) : ∃ i, (vec k i).natAbs=1 := by
    have hrA : rowOrdinaryA ∈ rows := by simp [rows, triangleRows, ha.ne']
    have hrC : rowOrdinaryC ∈ rows := by simp [rows, triangleRows, hc.ne']
    obtain ⟨iA,hiA⟩ := List.mem_iff_get.mp hrA
    obtain ⟨iC,hiC⟩ := List.mem_iff_get.mp hrC
    have hA : vec k (equiv.symm iA) = rowOrdinaryA k := by
      change (rows.get (equiv (equiv.symm iA))) k = _
      rw [Equiv.apply_symm_apply, hiA]
    have hC : vec k (equiv.symm iC) = rowOrdinaryC k := by
      change (rows.get (equiv (equiv.symm iC))) k = _
      rw [Equiv.apply_symm_apply, hiC]
    fin_cases k
    · exact ⟨equiv.symm iC, by rw [hC]; decide⟩
    · exact ⟨equiv.symm iC, by rw [hC]; decide⟩
    · exact ⟨equiv.symm iA, by rw [hA]; decide⟩
  refine ⟨vec, ?_, fun i => (valid_row i).2, ?_⟩
  · intro k
    refine ⟨⟨fun i => (valid_row i).1 k, ?_⟩, vc k⟩
    intro d hd
    obtain ⟨i,hi⟩ := one_in_each k
    exact Nat.dvd_one.mp (hi ▸ hd i)
  · intro j k hne hc
    have h := congruent_square hc
    rw [vc j, vc k] at h
    fin_cases j <;> fin_cases k <;> simp at h hne
    all_goals nlinarith

end LatticeDiagonalWalk

namespace LatticeDiagonalWalk

/-- At the threshold for a shortest triangle, only its extremal side lengths
can occur. The coordinate budgets then decide feasibility. -/
theorem transition_lengths {m deficit : ℤ} {n : ℕ}
    (hm : 600 ≤ m) (_hd : deficit ≤ 2*m-2) (he : 6*deficit-2*m+2 ≤ 120)
    (hn : (n : ℤ) = m^2-deficit) {u v w : Fin n → ℤ} {a b c : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hper : a+b+c ≤ 4*m)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsu : squareLength u = a^2) (hsv : squareLength v = b^2)
    (hsw : squareLength w = c^2)
    (hclose : ∀ i, u i+v i+w i = 0) (huv : u ≠ v) :
    a=m ∧ b=m+1 ∧ c=2*m-1 := by
  have hn' : (m-1)^2 < (n : ℤ) := by nlinarith
  have amin := length_ge hn' ha (hsu ▸ minimum_square hu)
  have bmin : m ≤ b := by omega
  have cmax := side_upper amin bmin hper hsu hsv hsw hclose huv
  have hlo := three_square_min hu hv hw hclose
  rw [hsu, hsv, hsw, hn] at hlo
  have hc : c=2*m-1 := by
    by_contra h
    let x := a-m
    let y := b-m
    let z := c-m
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have hz : 0 ≤ z := by dsimp [z]; omega
    have hxz : x ≤ z := by dsimp [x,z]; omega
    have hyz : y ≤ z := by dsimp [y,z]; omega
    have hcap : z ≤ m-2 := by dsimp [z]; omega
    have htotal : x+y+z ≤ m := by dsimp [x,y,z]; omega
    have hsquare : x^2+y^2+z^2 ≤ (m-2)^2+4 := by
      by_cases hhalf : 2*z ≤ m
      · nlinarith [mul_nonneg hx (sub_nonneg.mpr hxz),
          mul_nonneg hy (sub_nonneg.mpr hyz), mul_nonneg hz (sub_nonneg.mpr htotal),
          mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-2*z by omega),
          sq_nonneg (m-4)]
      · nlinarith [mul_nonneg hx hy,
          mul_nonneg (show 0 ≤ m-z-(x+y) by omega) (show 0 ≤ m-z+(x+y) by omega),
          mul_nonneg (show 0 ≤ m-2-z by omega) (show 0 ≤ z-2 by omega)]
    dsimp [x,y,z] at hsquare
    nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 4*m-(a+b+c) by omega)]
  have ea : a=m := by omega
  have hparity := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    (length_parity hsu hsv hsw hclose)
  have eb : b=m+1 := by omega
  exact ⟨ea, eb, hc⟩

end LatticeDiagonalWalk

namespace LatticeDiagonalWalk

private theorem length_squares_bounded_by_perimeter {m a b c k : ℤ}
    (hm : 0 ≤ m) (hk : 0 ≤ k) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c)
    (ht : a+b+c ≤ 3*m+k) :
    a^2+b^2+c^2 ≤ 3*m^2+2*m*k+k^2 := by
  have hmis : 0 ≤ k-((a-m)+(b-m)+(c-m)) := by omega
  have hplus : 0 ≤ k+((a-m)+(b-m)+(c-m)) := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc),
    mul_nonneg hmis hplus, mul_nonneg hm hmis]

/-- A triangle cannot have length below `4*m-2` in this range of dimensions. -/
theorem triangle_perimeter_lower {m deficit : ℤ} {n : ℕ}
    (hm : 2 ≤ m) (_hd : deficit ≤ 2*m-2) (hn : (n : ℤ) = m^2-deficit)
    {u v w : Fin n → ℤ} {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsu : squareLength u = a^2) (hsv : squareLength v = b^2)
    (hsw : squareLength w = c^2) (hclose : ∀ i, u i+v i+w i = 0) :
    4*m-2 ≤ a+b+c := by
  by_contra h
  have hn' : (m-1)^2 < (n : ℤ) := by nlinarith
  have la := length_ge hn' ha (hsu ▸ minimum_square hu)
  have lb := length_ge hn' hb (hsv ▸ minimum_square hv)
  have lc := length_ge hn' hc (hsw ▸ minimum_square hw)
  have hp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    (length_parity hsu hsv hsw hclose)
  have ht : a+b+c ≤ 4*m-4 := by omega
  have hupp := length_squares_bounded_by_perimeter (by omega : 0 ≤ m)
    (by omega : 0 ≤ m-4) la lb lc (by omega : a+b+c ≤ 3*m+(m-4))
  have hlo := three_square_min hu hv hw hclose
  rw [hsu, hsv, hsw, hn] at hlo
  nlinarith

/-- At the transition to length `4*m-2`, any triangle of that length has
two short sides of length `m`. -/
theorem shorter_transition_lengths {m deficit : ℤ} {n : ℕ}
    (hm : 600 ≤ m) (_hd : deficit ≤ 2*m-2) (he : 6*deficit-8*m+4 ≤ 120)
    (hn : (n : ℤ) = m^2-deficit) {u v w : Fin n → ℤ} {a b c : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hper : a+b+c ≤ 4*m-2)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsu : squareLength u = a^2) (hsv : squareLength v = b^2)
    (hsw : squareLength w = c^2) (hclose : ∀ i, u i+v i+w i = 0) :
    a=m ∧ b=m ∧ c=2*m-2 := by
  have hn' : (m-1)^2 < (n : ℤ) := by nlinarith
  have amin := length_ge hn' ha (hsu ▸ minimum_square hu)
  have bmin : m ≤ b := by omega
  have cmin : m ≤ c := by omega
  have hlo := three_square_min hu hv hw hclose
  rw [hsu, hsv, hsw, hn] at hlo
  have hc : c=2*m-2 := by
    by_contra h
    have hh := square_max_of_three (m := m-2) (x := a-m) (y := b-m) (z := c-m)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hmper : 0 ≤ (4*m-2)-(a+b+c) := by omega
    nlinarith [mul_nonneg (show 0 ≤ m by omega) hmper]
  exact ⟨by omega, by omega, hc⟩

end LatticeDiagonalWalk

namespace LatticeDiagonalWalk

/-- Every deficit at least 44 admits the balanced-row decomposition. -/
theorem equal_walk_deficit_representation {d : ℕ} (hd : 44 ≤ d) :
    ∃ a b : ℕ, b ≤ 2 ∧ d = 30 + 3*a + 8*b := by
  let b := (2*(d-30)) % 3
  let a := (d-30-8*b) / 3
  refine ⟨a, b, ?_, ?_⟩ <;> dsimp [a, b] <;> omega

/-- A representable deficit with room for one padding row yields a
primitive closed four-step walk of the stated common length. -/
theorem equal_four_of_deficit {n side a b : ℕ}
    (hs : side^2 = n + 30 + 3*a + 8*b) (hpad : 13+a+b < n) :
    ∃ v : Fin 4 → Fin n → ℤ,
      (∀ k, Admissible (v k) ∧ squareLength (v k) = (side : ℤ)^2) ∧
      (∀ i, ∑ k, v k i = 0) ∧
      (∀ j k, j ≠ k → ¬ Congruent (v j) (v k)) := by
  let q := n-13-a-b
  have hq : 0 < q := by dsimp [q]; omega
  have hd : (13+q)+(a+b) = n := by dsimp [q]; omega
  have hsqN : 43+q+4*a+9*b = side^2 := by dsimp [q]; omega
  have hsq : (43 : ℤ) + q + 4*a + 9*b = (side : ℤ)^2 := by exact_mod_cast hsqN
  rw [← hd]
  obtain ⟨steps, hv, hclose, hcong⟩ := extended_four_step_certificate hq a b
  exact ⟨steps, fun k => ⟨(hv k).1, (hv k).2.trans hsq⟩, hclose, hcong⟩

/-- In the large-dimension regime, every equilateral closing triangle
costs more than a four-step walk of common length `m+1`. -/
theorem equal_triangle_perimeter_large {m side : ℤ} {n : ℕ}
    (hm : 34 ≤ m) (hn : (m-1)^2 < (n : ℤ)) (hside : 0 < side)
    {u v w : Fin n → ℤ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsu : squareLength u = side^2) (hsv : squareLength v = side^2)
    (hsw : squareLength w = side^2) (hclose : ∀ i, u i+v i+w i = 0) :
    4*(m+1) < 3*side := by
  have hmin := three_square_min hu hv hw hclose
  rw [hsu, hsv, hsw] at hmin
  have hn' : (m-1)^2+1 ≤ (n : ℤ) := by omega
  have hbound : 16*(m+1)^2 < 18*(n : ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-34 by omega)]
  by_contra h
  have hleft : 0 ≤ 4*(m+1)-3*side := by omega
  have hright : 0 ≤ 4*(m+1)+3*side := by omega
  nlinarith [mul_nonneg hleft hright]

end LatticeDiagonalWalk

namespace LatticeDiagonalWalk

/-- A nonempty closed walk with primitive and pairwise noncongruent steps
of a common positive integer length. -/
def HasEqualWalk (n count side : ℕ) : Prop :=
  0 < count ∧ 0 < side ∧ ∃ v : Fin count → Fin n → ℤ,
    (∀ k, Admissible (v k) ∧ squareLength (v k) = (side : ℤ)^2) ∧
    (∀ i, ∑ k, v k i = 0) ∧
    (∀ j k, j ≠ k → ¬ Congruent (v j) (v k))

/-- In the large-dimension regime, a walk of length at most `4(m+1)`
must have four steps, each of length at least `m`. -/
theorem equal_walk_short_classification {n m count side : ℕ}
    (hm : 34 ≤ m) (hn : (m-1)^2 < n)
    (hwalk : HasEqualWalk n count side) (htotal : count * side ≤ 4*(m+1)) :
    count = 4 ∧ m ≤ side := by
  have hmz : 34 ≤ (m : ℤ) := by exact_mod_cast hm
  have hcast : ((m-1 : ℕ) : ℤ) = (m : ℤ)-1 := Nat.cast_sub (by omega)
  have hnz : ((m : ℤ)-1)^2 < n := by
    rw [← hcast]
    exact_mod_cast hn
  obtain ⟨hcount, hside, v, hv, hclose, hdistinct⟩ := hwalk
  have hsidez : 0 < (side : ℤ) := by exact_mod_cast hside
  have hs : m ≤ side := by
    have hsq := minimum_square (hv ⟨0, hcount⟩).1.1
    rw [(hv ⟨0, hcount⟩).2] at hsq
    exact_mod_cast length_ge hnz hsidez hsq
  refine ⟨?_, hs⟩
  have hlarge : count < 5 := by
    by_contra h
    have hlen := Nat.mul_le_mul (show 5 ≤ count by omega) hs
    omega
  interval_cases count
  · have hnpos : 0 < n := by omega
    have hz : v 0 ⟨0, hnpos⟩ = 0 := by
      simpa only [Fin.sum_univ_one] using hclose ⟨0, hnpos⟩
    exact False.elim ((hv 0).1.1 _ hz)
  · exfalso
    apply hdistinct (0 : Fin 2) (1 : Fin 2) (by decide)
    refine ⟨Equiv.refl _, fun j => ?_⟩
    change (v 0 j).natAbs = (v 1 j).natAbs
    have hz : v 0 j + v 1 j = 0 := by
      simpa only [Fin.sum_univ_two] using hclose j
    have heq : v 0 j = -v 1 j := by omega
    rw [heq, Int.natAbs_neg]
  · exfalso
    have htri := equal_triangle_perimeter_large hmz hnz hsidez
      (hv 0).1.1 (hv 1).1.1 (hv 2).1.1 (hv 0).2 (hv 1).2 (hv 2).2
      (fun i => by simpa only [Fin.sum_univ_three] using hclose i)
    exact (not_lt_of_ge (by exact_mod_cast htotal)) htri
  · rfl

/-- A square-root block in the large-dimension regime always admits four
steps of length `m+1`. Four steps at `m` give the exact smaller minimum. -/
theorem equal_walk_large_minimum {n m : ℕ}
    (hm : 34 ≤ m) (hn : (m-1)^2 < n) (hsq : n ≤ m^2) :
    ∃ side : ℕ, (side = m ∨ side = m+1) ∧
      (side = m ↔ HasEqualWalk n 4 m) ∧ HasEqualWalk n 4 side ∧
      ∀ count s, HasEqualWalk n count s → 4*side ≤ count*s := by
  have hM : 0 < m := by omega
  have hmBlock : (m-1)^2 + 2*m = m^2+1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Nat.succ_eq_add_one]
    ring
  have hnLinear : 4*m + 8 < 3*n := by
    have hk : (m-1)^2+1 ≤ n := by omega
    have hcast : ((m-1 : ℕ) : ℤ) = (m : ℤ)-1 := Nat.cast_sub (by omega)
    have hkZ : ((m : ℤ)-1)^2+1 ≤ n := by
      rw [← hcast]
      exact_mod_cast hk
    have hmz : 34 ≤ (m : ℤ) := by exact_mod_cast hm
    have h2 := mul_nonneg (show 0 ≤ (m : ℤ)-34 by omega)
      (show 0 ≤ (m : ℤ)-1 by omega)
    exact_mod_cast (show (4 : ℤ)*m + 8 < 3*n by nlinarith)
  have hp : HasEqualWalk n 4 (m+1) := by
    let deficit := (m+1)^2 - n
    have hexpand : (m+1)^2 = m^2 + 2*m + 1 := by ring
    have hlarge : 44 ≤ deficit := by dsimp [deficit]; omega
    obtain ⟨a, b, _, hab⟩ := equal_walk_deficit_representation hlarge
    have hpads : 13+a+b < n := by dsimp [deficit] at hab; omega
    exact ⟨by decide, by omega, equal_four_of_deficit (by dsimp [deficit] at hab; omega) hpads⟩
  by_cases hshort : HasEqualWalk n 4 m
  · refine ⟨m, Or.inl rfl, ⟨fun _ => hshort, fun _ => rfl⟩, hshort, fun count s hw => ?_⟩
    by_contra! hlt
    obtain ⟨rfl, hsmall⟩ := equal_walk_short_classification hm hn hw (by omega)
    omega
  · refine ⟨m+1, Or.inr rfl, ?_, hp, fun count s hw => ?_⟩
    · simp [hshort]
    · by_contra! hlt
      obtain ⟨rfl, hsmall⟩ := equal_walk_short_classification hm hn hw (by omega)
      have heq : s = m := by omega
      exact hshort (heq ▸ hw)

end LatticeDiagonalWalk


namespace LatticeDiagonalWalk

private structure Shape where
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
  sixes : ℕ
  deriving DecidableEq

private def Shape.cost (p : Shape) : ℕ :=
  3*p.twos + 8*p.threes + 15*p.fours + 24*p.fives + 35*p.sixes

private def Shape.evens (p : Shape) : ℕ := p.twos + p.fours + p.sixes

private def smallShapes (d : ℕ) : List Shape := do
  let a ← List.range 15
  let b ← List.range 6
  let c ← List.range 3
  let e ← List.range 2
  let f ← List.range 2
  let p : Shape := ⟨a,b,c,e,f⟩
  if p.cost = d then [p] else []

private theorem smallShapes_complete {d : ℕ} {p : Shape} (hd : d < 44)
    (hc : p.cost = d) : p ∈ smallShapes d := by
  rcases p with ⟨a,b,c,e,f⟩
  have hcost : 3*a + 8*b + 15*c + 24*e + 35*f = d := hc
  have ha : a < 15 := by omega
  have hb : b < 6 := by omega
  have hc' : c < 3 := by omega
  have he : e < 2 := by omega
  have hf : f < 2 := by omega
  simp only [smallShapes, List.bind_eq_flatMap]
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc', ?_⟩
  refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr he, ?_⟩
  refine List.mem_flatMap.mpr ⟨f, List.mem_range.mpr hf, ?_⟩
  rw [if_pos hc]
  simp

private def allowedSmall (d : ℕ) : Bool := [30,33,36,38,39,41,42].contains d

private def passesParity (a b c e : Shape) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
  let total := a.evens + b.evens + c.evens + e.evens
  2*a.evens ≤ total ∧ 2*b.evens ≤ total ∧ 2*c.evens ≤ total ∧ 2*e.evens ≤ total

private instance (a b c e : Shape) : Decidable (passesParity a b c e) := by
  unfold passesParity
  infer_instance

private def smallCheck (d : ℕ) : Bool :=
  let shapes := smallShapes d
  shapes.any fun a => shapes.any fun b => shapes.any fun c => shapes.any fun e =>
    decide (passesParity a b c e)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem smallCheck_table : ∀ d : Fin 44, smallCheck d.val = allowedSmall d.val := by
  decide +kernel

private theorem smallParity_exclusion {d : ℕ} {a b c e : Shape} (hd : d < 44)
    (ha : a.cost = d) (hb : b.cost = d) (hc : c.cost = d) (he : e.cost = d)
    (hparity : passesParity a b c e) : allowedSmall d = true := by
  have hcheck : smallCheck d = true := by
    unfold smallCheck
    exact List.any_eq_true.mpr ⟨a, smallShapes_complete hd ha,
      List.any_eq_true.mpr ⟨b, smallShapes_complete hd hb,
        List.any_eq_true.mpr ⟨c, smallShapes_complete hd hc,
          List.any_eq_true.mpr ⟨e, smallShapes_complete hd he,
            decide_eq_true_eq.mpr hparity⟩⟩⟩⟩
  rw [← smallCheck_table ⟨d, hd⟩]
  exact hcheck

end LatticeDiagonalWalk


namespace LatticeDiagonalWalk
open scoped BigOperators

private def tally {n : ℕ} (v : Fin n → ℤ) (a : ℕ) : ℕ :=
  ∑ i, if (v i).natAbs = a then 1 else 0

private theorem tally_equiv {n : ℕ} {u v : Fin n → ℤ} (h : ∀ a, tally u a = tally v a) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, (u i).natAbs = (v (e i)).natAbs := by
  classical
  have hf (a : ℕ) : Fintype.card {i // (u i).natAbs = a} =
      Fintype.card {i // (v i).natAbs = a} := by
    simpa [Fintype.card_subtype, tally] using h a
  let e (a : ℕ) := Fintype.equivOfCardEq (hf a)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

private theorem coordinate_cap {n side : ℕ} {v : Fin n → ℤ} (hnz : ∀ i, v i ≠ 0)
    (hscore : (∑ i, (v i)^2) = (side : ℤ)^2)
    (hbase : n ≤ side^2) (hdef : side^2-n < 44) : ∀ i, (v i).natAbs ≤ 6 := by
  have hs : (∑ i, (v i).natAbs^2) = side^2 := by
    exact_mod_cast (show (∑ i, ((v i).natAbs : ℤ)^2) = (side : ℤ)^2 by
      simpa only [Int.natAbs_sq] using hscore)
  have hpos (i : Fin n) : 0 < (v i).natAbs := Int.natAbs_pos.mpr (hnz i)
  have heq : (∑ i, ((v i).natAbs^2-1)) + n = side^2 := by
    simpa [Finset.sum_add_distrib] using
      (show (∑ i, ((v i).natAbs^2-1+1)) = side^2 by
        convert hs using 1
        apply Finset.sum_congr rfl
        intro i _
        have hp : 1 ≤ (v i).natAbs^2 := by
          simpa using Nat.pow_le_pow_left (hpos i) 2
        omega)
  intro i
  have hbound := Finset.single_le_sum (f := fun i => (v i).natAbs^2-1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  by_contra! h
  have hp := Nat.pow_le_pow_left (show 7 ≤ (v i).natAbs by omega) 2
  norm_num at hp
  omega

private theorem tally_total {n : ℕ} {v : Fin n → ℤ}
    (hlo : ∀ i, 0 < (v i).natAbs) (hhi : ∀ i, (v i).natAbs ≤ 6) :
    tally v 1 + tally v 2 + tally v 3 + tally v 4 + tally v 5 + tally v 6 = n := by
  have h (i : Fin n) :
      (if (v i).natAbs = 1 then 1 else 0) + (if (v i).natAbs = 2 then 1 else 0) +
      (if (v i).natAbs = 3 then 1 else 0) + (if (v i).natAbs = 4 then 1 else 0) +
      (if (v i).natAbs = 5 then 1 else 0) + (if (v i).natAbs = 6 then 1 else 0) = (1 : ℕ) := by
    have hlo' := hlo i
    have hhi' := hhi i
    interval_cases habs : (v i).natAbs <;> decide
  simp only [tally, ← Finset.sum_add_distrib, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id]

private theorem tally_expense {n side : ℕ} {v : Fin n → ℤ}
    (hlo : ∀ i, 0 < (v i).natAbs) (hhi : ∀ i, (v i).natAbs ≤ 6)
    (hscore : (∑ i, (v i)^2) = (side : ℤ)^2) :
    3*tally v 2 + 8*tally v 3 + 15*tally v 4 + 24*tally v 5 + 35*tally v 6 = side^2-n := by
  have h (i : Fin n) : (v i).natAbs^2 = 1 +
      3*(if (v i).natAbs = 2 then 1 else 0) + 8*(if (v i).natAbs = 3 then 1 else 0) +
      15*(if (v i).natAbs = 4 then 1 else 0) + 24*(if (v i).natAbs = 5 then 1 else 0) +
      35*(if (v i).natAbs = 6 then 1 else 0) := by
    have hlo' := hlo i
    have hhi' := hhi i
    interval_cases habs : (v i).natAbs <;> decide
  have hs : (∑ i, (v i).natAbs^2) = side^2 := by
    exact_mod_cast (show (∑ i, ((v i).natAbs : ℤ)^2) = (side : ℤ)^2 by
      simpa only [Int.natAbs_sq] using hscore)
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id] at hs
  unfold tally
  omega

private def evenIndicator (x : ℤ) : ℕ := if x % 2 = 0 then 1 else 0

private theorem evenIndicator_eq {x : ℤ} (hlo : 0 < x.natAbs) (hhi : x.natAbs ≤ 6) :
    evenIndicator x = (if x.natAbs = 2 then 1 else 0) +
      (if x.natAbs = 4 then 1 else 0) + (if x.natAbs = 6 then 1 else 0) := by
  obtain ⟨hleft, hright⟩ : -6 ≤ x ∧ x ≤ 6 := by omega
  interval_cases x <;> first | decide | norm_num at hlo

private theorem evenColumn {n : ℕ} {v : Fin n → ℤ}
    (hlo : ∀ i, 0 < (v i).natAbs) (hhi : ∀ i, (v i).natAbs ≤ 6) :
    (∑ i, evenIndicator (v i)) = tally v 2 + tally v 4 + tally v 6 := by
  simp only [evenIndicator_eq (hlo _) (hhi _), Finset.sum_add_distrib, tally]

private theorem evenRow {a b c d : ℤ} (h : a+b+c+d = 0) :
    2*evenIndicator a ≤ evenIndicator a + evenIndicator b + evenIndicator c + evenIndicator d ∧
    2*evenIndicator b ≤ evenIndicator a + evenIndicator b + evenIndicator c + evenIndicator d ∧
    2*evenIndicator c ≤ evenIndicator a + evenIndicator b + evenIndicator c + evenIndicator d ∧
    2*evenIndicator d ≤ evenIndicator a + evenIndicator b + evenIndicator c + evenIndicator d := by
  unfold evenIndicator
  split <;> split <;> split <;> split <;> omega

end LatticeDiagonalWalk


namespace LatticeDiagonalWalk
open scoped BigOperators

private def shapeOf {n : ℕ} (v : Fin n → ℤ) : Shape :=
  ⟨tally v 2, tally v 3, tally v 4, tally v 5, tally v 6⟩

private theorem congruent_of_shape {n : ℕ} {u v : Fin n → ℤ}
    (hlu : ∀ i, 0 < (u i).natAbs) (hhu : ∀ i, (u i).natAbs ≤ 6)
    (hlv : ∀ i, 0 < (v i).natAbs) (hhv : ∀ i, (v i).natAbs ≤ 6)
    (h : shapeOf u = shapeOf v) : Congruent u v := by
  have h2 := congrArg Shape.twos h
  have h3 := congrArg Shape.threes h
  have h4 := congrArg Shape.fours h
  have h5 := congrArg Shape.fives h
  have h6 := congrArg Shape.sixes h
  simp only [shapeOf] at h2 h3 h4 h5 h6
  have htotalU := tally_total hlu hhu
  have htotalV := tally_total hlv hhv
  have h1 : tally u 1 = tally v 1 := by omega
  apply tally_equiv
  intro a
  by_cases ha : 1 ≤ a ∧ a ≤ 6
  · obtain ⟨ha1, ha6⟩ := ha
    interval_cases a <;> assumption
  · have hu (i : Fin n) : (u i).natAbs ≠ a := by have := hlu i; have := hhu i; omega
    have hv (i : Fin n) : (v i).natAbs ≠ a := by have := hlv i; have := hhv i; omega
    simp [tally, hu, hv]

/-- Below deficit 44, the parity obstruction and bounded shape enumeration
leave exactly seven candidate deficits for four equal-length steps. -/
theorem four_equal_steps_small_deficit {n side : ℕ} (hbase : n ≤ side^2)
    (hd : side^2-n < 44) (hw : HasEqualWalk n 4 side) :
    side^2-n ∈ [30,33,36,38,39,41,42] := by
  obtain ⟨_, _, v, hv, hclose, hdiff⟩ := hw
  have hlo (k : Fin 4) (i : Fin n) : 0 < (v k i).natAbs := Int.natAbs_pos.mpr ((hv k).1.1 i)
  have hhi (k : Fin 4) : ∀ i, (v k i).natAbs ≤ 6 :=
    coordinate_cap (hv k).1.1 (hv k).2 hbase hd
  let p (k : Fin 4) := shapeOf (v k)
  have hcost (k : Fin 4) : (p k).cost = side^2-n :=
    tally_expense (hlo k) (hhi k) (hv k).2
  have hne {j k : Fin 4} (hn : j ≠ k) : p j ≠ p k :=
    fun he => hdiff j k hn (congruent_of_shape (hlo j) (hhi j) (hlo k) (hhi k) he)
  have hrow (i : Fin n) (k : Fin 4) : 2 * evenIndicator (v k i) ≤
      (evenIndicator (v 0 i) + evenIndicator (v 1 i) + evenIndicator (v 2 i) +
        evenIndicator (v 3 i)) := by
    have hzero : v 0 i + v 1 i + v 2 i + v 3 i = 0 := by
      simpa only [Fin.sum_univ_four] using hclose i
    have hr := evenRow hzero
    fin_cases k
    · exact hr.1
    · exact hr.2.1
    · exact hr.2.2.1
    · exact hr.2.2.2
  have hcol (k : Fin 4) : (∑ i, evenIndicator (v k i)) = (p k).evens :=
    evenColumn (hlo k) (hhi k)
  have hpar (k : Fin 4) : 2 * (p k).evens ≤ (p 0).evens + (p 1).evens +
      (p 2).evens + (p 3).evens := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i k)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcol] at hs
    exact hs
  have hp : passesParity (p 0) (p 1) (p 2) (p 3) :=
    ⟨hne (by decide), hne (by decide), hne (by decide), hne (by decide), hne (by decide),
      hne (by decide), hpar 0, hpar 1, hpar 2, hpar 3⟩
  have hfound := smallParity_exclusion hd (hcost 0) (hcost 1) (hcost 2) (hcost 3) hp
  simpa only [allowedSmall, List.contains_iff_mem] using hfound

/-- Deficits allowing four steps of the smallest possible common length. -/
def EqualWalkDeficit (d : ℕ) : Prop := 44 ≤ d ∨ d ∈ [30,33,36,38,39,41,42]

instance (d : ℕ) : Decidable (EqualWalkDeficit d) := by
  unfold EqualWalkDeficit
  infer_instance

private theorem equalWalkDeficit_rep {d : ℕ} (h : EqualWalkDeficit d) :
    ∃ a b : ℕ, d = 30+3*a+8*b := by
  rcases h with h | h
  · obtain ⟨a,b,_,hab⟩ := equal_walk_deficit_representation h
    exact ⟨a,b,hab⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h
    · exact ⟨0,0,h⟩
    · exact ⟨1,0,h⟩
    · exact ⟨2,0,h⟩
    · exact ⟨0,1,h⟩
    · exact ⟨3,0,h⟩
    · exact ⟨1,1,h⟩
    · exact ⟨4,0,h⟩

/-- For a square-root block with `m ≥ 34`, this is the exact criterion for
four equal steps of length `m`. -/
theorem four_equal_steps_exact {n m : ℕ} (hm : 34 ≤ m) (hn : (m-1)^2 < n)
    (hbase : n ≤ m^2) : HasEqualWalk n 4 m ↔ EqualWalkDeficit (m^2-n) := by
  constructor
  · intro hw
    by_cases hd : 44 ≤ m^2-n
    · exact Or.inl hd
    · exact Or.inr (four_equal_steps_small_deficit hbase (by omega) hw)
  · intro hd
    obtain ⟨a,b,hab⟩ := equalWalkDeficit_rep hd
    have hblock : (m-1)^2 + 2*m = m^2+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp [Nat.succ_eq_add_one]
      ring
    have hcast : ((m-1 : ℕ) : ℤ) = (m : ℤ)-1 := Nat.cast_sub (by omega)
    have hnz : ((m : ℤ)-1)^2 < n := by rw [← hcast]; exact_mod_cast hn
    have hmz : 34 ≤ (m : ℤ) := by exact_mod_cast hm
    have hlinear : 2*m + 15 < 3*n := by
      exact_mod_cast (show (2 : ℤ)*m + 15 < 3*n by
        nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-34 by omega) (show 0 ≤ (m : ℤ)-1 by omega)])
    have hexp : m^2 = n+30+3*a+8*b := by omega
    have hpad : 13+a+b < n := by omega
    exact ⟨by decide, by omega, equal_four_of_deficit hexp hpad⟩

/-- Exact minimum total length in every square-root block with `m ≥ 34`. -/
theorem equal_walk_minimum_formula {n m : ℕ} (hm : 34 ≤ m) (hn : (m-1)^2 < n)
    (hbase : n ≤ m^2) :
    IsLeast {L : ℕ | ∃ count side, HasEqualWalk n count side ∧ L = count*side}
      (if EqualWalkDeficit (m^2-n) then 4*m else 4*(m+1)) := by
  obtain ⟨side,hcases,hiff,hw,hmin⟩ := equal_walk_large_minimum hm hn hbase
  have hiff' := hiff.trans (four_equal_steps_exact hm hn hbase)
  have hside : (if EqualWalkDeficit (m^2-n) then 4*m else 4*(m+1)) = 4*side := by
    split_ifs with hd
    · rw [hiff'.mpr hd]
    · rcases hcases with h | h
      · exact False.elim (hd (hiff'.mp h))
      · rw [h]
  rw [hside]
  refine ⟨⟨4,side,hw,rfl⟩, ?_⟩
  rintro _ ⟨count,s,hs,rfl⟩
  exact hmin count s hs

end LatticeDiagonalWalk
