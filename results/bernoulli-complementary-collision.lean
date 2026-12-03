import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Entropy with one complementary collision

The logarithmic estimate, the off-diagonal Hessian bound, and the quadratic-form
argument for the heterogeneous case in https://mathoverflow.net/questions/514729.
-/

open scoped BigOperators

namespace ComplementaryCollision

lemma log_one_add_le_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ Real.sqrt x := by
  let f : ℝ → ℝ := fun t => t - Real.log (1 + t^2)
  have hD (t : ℝ) :
      HasDerivAt f (1 - 2*t / (1 + t^2)) t := by
    have hp : 0 < 1 + t^2 := by positivity
    have hinner : HasDerivAt (fun u : ℝ => 1 + u^2) (2*t) t := by
      have h := ((hasDerivAt_id t).pow 2).const_add 1
      simpa [id, pow_one, mul_assoc] using h
    have hl := (Real.hasDerivAt_log hp.ne').comp t hinner
    change HasDerivAt (fun u : ℝ => Real.log (1+u^2)) ((1+t^2)⁻¹*(2*t)) t at hl
    have hi : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have h := hi.sub hl
    change HasDerivAt f (1-(1+t^2)⁻¹*(2*t)) t at h
    simpa [div_eq_mul_inv, mul_comm] using h
  have hm : Monotone f := monotone_of_deriv_nonneg (fun t => (hD t).differentiableAt)
    (fun t => by
      rw [(hD t).deriv, sub_nonneg, div_le_one (by positivity)]
      nlinarith [sq_nonneg (t - 1)])
  have h := hm (Real.sqrt_nonneg x)
  simpa [f, Real.sq_sqrt hx, sub_nonneg] using h

/-- The available normalized diagonal magnitude is one minus a weighted
harmonic mean of the two outside products. -/
lemma harmonic_bound {r a b : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    a*b / ((1-r)*a+r*b) ≤ (1-r)*b+r*a := by
  have hd : 0 < (1-r)*a+r*b := by
    by_cases h : r = 0
    · simpa [h]
    · positivity
  apply (div_le_iff₀ hd).2
  have h := mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (sq_nonneg (a-b))
  nlinarith only [h]

/-- The positive off-diagonal contribution is bounded by a fraction of
the available diagonal magnitude. The fraction c is 2 to the power 2 − n. -/
lemma positive_entry_bound {r a b s c : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (_hs : 0 ≤ s) (hc : 0 ≤ c)
    (hsquare : s^2 ≤ 4*c^2*(1-a)*(1-b)) :
    s * Real.sqrt (a*b*r*(1-r)) / ((1-r)*a+r*b) ≤
      c * (1-a*b / ((1-r)*a+r*b)) := by
  let d := (1-r)*a+r*b
  have hd : 0 < d := by
    dsimp [d]
    by_cases h : r = 0
    · simpa [h]
    · positivity
  have hd' : 0 ≤ d-a*b := by
    dsimp [d]
    have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') ha.le) (sub_nonneg.mpr hb')
    have h₂ := mul_nonneg (mul_nonneg hr hb.le) (sub_nonneg.mpr ha')
    nlinarith only [h₁, h₂]
  have hk : 0 ≤ a*b*r*(1-r) := by positivity
  have hcomp : (s * Real.sqrt (a*b*r*(1-r)))^2 ≤ (c*(d-a*b))^2 := by
    rw [mul_pow, Real.sq_sqrt hk]
    calc
      s^2 * (a*b*r*(1-r)) ≤ (4*c^2*(1-a)*(1-b))*(a*b*r*(1-r)) :=
        mul_le_mul_of_nonneg_right hsquare hk
      _ ≤ (c*(d-a*b))^2 := by
        dsimp [d]
        have h := mul_nonneg (sq_nonneg c)
          (sq_nonneg ((1-r)*a*(1-b)-r*b*(1-a)))
        nlinarith only [h]
  have hmul : s * Real.sqrt (a*b*r*(1-r)) ≤ c*(d-a*b) :=
    le_of_sq_le_sq hcomp (mul_nonneg hc hd')
  change s * Real.sqrt (a*b*r*(1-r)) / d ≤ c * (1-a*b / d)
  rw [one_sub_div hd.ne']
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hmul hd.le

/-- The other sign is controlled by the logarithmic square-root estimate. -/
lemma negative_entry_bound {r x a b s c : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1-x) (hb' : b ≤ x)
    (hs : 0 ≤ s) (hle : s ≤ c) :
    s*(r*x+(1-r)*(1-x)) ≤ c*(1-a*b / ((1-r)*a+r*b)) := by
  have hq : 0 ≤ 1-r := sub_nonneg.mpr hr'
  have hlin : r*x+(1-r)*(1-x) ≤ 1-a*b / ((1-r)*a+r*b) := by
    have h₁ := mul_le_mul_of_nonneg_left ha' hr
    have h₂ := mul_le_mul_of_nonneg_left hb' hq
    have h₃ := harmonic_bound hr hr' ha hb
    linarith
  calc
    s*(r*x+(1-r)*(1-x)) ≤ s*(1-a*b/((1-r)*a+r*b)) :=
      mul_le_mul_of_nonneg_left hlin hs
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (le_trans (by positivity) hlin)

/-- A symmetric real matrix with nonpositive diagonal and absolute off-diagonal
row sum at most the magnitude of the diagonal has a nonpositive quadratic form. -/
lemma quadratic_nonpos_of_row_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ι → ι → ℝ) (hsym : ∀ i j, H i j = H j i)
    (hrow : ∀ i, (∑ j ∈ Finset.univ.erase i, |H i j|) ≤ -(H i i))
    (v : ι → ℝ) :
    (∑ i, ∑ j, H i j * v i * v j) ≤ 0 := by
  let K (i j : ι) := if i = j then H i j else |H i j|
  have Ksym (i j : ι) : K i j = K j i := by
    by_cases h : i = j
    · subst j
      rfl
    · simp only [K, if_neg h, if_neg (Ne.symm h), hsym i j]
  have Krow (i : ι) : (∑ j, K i j) ≤ 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have h : (∑ j ∈ Finset.univ.erase i, K i j) =
        ∑ j ∈ Finset.univ.erase i, |H i j| := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [K, (Finset.ne_of_mem_erase hj).symm]
    rw [h]
    simpa [K] using (show (∑ j ∈ Finset.univ.erase i, |H i j|) + H i i ≤ 0 by
      linarith [hrow i])
  have hentry (i j : ι) :
      H i j * v i * v j ≤ K i j * ((v i)^2 + (v j)^2) / 2 := by
    by_cases h : i = j
    · subst j
      simp [K]
      ring_nf
      exact le_rfl
    · have h₁ : H i j * v i * v j ≤ |H i j| * |v i| * |v j| := by
        rw [← abs_mul, ← abs_mul]
        exact le_abs_self _
      have h₂ : |v i| * |v j| ≤ ((v i)^2+(v j)^2)/2 := by
        nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      simp only [K, if_neg h]
      calc
        _ ≤ |H i j| * |v i| * |v j| := h₁
        _ = |H i j| * (|v i| * |v j|) := by ring
        _ ≤ |H i j| * (((v i)^2+(v j)^2)/2) := mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
        _ = _ := by ring
  have hswap : (∑ i, ∑ j, K i j * (v j)^2) = ∑ i, ∑ j, K i j * (v i)^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [Ksym j i]))
  have hsum : (∑ i, ∑ j, K i j * ((v i)^2 + (v j)^2) / 2) =
      ∑ i, (∑ j, K i j) * (v i)^2 := by
    simp_rw [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hswap]
    simp_rw [← Finset.sum_mul]
    ring
  exact le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j)))
    (hsum ▸ Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (Krow i) (sq_nonneg _)))

lemma log_mass_bound {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 ≤ A * Real.log (1+B/A) ∧ A * Real.log (1+B/A) ≤ Real.sqrt (A*B) := by
  have hdiv : 0 < B/A := div_pos hB hA
  refine ⟨mul_nonneg hA.le (Real.log_nonneg (by linarith)), ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (log_one_add_le_sqrt hdiv.le) hA.le)
  have heq : A * Real.sqrt (B/A) = Real.sqrt (A*B) := by
    calc
      A * Real.sqrt (B/A) = Real.sqrt (A^2) * Real.sqrt (B/A) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_pos hA]
      _ = Real.sqrt (A^2 * (B/A)) := by rw [Real.sqrt_mul (sq_nonneg A)]
      _ = Real.sqrt (A*B) := by congr 1; field_simp
  exact heq.le

/-- Entry bound after factoring the two endpoint probabilities into the
probability of one bit and the outside products. The two normalized logarithmic
coefficients lie between zero and one. -/
lemma pair_abs_bound {r x a b s c u v : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hx : 0 < x) (hx' : x < 1) (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 1-x) (hb' : b ≤ x) (hs : 0 ≤ s) (hsc : s ≤ c)
    (hsquare : s^2 ≤ 4*c^2*(1-a)*(1-b))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    |s * Real.sqrt (a*b*r*(1-r)) / ((1-r)*a+r*b)
        - s*(u*r*x+v*(1-r)*(1-x))| ≤ c*(1-a*b / ((1-r)*a+r*b)) := by
  have hq : 0 < 1-r := sub_pos.mpr hr'
  have hqx : 0 < 1-x := sub_pos.mpr hx'
  have hpos := positive_entry_bound hr.le hr'.le ha (by linarith) hb (by linarith)
    hs (hs.trans hsc) hsquare
  have hneg := negative_entry_bound hr.le hr'.le hx.le hx'.le ha hb ha' hb' hs hsc
  have hP : 0 ≤ s * Real.sqrt (a*b*r*(1-r)) / ((1-r)*a+r*b) := by positivity
  have hN : 0 ≤ s*(u*r*x+v*(1-r)*(1-x)) := by positivity
  have hNle : s*(u*r*x+v*(1-r)*(1-x)) ≤ s*(r*x+(1-r)*(1-x)) := by
    apply mul_le_mul_of_nonneg_left _ hs
    have h₁ := mul_le_mul_of_nonneg_right hu' (mul_nonneg hr.le hx.le)
    have h₂ := mul_le_mul_of_nonneg_right hv' (mul_nonneg hq.le hqx.le)
    nlinarith only [h₁, h₂]
  exact abs_le.mpr ⟨by linarith [hNle.trans hneg], by linarith⟩

lemma card_factor_le_one {m : ℕ} (hm : 1 ≤ m) :
    ((m+1 : ℕ) : ℝ) * (1/2 : ℝ)^m ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hp : 0 ≤ (1/2 : ℝ)^(1+k) := by positivity
    have hle : (((1+k+1+1 : ℕ) : ℝ) * (1/2)) ≤ ((1+k+1 : ℕ) : ℝ) := by
      push_cast
      linarith
    calc
      (((1+(k+1)+1 : ℕ) : ℝ)) * (1/2 : ℝ)^(1+(k+1)) =
          ((((1+k+1+1 : ℕ) : ℝ)) * (1/2)) * (1/2 : ℝ)^(1+k) := by
        rw [← Nat.add_assoc, pow_succ]
        ring
      _ ≤ 1 := (mul_le_mul_of_nonneg_right hle hp).trans ih

section Biases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def scale (p : ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (p i * (1-p i))

noncomputable def zeroMass (p : ι → ℝ) : ℝ := ∏ i, (1-p i)
noncomputable def oneMass (p : ι → ℝ) : ℝ := ∏ i, p i

/-- The Hessian after multiplying row and column i by the square root of the
variance of bit i. -/
noncomputable def scaledHessian (p : ι → ℝ) (i j : ι) : ℝ :=
  let A := zeroMass p
  let B := oneMass p
  let K := A*B/(A+B)
  if i = j then -1 + K/(scale p i)^2
  else (K-A*Real.log (1+B/A)*p i*p j-B*Real.log (1+A/B)*(1-p i)*(1-p j)) /
    (scale p i * scale p j)

omit [Fintype ι] in
private lemma prod_le_factor {f : ι → ℝ} {S : Finset ι}
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) {i : ι} (hi : i ∈ S) :
    (∏ j ∈ S, f j) ≤ f i := by
  rw [← Finset.prod_erase_mul _ _ hi]
  exact mul_le_of_le_one_left (hf i) (Finset.prod_le_one (fun j _ => hf j) (fun j _ => hf' j))

omit [Fintype ι] [DecidableEq ι] in
private lemma product_scale_square (p : ι → ℝ) (S : Finset ι)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1) :
    (∏ k ∈ S, scale p k)^2 = (∏ k ∈ S, p k) * ∏ k ∈ S, (1-p k) := by
  rw [pow_two, ← Finset.prod_mul_distrib]
  calc
    ∏ k ∈ S, scale p k * scale p k = ∏ k ∈ S, p k*(1-p k) := by
      apply Finset.prod_congr rfl
      intro k _
      exact Real.mul_self_sqrt (mul_nonneg (hp k).le (sub_nonneg.mpr (hq k).le))
    _ = _ := Finset.prod_mul_distrib

lemma scaledHessian_entry_bound (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1)
    (hn : 3 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    |scaledHessian p i j| ≤ (1/2 : ℝ)^(Fintype.card ι-2) * (-(scaledHessian p i i)) := by
  let S := (Finset.univ : Finset ι).erase i
  have hj : j ∈ S := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ _⟩
  let T := S.erase j
  have hT : T.card = Fintype.card ι - 2 := by
    rw [Finset.card_erase_of_mem hj]
    simp only [S, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  let c : ℝ := (1/2 : ℝ)^T.card
  let r := p i
  let x := p j
  let a := ∏ k ∈ S, (1-p k)
  let b := ∏ k ∈ S, p k
  let s := ∏ k ∈ T, scale p k
  let A := zeroMass p
  let B := oneMass p
  have hq0 (k : ι) : 0 < 1-p k := sub_pos.mpr (hq k)
  have hsi (k : ι) : 0 < scale p k := Real.sqrt_pos.2 (mul_pos (hp k) (hq0 k))
  have hsi' (k : ι) : scale p k ≤ 1/2 := by
    have hz : 0 ≤ p k*(1-p k) := mul_nonneg (hp k).le (hq0 k).le
    apply le_of_sq_le_sq _ (by norm_num)
    rw [scale, Real.sq_sqrt hz]
    nlinarith [sq_nonneg (p k - 1/2)]
  have ha : 0 < a := Finset.prod_pos (fun k _ => hq0 k)
  have hb : 0 < b := Finset.prod_pos (fun k _ => hp k)
  have ha' (k : ι) (hk : k ∈ S) : a ≤ 1-p k :=
    prod_le_factor (fun l => (hq0 l).le) (fun l => by linarith [hp l]) hk
  have hb' (k : ι) (hk : k ∈ S) : b ≤ p k :=
    prod_le_factor (fun l => (hp l).le) (fun l => (hq l).le) hk
  have hs : 0 < s := Finset.prod_pos (fun k _ => hsi k)
  have hsc : s ≤ c := by
    calc
      s ≤ ∏ k ∈ T, (1/2 : ℝ) :=
        Finset.prod_le_prod (fun k _ => (hsi k).le) (fun k _ => hsi' k)
      _ = c := Finset.prod_const _
  obtain ⟨k, hk⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hT]; omega)
  have hkS : k ∈ S := Finset.mem_of_mem_erase hk
  have hleft : (∏ l ∈ T.erase k, scale p l) ≤ 2*c := by
    calc
      _ ≤ ∏ _l ∈ T.erase k, (1/2 : ℝ) :=
        Finset.prod_le_prod (fun l _ => (hsi l).le) (fun l _ => hsi' l)
      _ = 2*c := by
        rw [Finset.prod_const, Finset.card_erase_of_mem hk]
        unfold c
        obtain ⟨m, hm⟩ : ∃ m, T.card = m+1 := by
          exact ⟨T.card-1, by omega⟩
        rw [hm, Nat.add_sub_cancel, pow_succ]
        ring
  have habnon : 0 ≤ (1-a)*(1-b) := by
    exact mul_nonneg (by linarith [ha' j hj, hp j]) (by linarith [hb' j hj, hq j])
  have hroot : scale p k ≤ Real.sqrt ((1-a)*(1-b)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [scale, Real.sq_sqrt (mul_nonneg (hp k).le (hq0 k).le), Real.sq_sqrt habnon]
    exact mul_le_mul (by linarith [ha' k hkS]) (by linarith [hb' k hkS])
      (hq0 k).le (by linarith [ha' k hkS, hp k])
  have hsstrong : s ≤ 2*c * Real.sqrt ((1-a)*(1-b)) := by
    rw [show s = (∏ l ∈ T.erase k, scale p l) * scale p k from
      (Finset.prod_erase_mul _ _ hk).symm]
    exact mul_le_mul hleft hroot (hsi k).le (by positivity)
  have hsquare : s^2 ≤ 4*c^2*(1-a)*(1-b) := by
    calc
      s^2 ≤ (2*c*Real.sqrt ((1-a)*(1-b)))^2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt habnon]; ring
  have hA : A = (1-r)*a := by
    rw [show A = a*(1-r) from (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm]
    ring
  have hB : B = r*b := by
    rw [show B = b*r from (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm]
    ring
  have hApos : 0 < A := by rw [hA]; exact mul_pos (hq0 i) ha
  have hBpos : 0 < B := by rw [hB]; exact mul_pos (hp i) hb
  have hD : 0 < A+B := add_pos hApos hBpos
  have habvar : a*b = (scale p j*s)^2 := by
    rw [mul_pow, scale, Real.sq_sqrt (mul_nonneg (hp j).le (hq0 j).le)]
    change a*b = (x*(1-x))*s^2
    rw [show s^2 = (∏ l ∈ T, p l) * ∏ l ∈ T, (1-p l) from product_scale_square p T hp hq]
    change (∏ l ∈ S, (1-p l))*(∏ l ∈ S, p l) = _
    rw [← Finset.prod_erase_mul S (fun l => 1-p l) hj, ← Finset.prod_erase_mul S p hj]
    ring
  have habprod : A*B = (scale p i*scale p j*s)^2 := by
    rw [hA, hB, show scale p i*scale p j*s = scale p i*(scale p j*s) by ring,
      mul_pow, ← habvar, scale, Real.sq_sqrt (mul_nonneg (hp i).le (hq0 i).le)]
    change (1-r)*a*(r*b) = r*(1-r)*(a*b)
    ring
  have habsqrt : Real.sqrt (A*B) = scale p i*scale p j*s := by
    rw [habprod, Real.sqrt_sq_eq_abs, abs_of_pos (mul_pos (mul_pos (hsi i) (hsi j)) hs)]
  let u := A*Real.log (1+B/A) / Real.sqrt (A*B)
  let v := B*Real.log (1+A/B) / Real.sqrt (A*B)
  have hABpos : 0 < Real.sqrt (A*B) := Real.sqrt_pos.2 (mul_pos hApos hBpos)
  have hu : 0 ≤ u := div_nonneg (log_mass_bound hApos hBpos).1 hABpos.le
  have hu' : u ≤ 1 := (div_le_one hABpos).2 (log_mass_bound hApos hBpos).2
  have hv : 0 ≤ v := by
    apply div_nonneg (log_mass_bound hBpos hApos).1 hABpos.le
  have hv' : v ≤ 1 := (div_le_one hABpos).2 (by simpa [mul_comm A B] using
    (log_mass_bound hBpos hApos).2)
  have hentry := pair_abs_bound (hp i) (hq i) (hp j) (hq j) ha hb
    (ha' j hj) (hb' j hj) hs.le hsc hsquare hu hu' hv hv'
  have hDform : (1-r)*a+r*b = A+B := by rw [hA, hB]
  have hrootform : Real.sqrt (a*b*r*(1-r)) = Real.sqrt (A*B) := by
    congr 1
    rw [hA, hB]
    ring
  rw [hDform, hrootform] at hentry
  have hR : s*Real.sqrt (A*B)/(A+B) = (A*B/(A+B))/(scale p i*scale p j) := by
    rw [habsqrt, habprod]
    field_simp [(hsi i).ne', (hsi j).ne', hD.ne']
  have hL : s*(u*r*x+v*(1-r)*(1-x)) =
      (A*Real.log (1+B/A)*r*x+B*Real.log (1+A/B)*(1-r)*(1-x))/(scale p i*scale p j) := by
    dsimp [u, v]
    rw [habsqrt]
    field_simp [(hsi i).ne', (hsi j).ne', hs.ne']
  rw [hR, hL, ← sub_div] at hentry
  have hd : a*b / (A+B) = (A*B/(A+B))/(scale p i)^2 := by
    rw [hA, hB, scale, Real.sq_sqrt (mul_nonneg (hp i).le (hq0 i).le)]
    change a*b/((1-r)*a+r*b) =
      ((1-r)*a*(r*b)/((1-r)*a+r*b))/(r*(1-r))
    rw [show (1-r)*a*(r*b) = (a*b)*(r*(1-r)) by ring, div_div]
    exact (mul_div_mul_right _ _ (mul_pos (hp i) (hq0 i)).ne').symm
  rw [hd, show c = (1/2 : ℝ)^(Fintype.card ι-2) by dsimp [c]; rw [hT]] at hentry
  simpa only [scaledHessian, if_neg hij, if_true, eq_self, neg_add_rev, neg_neg,
    sub_eq_add_neg, neg_add, add_comm, add_left_comm, add_assoc] using hentry

/-- The scaled entropy Hessian of the single merge has a nonpositive
quadratic form in arbitrary dimension at least three. -/
theorem scaledHessian_nonpos (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1)
    (hn : 3 ≤ Fintype.card ι) (v : ι → ℝ) :
    (∑ i, ∑ j, scaledHessian p i j * v i * v j) ≤ 0 := by
  apply quadratic_nonpos_of_row_bounds _ _ _ v
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp only [scaledHessian, if_neg h, if_neg (Ne.symm h)]
      ring
  · intro i
    let c := (1/2 : ℝ)^(Fintype.card ι-2)
    have hneg : 0 ≤ -(scaledHessian p i i) := by
      let S := (Finset.univ : Finset ι).erase i
      let a := ∏ k ∈ S, (1-p k)
      let b := ∏ k ∈ S, p k
      have ha : 0 < a := Finset.prod_pos (fun k _ => sub_pos.mpr (hq k))
      have hb : 0 < b := Finset.prod_pos (fun k _ => hp k)
      have hA : zeroMass p = a*(1-p i) :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      have hB : oneMass p = b*p i :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      have ha' : a ≤ 1 := Finset.prod_le_one (fun k _ => (sub_pos.mpr (hq k)).le)
        (fun k _ => by linarith [hp k])
      have hb' : b ≤ 1 := Finset.prod_le_one (fun k _ => (hp k).le) (fun k _ => (hq k).le)
      have hD : 0 < a*(1-p i)+b*p i :=
        add_pos (mul_pos ha (sub_pos.mpr (hq i))) (mul_pos hb (hp i))
      have hK : (a*(1-p i)*(b*p i)/(a*(1-p i)+b*p i))/(p i*(1-p i)) =
          a*b/((1-p i)*a+p i*b) := by
        rw [show (1-p i)*a+p i*b = a*(1-p i)+b*p i by ring]
        field_simp [hD.ne', (hp i).ne', (sub_pos.mpr (hq i)).ne']
      have hlin : (1-p i)*b+p i*a ≤ 1 := by
        have h₁ := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr (hq i).le)
        have h₂ := mul_le_mul_of_nonneg_left ha' (hp i).le
        linarith
      simp only [scaledHessian, eq_self, if_true, scale, Real.sq_sqrt
        (mul_nonneg (hp i).le (sub_nonneg.mpr (hq i).le)), hA, hB, hK]
      linarith [(harmonic_bound (hp i).le (hq i).le ha hb).trans hlin]
    have hcard : (↑(Finset.univ.erase i).card : ℝ) * c ≤ 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      have hm : 1 ≤ Fintype.card ι-2 := by omega
      have he : Fintype.card ι-1 = (Fintype.card ι-2)+1 := by omega
      simpa only [he, c] using card_factor_le_one hm
    calc
      ∑ j ∈ Finset.univ.erase i, |scaledHessian p i j| ≤
          ∑ _j ∈ Finset.univ.erase i, c * (-(scaledHessian p i i)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact scaledHessian_entry_bound p hp hq hn ((Finset.ne_of_mem_erase hj).symm)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        simpa using mul_le_mul_of_nonneg_right hcard hneg

end Biases

section Calculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shannon entropy of the product bits with the all-zero and all-one outcomes merged. -/
noncomputable def entropy (p : ι → ℝ) : ℝ :=
  (∑ i, (-(p i*Real.log (p i)) - (1-p i)*Real.log (1-p i))) +
    zeroMass p*Real.log (zeroMass p) + oneMass p*Real.log (oneMass p) -
    (zeroMass p+oneMass p)*Real.log (zeroMass p+oneMass p)

omit [Fintype ι] in
private lemma productJet (f : ι → ℝ → ℝ) (d : ι → ℝ) (S : Finset ι) (t : ℝ)
    (hf : ∀ i ∈ S, HasDerivAt (f i) (d i) t) (hn : ∀ i ∈ S, f i t ≠ 0) :
    let F := fun z => ∏ i ∈ S, f i z
    let R := fun z => ∑ i ∈ S, d i / f i z
    HasDerivAt F (F t*R t) t ∧
    HasDerivAt (fun z => F z*R z)
      (F t*((R t)^2 - (∑ i ∈ S, (d i/f i t)^2))) t := by
  dsimp only
  have dF : HasDerivAt (fun z => ∏ i ∈ S, f i z)
      ((∏ i ∈ S, f i t)*(∑ i ∈ S, d i/f i t)) t := by
    have hdF : HasDerivAt (fun z : ℝ => ∏ i ∈ S, f i z)
        (∑ i ∈ S, (∏ j ∈ S.erase i, f j t)*d i) t := by
      simpa only [smul_eq_mul] using (HasDerivAt.fun_finsetProd hf)
    convert hdF using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hpi := Finset.prod_erase_mul S (fun j => f j t) hi
    rw [← hpi]
    field_simp [hn i hi]
  refine ⟨dF, ?_⟩
  have dR : HasDerivAt (fun z => ∑ i ∈ S, d i/f i z)
      (-(∑ i ∈ S, (d i/f i t)^2)) t := by
    rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro i hi
    have hd : HasDerivAt (fun z : ℝ => d i/f i z)
        ((0*f i t-d i*d i)/(f i t)^2) t :=
      (hasDerivAt_const t (d i)).div (hf i hi) (hn i hi)
    convert hd using 1 <;> first | rfl | (rw [div_pow]; ring)
  convert dF.mul dR using 1 <;> first | rfl | ring

private lemma logJet {f d : ℝ → ℝ} {t e : ℝ} (hf : f t ≠ 0)
    (h₁ : HasDerivAt f (d t) t) (h₂ : HasDerivAt d e t) :
    HasDerivAt (fun z => f z*Real.log (f z)) ((Real.log (f t)+1)*d t) t ∧
    HasDerivAt (fun z => (Real.log (f z)+1)*d z)
      ((Real.log (f t)+1)*e+(d t)^2/f t) t := by
  constructor
  · have h := (Real.hasDerivAt_mul_log hf).comp t h₁
    exact h
  · have h := (((Real.hasDerivAt_log hf).comp t h₁).add_const 1).mul h₂
    convert h using 1 <;> first | rfl | (simp only [Function.comp_apply]; ring)

noncomputable def along (p v : ι → ℝ) (t : ℝ) (i : ι) := p i + t*v i

noncomputable def logSlope (p v : ι → ℝ) : ℝ :=
  ∑ i, v i/p i

noncomputable def curvatureSlope (p v : ι → ℝ) : ℝ :=
  (logSlope p v)^2 - (∑ i, (v i/p i)^2)

noncomputable def entropySlope (p v : ι → ℝ) : ℝ :=
  (∑ i, (Real.log (1-p i)-Real.log (p i))*v i) +
    (Real.log (zeroMass p)+1) * (zeroMass p*logSlope (fun i => 1-p i) (fun i => -v i)) +
    (Real.log (oneMass p)+1) * (oneMass p*logSlope p v) -
    (Real.log (zeroMass p+oneMass p)+1) *
      (zeroMass p*logSlope (fun i => 1-p i) (fun i => -v i) + oneMass p*logSlope p v)

noncomputable def entropyCurvature (p v : ι → ℝ) : ℝ :=
  let A := zeroMass p
  let B := oneMass p
  let U := logSlope p v
  let V := logSlope (fun i => 1-p i) (fun i => -v i)
  show ℝ from -(∑ i, (v i)^2/(p i*(1-p i))) +
    (Real.log A-Real.log (A+B)) * (A*curvatureSlope (fun i => 1-p i) (fun i => -v i)) +
    (Real.log B-Real.log (A+B)) * (B*curvatureSlope p v) +
    (A*B/(A+B))*(U-V)^2

/-- Explicit first and second derivatives of the Shannon entropy potential
along an affine line in the open cube. -/
theorem entropy_derivatives (p v : ι → ℝ) (t : ℝ)
    (hp : ∀ i, 0 < along p v t i) (hq : ∀ i, along p v t i < 1) :
    HasDerivAt (fun z => entropy (along p v z)) (entropySlope (along p v t) v) t ∧
    HasDerivAt (fun z => entropySlope (along p v z) v) (entropyCurvature (along p v t) v) t := by
  let w := along p v t
  let X := fun z => zeroMass (along p v z)
  let Y := fun z => oneMass (along p v z)
  let X₁ := fun z => X z * logSlope (fun i => 1-along p v z i) (fun i => -v i)
  let Y₁ := fun z => Y z * logSlope (along p v z) v
  let X₂ := X t * curvatureSlope (fun i => 1-w i) (fun i => -v i)
  let Y₂ := Y t * curvatureSlope w v
  have pw (i : ι) : 0 < w i := hp i
  have qw (i : ι) : 0 < 1-w i := sub_pos.mpr (hq i)
  have hX : 0 < X t := Finset.prod_pos (fun i _ => qw i)
  have hY : 0 < Y t := Finset.prod_pos (fun i _ => pw i)
  have hZ : 0 < X t+Y t := add_pos hX hY
  have ha (i : ι) : HasDerivAt (fun z => along p v z i) (v i) t := by
    simpa [along, id] using ((hasDerivAt_id t).mul_const (v i)).const_add (p i)
  have hb (i : ι) : HasDerivAt (fun z => 1-along p v z i) (-v i) t :=
    (ha i).const_sub 1
  have hXj : HasDerivAt X (X₁ t) t ∧ HasDerivAt X₁ X₂ t :=
    productJet (fun i z => 1-along p v z i) (fun i => -v i) Finset.univ t
      (fun i _ => hb i) (fun i _ => (qw i).ne')
  have hYj : HasDerivAt Y (Y₁ t) t ∧ HasDerivAt Y₁ Y₂ t :=
    productJet (fun i z => along p v z i) v Finset.univ t
      (fun i _ => ha i) (fun i _ => (pw i).ne')
  have hXlog := logJet hX.ne' hXj.1 hXj.2
  have hYlog := logJet hY.ne' hYj.1 hYj.2
  have hZlog := logJet (f := fun z => X z+Y z) (d := fun z => X₁ z+Y₁ z)
    (t := t) hZ.ne' (hXj.1.add hYj.1) (hXj.2.add hYj.2)
  have hbin1 (i : ι) : HasDerivAt
      (fun z => -(along p v z i*Real.log (along p v z i)) -
        (1-along p v z i)*Real.log (1-along p v z i))
      ((Real.log (1-w i)-Real.log (w i))*v i) t := by
    have h₁ := (Real.hasDerivAt_mul_log (pw i).ne').comp t (ha i)
    have h₂ := (Real.hasDerivAt_mul_log (qw i).ne').comp t (hb i)
    convert h₁.neg.sub h₂ using 1 <;> first | rfl | ring
  have hbin2 (i : ι) : HasDerivAt
      (fun z => (Real.log (1-along p v z i)-Real.log (along p v z i))*v i)
      (-(v i)^2/(w i*(1-w i))) t := by
    have h₁ := (Real.hasDerivAt_log (pw i).ne').comp t (ha i)
    have h₂ := (Real.hasDerivAt_log (qw i).ne').comp t (hb i)
    convert (h₂.sub h₁).mul_const (v i) using 1 <;> first | rfl |
      (field_simp [(pw i).ne', (qw i).ne']; ring)
  have hs1 := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hbin1 i)
  have hs2 := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hbin2 i)
  constructor
  · exact ((hs1.add hXlog.1).add hYlog.1).sub hZlog.1
  · convert ((hs2.add hXlog.2).add hYlog.2).sub hZlog.2 using 1 <;> try rfl
    have hx1 : X₁ t = X t*logSlope (fun i => 1-w i) (fun i => -v i) := rfl
    have hy1 : Y₁ t = Y t*logSlope w v := rfl
    change (-(∑ i, v i^2/(w i*(1-w i))) +
      (Real.log (X t)-Real.log (X t+Y t))*X₂ +
      (Real.log (Y t)-Real.log (X t+Y t))*Y₂ +
      (X t*Y t/(X t+Y t))*(logSlope w v-logSlope (fun i => 1-w i) (fun i => -v i))^2) = _
    rw [hx1, hy1]
    simp only [neg_div, Finset.sum_neg_distrib]
    field_simp [hX.ne', hY.ne', hZ.ne']
    ring

private lemma offDiagonalSum (f : ι → ℝ) (L : ℝ) :
    (∑ i, ∑ j, if i = j then 0 else L*f i*f j) =
      L*((∑ i, f i)^2-(∑ i, (f i)^2)) := by
  have hij (i j : ι) : (if i = j then 0 else L*f i*f j) =
      L*f i*f j - if i = j then L*(f i)^2 else 0 := by
    by_cases h : i = j <;> simp only [h, if_true, if_false, sub_zero]
    ring
  simp_rw [hij, Finset.sum_sub_distrib]
  simp [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  ring

theorem entropyCurvature_nonpos (p v : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, p i < 1)
    (hn : 3 ≤ Fintype.card ι) : entropyCurvature p v ≤ 0 := by
  let A := zeroMass p
  let B := oneMass p
  let D := A+B
  let K := A*B/D
  let L := (Real.log A-Real.log D)*A
  let R := (Real.log B-Real.log D)*B
  let U := fun i => v i/p i
  let V := fun i => v i/(1-p i)
  let W := fun i => U i+V i
  let z := fun i => v i/scale p i
  have hq0 (i : ι) : 0 < 1-p i := sub_pos.mpr (hq i)
  have hA : 0 < A := Finset.prod_pos (fun i _ => hq0 i)
  have hB : 0 < B := Finset.prod_pos (fun i _ => hp i)
  have hD : 0 < D := add_pos hA hB
  have hsi (i : ι) : 0 < scale p i := Real.sqrt_pos.2 (mul_pos (hp i) (hq0 i))
  have hsq (i : ι) : (scale p i)^2 = p i*(1-p i) :=
    Real.sq_sqrt (mul_nonneg (hp i).le (hq0 i).le)
  have hlogA : -A*Real.log (1+B/A) = L := by
    have he : 1+B/A = D/A := by dsimp [D]; field_simp
    rw [he, Real.log_div hD.ne' hA.ne']
    dsimp [L]
    ring
  have hlogB : -B*Real.log (1+A/B) = R := by
    have he : 1+A/B = D/B := by dsimp [D]; field_simp; ring
    rw [he, Real.log_div hD.ne' hB.ne']
    dsimp [R]
    ring
  have hW (i : ι) : z i/scale p i = W i := by
    dsimp [z, W, U, V]
    rw [div_div, ← pow_two, hsq]
    field_simp [(hp i).ne', (hq0 i).ne']
    ring
  have hV (i : ι) : p i*(z i/scale p i) = V i := by
    rw [hW]
    dsimp [W, U, V]
    field_simp [(hp i).ne', (hq0 i).ne']
    ring
  have hU (i : ι) : (1-p i)*(z i/scale p i) = U i := by
    rw [hW]
    dsimp [W, U, V]
    field_simp [(hp i).ne', (hq0 i).ne']
    ring
  have hterm (i j : ι) : scaledHessian p i j*z i*z j = K*W i*W j +
      (if i = j then -(v i)^2/(p i*(1-p i)) else 0) +
      (if i = j then 0 else L*V i*V j) + (if i = j then 0 else R*U i*U j) := by
    by_cases h : i = j
    · subst j
      simp only [scaledHessian, eq_self, if_true, add_zero]
      change (-1 + K/(scale p i)^2)*z i*z i = K*W i*W i + -(v i)^2/(p i*(1-p i))
      have hz : z i*z i = (v i)^2/(p i*(1-p i)) := by
        dsimp [z]
        rw [← pow_two, div_pow, hsq]
      rw [neg_div, ← hz, ← hW]
      ring
    · simp only [scaledHessian, if_neg h, add_zero]
      change (K - A*Real.log (1+B/A)*p i*p j - B*Real.log (1+A/B)*(1-p i)*(1-p j)) /
        (scale p i*scale p j)*z i*z j = _
      rw [show (K - A*Real.log (1+B/A)*p i*p j - B*Real.log (1+A/B)*(1-p i)*(1-p j)) =
        K + (-A*Real.log (1+B/A))*p i*p j + (-B*Real.log (1+A/B))*(1-p i)*(1-p j) by ring]
      rw [hlogA, hlogB, ← hW, ← hW, ← hV, ← hV, ← hU, ← hU]
      ring
  have hEq : (∑ i, ∑ j, scaledHessian p i j*z i*z j) =
      K*(∑ i, W i)^2+(∑ i, -(v i)^2/(p i*(1-p i))) +
      L*((∑ i, V i)^2-(∑ i, (V i)^2))+R*((∑ i, U i)^2-(∑ i, (U i)^2)) := by
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [offDiagonalSum V L, offDiagonalSum U R]
    simp [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hEntropy : entropyCurvature p v = K*(∑ i, W i)^2+(∑ i, -(v i)^2/(p i*(1-p i))) +
      L*((∑ i, V i)^2-(∑ i, (V i)^2))+R*((∑ i, U i)^2-(∑ i, (U i)^2)) := by
    simp only [entropyCurvature, curvatureSlope, logSlope, W, U, V, K, L, R, A, B, D,
      Finset.sum_add_distrib, neg_div, Finset.sum_neg_distrib, neg_sq]
    ring
  rw [hEntropy, ← hEq]
  exact scaledHessian_nonpos p hp hq hn z

omit [DecidableEq ι] in
lemma continuous_entropy : Continuous (entropy : (ι → ℝ) → ℝ) := by
  have hA : Continuous (zeroMass : (ι → ℝ) → ℝ) := by
    unfold zeroMass
    fun_prop
  have hB : Continuous (oneMass : (ι → ℝ) → ℝ) := by
    unfold oneMass
    fun_prop
  have hbin (i : ι) : Continuous (fun p : ι → ℝ =>
      -(p i*Real.log (p i))-(1-p i)*Real.log (1-p i)) := by
    have h₁ : Continuous (fun p : ι → ℝ => p i) := by fun_prop
    have h₂ : Continuous (fun p : ι → ℝ => 1-p i) := by fun_prop
    exact (Real.continuous_mul_log.comp h₁).neg.sub (Real.continuous_mul_log.comp h₂)
  have hS := continuous_finsetSum Finset.univ (fun i _ => hbin i)
  exact ((hS.add (Real.continuous_mul_log.comp hA)).add
    (Real.continuous_mul_log.comp hB)).sub (Real.continuous_mul_log.comp (hA.add hB))

lemma entropy_open_jensen (hn : 3 ≤ Fintype.card ι) {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1-u)*entropy p+u*entropy q ≤ entropy (fun i => (1-u)*p i+u*q i) := by
  let v := fun i => q i-p i
  have hline (t : ℝ) (i : ι) : along p v t i = (1-t)*p i+t*q i := by
    dsimp [v, along]
    ring
  have hc : Continuous (fun t => along p v t) := by
    unfold along
    fun_prop
  have hwithin (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) (i : ι) :
      along p v t i ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [interior_Icc] at ht
    rw [hline]
    constructor
    · exact add_pos (mul_pos (sub_pos.mpr ht.2) (hp i).1) (mul_pos ht.1 (hq i).1)
    · have h₁ := mul_lt_mul_of_pos_left (hp i).2 (sub_pos.mpr ht.2)
      have h₂ := mul_lt_mul_of_pos_left (hq i).2 ht.1
      linarith
  have hder t ht := entropy_derivatives p v t (fun i => (hwithin t ht i).1)
    (fun i => (hwithin t ht i).2)
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => entropy (along p v t)) :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (continuous_entropy.comp hc).continuousOn
      (fun t ht => (hder t ht).1.hasDerivWithinAt)
      (fun t ht => (hder t ht).2.hasDerivWithinAt)
      (fun t ht => entropyCurvature_nonpos _ _ (fun i => (hwithin t ht i).1)
        (fun i => (hwithin t ht i).2) hn)
  have h := hconc.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (sub_nonneg.mpr hu.2) hu.1 (by ring : (1-u)+u = 1)
  have h0 : along p v 0 = p := by ext i; simp [hline]
  have h1 : along p v 1 = q := by ext i; simp [hline]
  have hmid : along p v u = (fun i => (1-u)*p i+u*q i) := funext (hline u)
  simpa only [smul_eq_mul, h0, h1, mul_zero, mul_one, zero_add, hmid] using h

open Filter Set
open scoped Topology

/-- Joint concavity on the full closed cube, including degenerate biases. -/
theorem entropy_jensen (hn : 3 ≤ Fintype.card ι) {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1-u)*entropy p+u*entropy q ≤ entropy (fun i => (1-u)*p i+u*q i) := by
  let move (r : ι → ℝ) (e : ℝ) (i : ι) := (1-e)*r i+e/2
  have hm0 (r : ι → ℝ) : move r 0 = r := by ext i; simp [move]
  have hmopen (r : ι → ℝ) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
      {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) (i : ι) : move r e i ∈ Ioo (0 : ℝ) 1 := by
    change 0 < (1-e)*r i+e/2 ∧ (1-e)*r i+e/2 < 1
    have h₁ := mul_nonneg (sub_nonneg.mpr he.2.le) (hr i).1
    have h₂ := mul_le_mul_of_nonneg_left (hr i).2 (sub_nonneg.mpr he.2.le)
    have he' : 0 < e := he.1
    constructor <;> linarith
  let f (e : ℝ) := (1-u)*entropy (move p e)+u*entropy (move q e)
  let g (e : ℝ) := entropy (fun i => (1-u)*move p e i+u*move q e i)
  have hf : Continuous f := by
    unfold f
    have he := (continuous_entropy (ι := ι))
    unfold move
    fun_prop
  have hg : Continuous g := by
    unfold g
    have he := (continuous_entropy (ι := ι))
    unfold move
    fun_prop
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e :=
    self_mem_nhdsWithin
  have hlt : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hle : ∀ᶠ e in 𝓝[>] (0 : ℝ), f e ≤ g e := by
    filter_upwards [hpos, hlt] with e he₁ he₂
    exact entropy_open_jensen hn (hmopen p hp ⟨he₁, he₂⟩) (hmopen q hq ⟨he₁, he₂⟩) hu
  have h := le_of_tendsto_of_tendsto hf.continuousWithinAt hg.continuousWithinAt hle
  simpa only [f, g, hm0] using h

/-- The entropy potential for one complementary collision is jointly concave. -/
theorem entropy_concave (hn : 3 ≤ Fintype.card ι) :
    ConcaveOn ℝ (Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1))
      (entropy : (ι → ℝ) → ℝ) := by
  refine ⟨convex_pi (fun _ _ => convex_Icc _ _), ?_⟩
  intro p hp q hq a b ha hb hab
  have h := entropy_jensen hn (fun i => hp i (Set.mem_univ i)) (fun i => hq i (Set.mem_univ i))
    (show b ∈ Set.Icc (0 : ℝ) 1 from ⟨hb, by linarith⟩)
  have he : 1-b = a := by linarith
  rw [he] at h
  exact h

end Calculus

#print axioms ComplementaryCollision.entropy_concave

end ComplementaryCollision
