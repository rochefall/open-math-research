import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation

open Set Filter Function Real Polynomial
open scoped Topology BigOperators

namespace TorusLocalMaxima

private theorem slope_window {g : ℝ → ℝ} {x r b : ℝ}
    (hd : HasDerivAt g r x) (hr : r < b) :
    ∃ ε > 0, ∀ (y : ℝ), |y-x| < ε → y ≠ x → slope g x y < b := by
  obtain ⟨ε, hε, h⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (hd.tendsto_slope.eventually_lt_const hr)
  exact ⟨ε, hε, fun y hy hne => h ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hy, hne⟩⟩

private theorem zero_between_downward_roots {g : ℝ → ℝ} (hg : Continuous g)
    {a b r s : ℝ} (hab : a < b) (ha : g a = 0) (hb : g b = 0)
    (da : HasDerivAt g r a) (db : HasDerivAt g s b) (dr : r < 0) (ds : s < 0) :
    ∃ x ∈ Ioo a b, g x = 0 := by
  obtain ⟨εa, hea, hwa⟩ := slope_window da dr
  obtain ⟨εb, heb, hwb⟩ := slope_window db ds
  let δ := min ((b-a)/3) (min (εa/2) (εb/2))
  have hd : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδa : δ ≤ εa/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ εb/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδab : δ ≤ (b-a)/3 := min_le_left _ _
  have hx : g (a+δ) < 0 := by
    have hh := hwa (a+δ) (by rw [show a+δ-a = δ by ring, abs_of_pos hd]; linarith)
      (by linarith)
    rw [slope_def_field, ha, sub_zero, show a+δ-a = δ by ring] at hh
    simpa using (div_lt_iff₀ hd).mp hh
  have hy : 0 < g (b-δ) := by
    have hh := hwb (b-δ) (by rw [show b-δ-b = -δ by ring, abs_neg, abs_of_pos hd]; linarith)
      (by linarith)
    rw [slope_def_field, hb, sub_zero, show b-δ-b = -δ by ring] at hh
    simpa using (div_lt_iff_of_neg (neg_lt_zero.mpr hd)).mp hh
  obtain ⟨x, hmem, hzero⟩ := intermediate_value_Icc
      (show a+δ ≤ b-δ by linarith) hg.continuousOn (show (0 : ℝ) ∈ Icc (g (a+δ)) (g (b-δ))
        from ⟨hx.le, hy.le⟩)
  exact ⟨x, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, hzero⟩

noncomputable def harmonic (A B C D t : ℝ) : ℝ :=
  A*cos t + B*sin t + C*cos (2*t) + D*sin (2*t)

private noncomputable def quartic (A B C D : ℝ) : ℂ[X] :=
  Polynomial.C ((C : ℂ) - Complex.I*D) * X^4 +
    Polynomial.C ((A : ℂ) - Complex.I*B) * X^3 +
    Polynomial.C ((A : ℂ) + Complex.I*B) * X +
    Polynomial.C ((C : ℂ) + Complex.I*D)

private theorem quartic_degree (A B C D : ℝ) : (quartic A B C D).natDegree ≤ 4 := by
  unfold quartic
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by rw [Polynomial.natDegree_C]; decide))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private noncomputable def circlePoint (t : ℝ) : ℂ := (Circle.exp t : ℂ)

private theorem quartic_eval (A B C D t : ℝ) :
    (quartic A B C D).eval (circlePoint t) =
      2 * (circlePoint t)^2 * (harmonic A B C D t : ℂ) := by
  let z := circlePoint t
  have hz0 : z ≠ 0 := by
    change Complex.exp ((t : ℂ)*Complex.I) ≠ 0
    exact Complex.exp_ne_zero _
  have hz : Complex.exp ((t : ℂ)*Complex.I) = z := (Circle.coe_exp t).symm
  have hz' : Complex.exp (-(t : ℂ)*Complex.I) = z⁻¹ := by
    rw [neg_mul, Complex.exp_neg, hz]
  have hz2 : Complex.exp ((↑(2 : ℝ) : ℂ)*(t : ℂ)*Complex.I) = z^2 := by
    rw [show (↑(2 : ℝ) : ℂ)*(t : ℂ)*Complex.I = (t : ℂ)*Complex.I + (t : ℂ)*Complex.I by
      push_cast; ring,
      Complex.exp_add, hz, pow_two]
  have hz2' : Complex.exp (-((↑(2 : ℝ) : ℂ)*(t : ℂ))*Complex.I) = (z^2)⁻¹ := by
    rw [neg_mul, Complex.exp_neg, hz2]
  unfold quartic harmonic
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.cos, Complex.sin, hz, hz', hz2, hz2']
  change ((C : ℂ)-Complex.I*D)*z^4+((A : ℂ)-Complex.I*B)*z^3+
      ((A : ℂ)+Complex.I*B)*z+((C : ℂ)+Complex.I*D) =
    2*z^2*((A : ℂ)*((z+z⁻¹)/2)+(B : ℂ)*((z⁻¹-z)*Complex.I/2)+
      (C : ℂ)*((z^2+(z^2)⁻¹)/2)+(D : ℂ)*(((z^2)⁻¹-z^2)*Complex.I/2))
  field_simp
  ring

private theorem circlePoint_injOn {a b : ℝ} (h : b-a ≤ 2*π) :
    InjOn circlePoint (Ico a b) := by
  intro x hx y hy he
  apply Circle.exp_injOn_Ico h hx hy
  exact Subtype.ext he

private theorem harmonic_four_zeros (A B C D : ℝ)
    (hn : ∃ t, harmonic A B C D t ≠ 0)
    (a : ℝ) (u : Fin 5 → ℝ) (hu : Function.Injective u)
    (hmem : ∀ i, u i ∈ Ico a (a+2*π)) (hzero : ∀ i, harmonic A B C D (u i) = 0) :
    False := by
  classical
  let p := quartic A B C D
  have hpn : p ≠ 0 := by
    obtain ⟨t, ht⟩ := hn
    intro hp
    have hh := quartic_eval A B C D t
    rw [show quartic A B C D = 0 from hp, Polynomial.eval_zero] at hh
    have hz : circlePoint t ≠ 0 := by
      unfold circlePoint
      rw [Circle.coe_exp]
      exact Complex.exp_ne_zero _
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz))
      (Complex.ofReal_ne_zero.mpr ht)) hh.symm
  let Z : Finset ℂ := Finset.univ.image (circlePoint ∘ u)
  have hcard : Z.card = 5 := by
    unfold Z
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i _ j _ he
      exact hu (circlePoint_injOn (show a+2*π-a ≤ 2*π by linarith) (hmem i) (hmem j) he)
  have hsub : Z ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hpn).mpr
    change (quartic A B C D).eval (circlePoint (u i)) = 0
    rw [quartic_eval, hzero, Complex.ofReal_zero, mul_zero]
  have hle := (Finset.card_le_card hsub).trans
    (Multiset.toFinset_card_le p.roots |>.trans ((Polynomial.card_roots' p).trans (quartic_degree A B C D)))
  omega

/-- A real trigonometric polynomial of degree at most two has at most two downward
crossings in any half-open interval of length one period. -/
theorem no_three_downward_roots (A B C D a b c r s t : ℝ)
    (hab : a < b) (hbc : b < c) (hca : c < a+2*π)
    (ha : harmonic A B C D a = 0) (hb : harmonic A B C D b = 0) (hc : harmonic A B C D c = 0)
    (da : HasDerivAt (harmonic A B C D) r a)
    (db : HasDerivAt (harmonic A B C D) s b)
    (dc : HasDerivAt (harmonic A B C D) t c)
    (hr : r < 0) (hs : s < 0) (ht : t < 0) : False := by
  have hcont : Continuous (harmonic A B C D) := by unfold harmonic; fun_prop
  obtain ⟨p, hp, hp0⟩ := zero_between_downward_roots hcont hab ha hb da db hr hs
  obtain ⟨q, hq, hq0⟩ := zero_between_downward_roots hcont hbc hb hc db dc hs ht
  let u : Fin 5 → ℝ := ![a,p,b,q,c]
  have hinj : Function.Injective u := by
    intro i j hij
    have hp1 := hp.1
    have hp2 := hp.2
    have hq1 := hq.1
    have hq2 := hq.2
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;> linarith
  have hmem (i : Fin 5) : u i ∈ Ico a (a+2*π) := by
    have hp1 := hp.1
    have hp2 := hp.2
    have hq1 := hq.1
    have hq2 := hq.2
    fin_cases i <;> simp [u, Set.mem_Ico] <;> first
    | exact Real.pi_pos
    | constructor <;> linarith
  have hzero (i : Fin 5) : harmonic A B C D (u i) = 0 := by
    fin_cases i <;> simp [u, ha, hb, hc, hp0, hq0]
  have hn : ∃ x, harmonic A B C D x ≠ 0 := by
    by_contra! hz
    have hh : harmonic A B C D = (fun _ => 0) := funext hz
    rw [hh] at da
    have h0 := da.unique (hasDerivAt_const a (0 : ℝ))
    linarith
  exact harmonic_four_zeros A B C D hn a u hinj hmem hzero


private theorem second_nonpos_of_local_max {f g : ℝ → ℝ} {x d : ℝ}
    (hm : IsLocalMax f x) (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g d x) :
    d ≤ 0 := by
  by_contra! hd
  have hzero := hm.hasDerivAt_eq_zero (hf x)
  obtain ⟨ε, hε, hw⟩ := slope_window hg.neg (show -d < 0 by linarith)
  obtain ⟨δ, hδ, hloc⟩ := Metric.eventually_nhds_iff.mp
    (show ∀ᶠ t in 𝓝 x, f t ≤ f x from hm)
  let η := min (ε/2) (δ/2)
  have he : 0 < η := lt_min (by linarith) (by linarith)
  have heε : η ≤ ε/2 := min_le_left _ _
  have heδ : η ≤ δ/2 := min_le_right _ _
  have hxl : x < x+η := by linarith
  have hdist : dist (x+η) x < δ := by
    rw [Real.dist_eq, show x+η-x = η by ring, abs_of_pos he]
    linarith
  have hle : f (x+η) ≤ f x := hloc hdist
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  obtain ⟨y, hy, hs⟩ := exists_hasDerivAt_eq_slope f g hxl hfcont.continuousOn (fun t _ => hf t)
  have hs' := hw y (by rw [abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]) hy.1.ne'
  rw [slope_def_field] at hs'
  change (-(g y) - -(g x)) / (y-x) < 0 at hs'
  rw [hzero] at hs'
  have hgy : 0 < g y := by
    have h := (div_lt_iff₀ (sub_pos.mpr hy.1)).mp hs'
    linarith
  have hgy' : g y ≤ 0 := by
    rw [hs]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hxl.le)
  exact (not_lt_of_ge hgy') hgy

noncomputable def interaction (c t : ℝ) : ℝ := (c+cos t)^2

noncomputable def force (c t : ℝ) : ℝ := -(2*c)*sin t - sin (2*t)

noncomputable def curvature (c t : ℝ) : ℝ := -(2*c)*cos t - 2*cos (2*t)

private theorem interaction_even (c t : ℝ) : interaction c (-t) = interaction c t := by
  simp [interaction, Real.cos_neg]

private theorem interaction_deriv (c t : ℝ) : HasDerivAt (interaction c) (force c t) t := by
  unfold interaction force
  convert ((Real.hasDerivAt_cos t).const_add c).pow 2 using 1 <;> first
  | rfl
  | rw [Real.sin_two_mul]; ring

private theorem force_deriv (c t : ℝ) : HasDerivAt (force c) (curvature c t) t := by
  unfold force curvature
  have h := (Real.hasDerivAt_sin (2*t)).comp t ((hasDerivAt_id t).const_mul 2)
  convert ((Real.hasDerivAt_sin t).const_mul (-(2*c))).sub h using 1 <;>
    first | rfl | simp [mul_comm]

section Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric ordered-pair sum, which differs from the stated energy by a factor and
a constant diagonal. -/
noncomputable def energy (c : ℝ) (w θ : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * interaction c (θ i-θ j)

private noncomputable def field (c : ℝ) (w θ : ι → ℝ) (s : Finset ι) (t : ℝ) : ℝ :=
  ∑ j ∈ s, w j * interaction c (t-θ j)

private noncomputable def fieldForce (c : ℝ) (w θ : ι → ℝ) (s : Finset ι) (t : ℝ) : ℝ :=
  ∑ j ∈ s, w j * force c (t-θ j)

private noncomputable def fieldCurvature (c : ℝ) (w θ : ι → ℝ) (s : Finset ι) (t : ℝ) : ℝ :=
  ∑ j ∈ s, w j * curvature c (t-θ j)

omit [Fintype ι] [DecidableEq ι] in
private theorem field_deriv (c : ℝ) (w θ : ι → ℝ) (s : Finset ι) (t : ℝ) :
    HasDerivAt (field c w θ s) (fieldForce c w θ s t) t := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := (interaction_deriv c (t-θ j)).comp t ((hasDerivAt_id t).sub_const (θ j))
  simpa [Function.comp_def, id] using h.const_mul (w j)

omit [Fintype ι] [DecidableEq ι] in
private theorem fieldForce_deriv (c : ℝ) (w θ : ι → ℝ) (s : Finset ι) (t : ℝ) :
    HasDerivAt (fieldForce c w θ s) (fieldCurvature c w θ s t) t := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := (force_deriv c (t-θ j)).comp t ((hasDerivAt_id t).sub_const (θ j))
  simpa [Function.comp_def, id] using h.const_mul (w j)

private theorem energy_split (c : ℝ) (w θ : ι → ℝ) (i : ι) :
    energy c w θ = w i*w i*interaction c 0 +
      2*w i*field c w θ (Finset.univ.erase i) (θ i) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        w j*w k*interaction c (θ j-θ k) := by
  let S := Finset.univ.erase i
  have hi : i ∉ S := Finset.notMem_erase _ _
  have hu : insert i S = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  calc
    energy c w θ = ∑ j ∈ insert i S, ∑ k ∈ insert i S, w j*w k*interaction c (θ j-θ k) := by
      rw [hu]; rfl
    _ = _ := by
      simp only [Finset.sum_insert hi, sub_self, Finset.sum_add_distrib, field]
      have hs : (∑ j ∈ S, w j*w i*interaction c (θ j-θ i)) =
          w i * ∑ j ∈ S, w j*interaction c (θ i-θ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show θ j-θ i = -(θ i-θ j) by ring, interaction_even]
        ring
      have hs' : (∑ j ∈ S, w i*w j*interaction c (θ i-θ j)) =
          w i * ∑ j ∈ S, w j*interaction c (θ i-θ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hs, hs']
      change _ + _ = _ + _
      ring

private theorem energy_update (c : ℝ) (w θ : ι → ℝ) (i : ι) (t : ℝ) :
    energy c w (Function.update θ i t) = w i*w i*interaction c 0 +
      2*w i*field c w θ (Finset.univ.erase i) t +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        w j*w k*interaction c (θ j-θ k) := by
  rw [energy_split c w (Function.update θ i t) i, Function.update_self]
  have hf : field c w (Function.update θ i t) (Finset.univ.erase i) t =
      field c w θ (Finset.univ.erase i) t := by
    unfold field
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hf]
  congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1,
    Function.update_of_ne (Finset.mem_erase.mp hk).1]

/-- Each occupied phase is a strict downward crossing of the same field derivative. -/
theorem downward_at_occupied_phase (c : ℝ) (w θ : ι → ℝ) (hc : -1 < c)
    (hw : ∀ i, 0 < w i) (hmax : IsLocalMax (energy c w) θ) (i : ι) :
    fieldForce c w θ Finset.univ (θ i) = 0 ∧
      fieldCurvature c w θ Finset.univ (θ i) < 0 := by
  let S := Finset.univ.erase i
  have hcont : Continuous (fun t => Function.update θ i t) := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · subst j
      have he : (fun t : ℝ => Function.update θ i t i) = id := by
        funext t
        simp
      rw [he]
      exact continuous_id
    · simpa [Function.update_of_ne hj] using (continuous_const : Continuous (fun _ : ℝ => θ j))
  have hl' : IsLocalMax (energy c w) (Function.update θ i (θ i)) := by simpa using hmax
  have hloc := hl'.comp_continuous hcont.continuousAt
  have hfield : IsLocalMax (field c w θ S) (θ i) := by
    filter_upwards [show ∀ᶠ t in 𝓝 (θ i),
      energy c w (Function.update θ i t) ≤ energy c w (Function.update θ i (θ i)) from hloc]
      with t ht
    change field c w θ S t ≤ field c w θ S (θ i)
    rw [energy_update, energy_update] at ht
    exact le_of_mul_le_mul_left (by linarith : 2*w i*field c w θ S t ≤
      2*w i*field c w θ S (θ i)) (by positivity [hw i])
  have hz := hfield.hasDerivAt_eq_zero (field_deriv c w θ S (θ i))
  have hn := second_nonpos_of_local_max hfield (field_deriv c w θ S)
    (fieldForce_deriv c w θ S (θ i))
  constructor
  · unfold fieldForce at hz ⊢
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hz]
    simp [force]
  · unfold fieldCurvature at hn ⊢
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hi : w i * curvature c (θ i-θ i) < 0 := by
      apply mul_neg_of_pos_of_neg (hw i)
      simp [curvature]
      linarith
    linarith
end Energy

private theorem cos_same_phase {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    cos a = cos b := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
  rw [hk, Real.cos_add_int_mul_two_pi]

private theorem sin_same_phase {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    sin a = sin b := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
  rw [hk, Real.sin_add_int_mul_two_pi]

private theorem double_same_phase {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    Circle.exp (2*a) = Circle.exp (2*b) := by
  simp only [two_mul, Circle.exp_add, h]

private theorem sub_same_phase {a b c d : ℝ} (h : Circle.exp a = Circle.exp b)
    (h' : Circle.exp c = Circle.exp d) : Circle.exp (a-c) = Circle.exp (b-d) := by
  rw [Circle.exp_sub, Circle.exp_sub, h, h']

private theorem interaction_same_phase (c : ℝ) {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    interaction c a = interaction c b := by simp [interaction, cos_same_phase h]

section PhaseCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem force_harmonic (c : ℝ) (w θ : ι → ℝ) :
    fieldForce c w θ Finset.univ =
      harmonic
        (∑ j, 2*c*w j*sin (θ j))
        (∑ j, -(2*c)*w j*cos (θ j))
        (∑ j, w j*sin (2*θ j))
        (∑ j, -(w j)*cos (2*θ j)) := by
  funext t
  unfold fieldForce harmonic
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold force
  rw [show 2*(t-θ j) = 2*t-2*θ j by ring, Real.sin_sub, Real.sin_sub]
  ring

omit [DecidableEq ι] in
private theorem fieldForce_same_phase (c : ℝ) (w θ : ι → ℝ) {a b : ℝ}
    (h : Circle.exp a = Circle.exp b) :
    fieldForce c w θ Finset.univ a = fieldForce c w θ Finset.univ b := by
  unfold fieldForce
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := sub_same_phase h (rfl : Circle.exp (θ j) = Circle.exp (θ j))
  simp [force, sin_same_phase hs, sin_same_phase (double_same_phase hs)]

omit [DecidableEq ι] in
private theorem fieldCurvature_same_phase (c : ℝ) (w θ : ι → ℝ) {a b : ℝ}
    (h : Circle.exp a = Circle.exp b) :
    fieldCurvature c w θ Finset.univ a = fieldCurvature c w θ Finset.univ b := by
  unfold fieldCurvature
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := sub_same_phase h (rfl : Circle.exp (θ j) = Circle.exp (θ j))
  simp [curvature, cos_same_phase hs, cos_same_phase (double_same_phase hs)]

/-- No three indices at a local maximum can have pairwise distinct circle phases. -/
theorem at_most_two_phases (c : ℝ) (w θ : ι → ℝ) (hc : -1 < c)
    (hw : ∀ i, 0 < w i) (hmax : IsLocalMax (energy c w) θ) (i j k : ι) :
    Circle.exp (θ i) = Circle.exp (θ j) ∨ Circle.exp (θ i) = Circle.exp (θ k) ∨
      Circle.exp (θ j) = Circle.exp (θ k) := by
  classical
  by_contra! hne
  let a (i : ι) : ℝ := Complex.arg (Circle.exp (θ i) : ℂ)
  have ha (i : ι) : Circle.exp (a i) = Circle.exp (θ i) := Circle.leftInverse_exp_arg _
  have hlo (i : ι) : -π < a i := Complex.neg_pi_lt_arg _
  have hhi (i : ι) : a i ≤ π := Complex.arg_le_pi _
  have hneq (i j : ι) (h : Circle.exp (θ i) ≠ Circle.exp (θ j)) : a i ≠ a j := by
    intro he
    apply h
    rw [← ha i, ← ha j, he]
  have hor (i j k : ι) (hab : a i < a j) (hbc : a j < a k) : False := by
    let A := ∑ l, 2*c*w l*sin (θ l)
    let B := ∑ l, -(2*c)*w l*cos (θ l)
    let C := ∑ l, w l*sin (2*θ l)
    let D := ∑ l, -(w l)*cos (2*θ l)
    let u (i : ι) := fieldCurvature c w θ Finset.univ (a i)
    have hE : fieldForce c w θ Finset.univ = harmonic A B C D := force_harmonic c w θ
    have hz (l : ι) : harmonic A B C D (a l) = 0 := by
      rw [← hE, fieldForce_same_phase c w θ (ha l)]
      exact (downward_at_occupied_phase c w θ hc hw hmax l).1
    have hd (l : ι) : HasDerivAt (harmonic A B C D) (u l) (a l) := by
      rw [← hE]
      exact fieldForce_deriv _ _ _ _ _
    have hn (l : ι) : u l < 0 := by
      dsimp [u]
      rw [fieldCurvature_same_phase c w θ (ha l)]
      exact (downward_at_occupied_phase c w θ hc hw hmax l).2
    exact no_three_downward_roots A B C D (a i) (a j) (a k) (u i) (u j) (u k)
      hab hbc (by linarith [hhi k, hlo i]) (hz i) (hz j) (hz k)
      (hd i) (hd j) (hd k) (hn i) (hn j) (hn k)
  have eij := hneq i j hne.1
  have eik := hneq i k hne.2.1
  have ejk := hneq j k hne.2.2
  rcases lt_or_gt_of_ne eij with hij | hji
  · rcases lt_or_gt_of_ne ejk with hjk | hkj
    · exact hor i j k hij hjk
    · rcases lt_or_gt_of_ne eik with hik | hki
      · exact hor i k j hik hkj
      · exact hor k i j hki hij
  · rcases lt_or_gt_of_ne eik with hik | hki
    · exact hor j i k hji hik
    · rcases lt_or_gt_of_ne ejk with hjk | hkj
      · exact hor j k i hjk hki
      · exact hor k j i hkj hji

end PhaseCount

private theorem sin_zero_at_scalar_max {c t : ℝ} (hm : IsLocalMax (interaction c) t) :
    sin t = 0 := by
  by_contra hsin
  have hforce := hm.hasDerivAt_eq_zero (interaction_deriv c t)
  have hprod : -2*sin t*(c+cos t) = 0 := by
    calc
      _ = force c t := by rw [force, Real.sin_two_mul]; ring
      _ = 0 := hforce
  have hzero : c+cos t = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) hsin)
  have he : (fun y => c+cos y) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [show ∀ᶠ y in 𝓝 t, interaction c y ≤ interaction c t from hm] with y hy
    change (c+cos y)^2 ≤ (c+cos t)^2 at hy
    rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hy
    exact sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg _))
  have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he
  exact hsin (neg_eq_zero.mp (((Real.hasDerivAt_cos t).const_add c).unique h0))

private theorem not_antipodal_scalar_max {c t : ℝ} (hc : 1 ≤ c) (ht : cos t = -1) :
    ¬ IsLocalMax (interaction c) t := by
  intro hm
  obtain ⟨ε, hε, hloc⟩ := Metric.eventually_nhds_iff.mp
    (show ∀ᶠ y in 𝓝 t, interaction c y ≤ interaction c t from hm)
  let δ := min (ε/2) (π/2)
  have hd : 0 < δ := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hdε : δ ≤ ε/2 := min_le_left _ _
  have hdπ : δ ≤ π/2 := min_le_right _ _
  have h1 : cos δ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_rfl : (0 : ℝ) ≤ 0)
      (show δ ≤ π by linarith [Real.pi_pos]) hd
  have hsin : sin t = 0 := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inr ht)
  have hcos : cos (t+δ) = -cos δ := by simp [Real.cos_add, ht, hsin]
  have he : dist (t+δ) t < ε := by
    rw [Real.dist_eq, show t+δ-t=δ by ring, abs_of_pos hd]
    linarith
  have hh := hloc he
  unfold interaction at hh
  rw [ht, hcos] at hh
  have hp := mul_pos (show 0 < 1-cos δ by linarith) (show 0 < 2*c-cos δ-1 by linarith)
  nlinarith

/-- Exact classification of the scalar interaction's local maxima. -/
theorem scalar_local_max_iff {c t : ℝ} (hc : -1 < c) :
    IsLocalMax (interaction c) t ↔ cos t = 1 ∨ (c < 1 ∧ cos t = -1) := by
  constructor
  · intro hm
    rcases Real.sin_eq_zero_iff_cos_eq.mp (sin_zero_at_scalar_max hm) with ha | ha
    · exact Or.inl ha
    · exact Or.inr ⟨lt_of_not_ge (fun h => not_antipodal_scalar_max h ha hm), ha⟩
  · intro h
    have hcont : Continuous (fun y => c+cos y) := continuous_const.add Real.continuous_cos
    rcases h with ha | ⟨hc', ha⟩
    · have hpos : 0 < c+cos t := by rw [ha]; linarith
      filter_upwards [hcont.continuousAt.eventually_const_lt hpos] with y hy
      change (c+cos y)^2 ≤ (c+cos t)^2
      rw [ha]
      exact pow_le_pow_left₀ hy.le (by linarith [Real.cos_le_one y]) 2
    · have hneg : c+cos t < 0 := by rw [ha]; linarith
      filter_upwards [hcont.continuousAt.eventually_lt_const hneg] with y hy
      change (c+cos y)^2 ≤ (c+cos t)^2
      have hle : -(c+cos y) ≤ -(c+cos t) := by rw [ha]; linarith [Real.neg_one_le_cos y]
      simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr hy.le) hle 2

section Classification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem block_shift_local_interaction (c : ℝ) (w θ : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hm : IsLocalMax (energy c w) θ) {i j : ι}
    (hdist : Circle.exp (θ i) ≠ Circle.exp (θ j))
    (hphases : ∀ k, Circle.exp (θ k) = Circle.exp (θ i) ∨ Circle.exp (θ k) = Circle.exp (θ j)) :
    IsLocalMax (interaction c) (θ i-θ j) := by
  classical
  let d := θ i-θ j
  let A (k : ι) := Circle.exp (θ k) = Circle.exp (θ i)
  let path (t : ℝ) (k : ι) := θ k + if A k then t-d else 0
  have hpath : path d = θ := by
    funext k
    simp [path]
  have hcont : Continuous path := by
    refine continuous_pi fun k => ?_
    by_cases hk : A k
    · simp only [path, if_pos hk]
      fun_prop
    · simpa [path, hk] using (continuous_const : Continuous (fun _ : ℝ => θ k))
  have hloc : IsLocalMax (energy c w) (path d) := hpath.symm ▸ hm
  have hl := hloc.comp_continuous (hcont.continuousAt (x := d))
  have hA : A i := rfl
  have hB : ¬ A j := hdist.symm
  have hcross (t : ℝ) (k l : ι) (hk : A k) (hl : ¬ A l) :
      interaction c (path t k-path t l) = interaction c t := by
    have he := sub_same_phase hk ((hphases l).resolve_left hl)
    apply interaction_same_phase c
    simp only [path, if_pos hk, if_neg hl, add_zero]
    rw [show θ k+(t-d)-θ l = (θ k-θ l)+(t-d) by ring, Circle.exp_add, he]
    change Circle.exp d * Circle.exp (t-d) = Circle.exp t
    rw [← Circle.exp_add, show d+(t-d)=t by ring]
  have hsame (t : ℝ) (k l : ι) (h : A k ↔ A l) :
      path t k-path t l = θ k-θ l := by
    by_cases hk : A k
    · simp only [path, if_pos hk, if_pos (h.mp hk)]
      ring
    · simp [path, hk, mt h.mpr hk]
  filter_upwards [show ∀ᶠ t in 𝓝 d, energy c w (path t) ≤ energy c w (path d) from hl] with t ht
  rw [hpath] at ht
  change interaction c t ≤ interaction c d
  by_contra! hgt
  have hpair (k l : ι) : interaction c (θ k-θ l) ≤ interaction c (path t k-path t l) := by
    by_cases hk : A k <;> by_cases hl : A l
    · rw [hsame t k l (iff_of_true hk hl)]
    · rw [hcross t k l hk hl]
      have hh := hcross d k l hk hl
      rw [hpath] at hh
      rw [hh]
      exact hgt.le
    · rw [show θ k-θ l = -(θ l-θ k) by ring, interaction_even,
        show path t k-path t l = -(path t l-path t k) by ring, interaction_even,
        hcross t l k hl hk]
      have hh := hcross d l k hl hk
      rw [hpath] at hh
      rw [hh]
      exact hgt.le
    · rw [hsame t k l (iff_of_false hk hl)]
  have hpair_strict : interaction c (θ i-θ j) < interaction c (path t i-path t j) := by
    rw [hcross t i j hA hB]
    exact hgt
  have hwle (k l : ι) := mul_le_mul_of_nonneg_left (hpair k l)
    (mul_nonneg (hw k).le (hw l).le)
  have hwlt := mul_lt_mul_of_pos_left hpair_strict (mul_pos (hw i) (hw j))
  have hrow :=
    Finset.sum_lt_sum (s := (Finset.univ : Finset ι)) (fun l _ => hwle i l)
      ⟨j, Finset.mem_univ j, hwlt⟩
  have htotal : energy c w θ < energy c w (path t) := by
    unfold energy
    exact Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum (fun l _ => hwle k l))
      ⟨i, Finset.mem_univ i, hrow⟩
  exact (not_lt_of_ge ht) htotal

private theorem cos_one_of_same_phase {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    cos (a-b) = 1 := by
  calc
    cos (a-b) = cos (b-b) := cos_same_phase (sub_same_phase h rfl)
    _ = 1 := by simp

/-- All local maxima for positive weights and parameters c > -1.
The cosine condition describes equal phases and, when c < 1, antipodal phases. -/
theorem local_max_iff (c : ℝ) (w θ : ι → ℝ) (hc : -1 < c) (hw : ∀ i, 0 < w i) :
    IsLocalMax (energy c w) θ ↔
      ∀ i j, cos (θ i-θ j) = 1 ∨ (c < 1 ∧ cos (θ i-θ j) = -1) := by
  constructor
  · intro hm i j
    by_cases he : Circle.exp (θ i) = Circle.exp (θ j)
    · exact Or.inl (cos_one_of_same_phase he)
    · have htwo (k : ι) : Circle.exp (θ k) = Circle.exp (θ i) ∨
          Circle.exp (θ k) = Circle.exp (θ j) := by
        have hor := at_most_two_phases c w θ hc hw hm i j k
        rcases hor.resolve_left he with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      exact scalar_local_max_iff hc |>.mp (block_shift_local_interaction c w θ hw hm he htwo)
  · intro hp
    have hpair (ij : ι × ι) : ∀ᶠ y : ι → ℝ in 𝓝 θ,
        interaction c (y ij.1-y ij.2) ≤ interaction c (θ ij.1-θ ij.2) := by
      have hh := (scalar_local_max_iff hc).mpr (hp ij.1 ij.2)
      have hct : Continuous (fun y : ι → ℝ => y ij.1-y ij.2) := by fun_prop
      exact hh.comp_continuous (g := fun y : ι → ℝ => y ij.1-y ij.2) (b := θ) hct.continuousAt
    have hall : ∀ᶠ y : ι → ℝ in 𝓝 θ, ∀ ij ∈ Finset.univ, _ :=
      (Finset.eventually_all (Finset.univ : Finset (ι × ι))).mpr (fun ij _ => hpair ij)
    filter_upwards [hall] with y hy
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hy (i,j) (Finset.mem_univ _)) (mul_nonneg (hw i).le (hw j).le)))

/-- The original parameter permits only fully aligned phases. -/
theorem original_parameter (w θ : ι → ℝ) (hw : ∀ i, 0 < w i) :
    IsLocalMax (energy 1 w) θ ↔ ∀ i j, cos (θ i-θ j) = 1 := by
  simpa using local_max_iff 1 w θ (by norm_num) hw

end Classification

section OriginalSum

variable {n : ℕ}

/-- The unordered-pair sum in the MathOverflow question. -/
noncomputable def pairEnergy (c : ℝ) (w θ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
    w i*w j*interaction c (θ i-θ j)

private noncomputable def diagonal (c : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, w i*w i*interaction c 0

theorem energy_eq_pairEnergy (c : ℝ) (w θ : Fin n → ℝ) :
    energy c w θ = pairEnergy c w θ + pairEnergy c w θ + diagonal c w := by
  classical
  let a (i j : Fin n) := w i*w j*interaction c (θ i-θ j)
  have hs (i j : Fin n) : a i j = a j i := by
    dsimp [a]
    rw [show θ i-θ j = -(θ j-θ i) by ring, interaction_even]
    ring
  have he (i j : Fin n) : a i j =
      (if i < j then a i j else 0) + (if j < i then a i j else 0) + (if i = j then a i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp
    · simp [h, h.ne', not_lt_of_ge h.le]
  have hd : (∑ i : Fin n, ∑ j : Fin n, if i = j then a i j else 0) = diagonal c w := by
    simp [diagonal, a]
  have ht : (∑ i : Fin n, ∑ j : Fin n, if j < i then a i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then a i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
  calc
    energy c w θ = ∑ i, ∑ j, a i j := rfl
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ((if i < j then a i j else 0) + (if j < i then a i j else 0) + (if i = j then a i j else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [ht, hd]
      unfold pairEnergy
      simp only [Finset.sum_filter, a]

/-- Classification for the stated, unordered-pair energy. -/
theorem pair_local_max_iff (c : ℝ) (w θ : Fin n → ℝ) (hc : -1 < c) (hw : ∀ i, 0 < w i) :
    IsLocalMax (pairEnergy c w) θ ↔
      ∀ i j, cos (θ i-θ j) = 1 ∨ (c < 1 ∧ cos (θ i-θ j) = -1) := by
  rw [← local_max_iff c w θ hc hw]
  constructor
  · intro h
    filter_upwards [show ∀ᶠ x in 𝓝 θ, pairEnergy c w x ≤ pairEnergy c w θ from h]
      with x hx
    change energy c w x ≤ energy c w θ
    rw [energy_eq_pairEnergy, energy_eq_pairEnergy]
    linarith
  · intro h
    filter_upwards [show ∀ᶠ x in 𝓝 θ, energy c w x ≤ energy c w θ from h]
      with x hx
    rw [energy_eq_pairEnergy, energy_eq_pairEnergy] at hx
    change pairEnergy c w x ≤ pairEnergy c w θ
    linarith

/-- The original problem has exactly the synchronized local maxima. -/
theorem original_local_maxima (θ : Fin n → ℝ) :
    IsLocalMax (pairEnergy 1 (fun _ => 1)) θ ↔
      ∀ i j, ∃ k : ℤ, θ i-θ j = 2*π*k := by
  rw [pair_local_max_iff 1 (fun _ => 1) θ (by norm_num) (fun _ => by norm_num)]
  simp only [lt_irrefl, false_and, or_false, Real.cos_eq_one_iff]
  constructor
  · intro h i j
    obtain ⟨k, hk⟩ := h i j
    exact ⟨k, hk.symm.trans (by ring)⟩
  · intro h i j
    obtain ⟨k, hk⟩ := h i j
    exact ⟨k, (by ring : (k : ℝ)*(2*π) = 2*π*k).trans hk.symm⟩

end OriginalSum


section Torus

variable {n : ℕ}

private noncomputable def angleLift (θ : Fin n → ℝ) : Fin n → Real.Angle := fun i => θ i

private theorem angle_coe_surjective : Function.Surjective ((↑) : ℝ → Real.Angle) := by
  intro a
  exact ⟨a.toReal, Real.Angle.coe_toReal a⟩

private theorem angleLift_continuous : Continuous (angleLift (n := n)) := by
  exact Continuous.piMap (fun _ => Real.Angle.continuous_coe)

private theorem angleLift_open : IsOpenMap (angleLift (n := n)) := by
  exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (.of_forall fun _ => angle_coe_surjective)

/-- The unordered-pair energy directly on the quotient torus. -/
noncomputable def angleEnergy (c : ℝ) (w : Fin n → ℝ) (θ : Fin n → Real.Angle) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
    w i*w j*(c+Real.Angle.cos (θ i-θ j))^2

private theorem angleEnergy_lift (c : ℝ) (w θ : Fin n → ℝ) :
    angleEnergy c w (angleLift θ) = pairEnergy c w θ := by
  simp only [angleEnergy, pairEnergy, angleLift, ← Real.Angle.coe_sub, Real.Angle.cos_coe, interaction]

private theorem angle_local_max_lift (c : ℝ) (w θ : Fin n → ℝ) :
    IsLocalMax (angleEnergy c w) (angleLift θ) ↔ IsLocalMax (pairEnergy c w) θ := by
  change (∀ᶠ y in 𝓝 (angleLift θ), angleEnergy c w y ≤ angleEnergy c w (angleLift θ)) ↔ _
  rw [← angleLift_open.map_nhds_eq angleLift_continuous.continuousAt]
  change (∀ᶠ y in 𝓝 θ, angleEnergy c w (angleLift y) ≤ angleEnergy c w (angleLift θ)) ↔ _
  simp only [angleEnergy_lift]
  rfl

/-- The weighted classification on the quotient torus. -/
theorem angle_local_max_iff (c : ℝ) (w : Fin n → ℝ) (φ : Fin n → Real.Angle)
    (hc : -1 < c) (hw : ∀ i, 0 < w i) :
    IsLocalMax (angleEnergy c w) φ ↔
      ∀ i j, Real.Angle.cos (φ i-φ j) = 1 ∨
        (c < 1 ∧ Real.Angle.cos (φ i-φ j) = -1) := by
  let θ : Fin n → ℝ := fun i => (φ i).toReal
  have he : angleLift θ = φ := funext fun i => Real.Angle.coe_toReal (φ i)
  rw [← he, angle_local_max_lift, pair_local_max_iff c w θ hc hw]
  simp only [angleLift, ← Real.Angle.coe_sub, Real.Angle.cos_coe]

/-- In the original problem, every local maximum on the torus is aligned. -/
theorem original_torus_local_maxima (φ : Fin n → Real.Angle) :
    IsLocalMax (angleEnergy 1 (fun _ => 1)) φ ↔ ∀ i j, φ i = φ j := by
  let θ : Fin n → ℝ := fun i => (φ i).toReal
  have he : angleLift θ = φ := funext fun i => Real.Angle.coe_toReal (φ i)
  rw [← he, angle_local_max_lift, original_local_maxima]
  simp only [angleLift, Real.Angle.angle_eq_iff_two_pi_dvd_sub]

end Torus

#print axioms TorusLocalMaxima.no_three_downward_roots
#print axioms TorusLocalMaxima.at_most_two_phases
#print axioms TorusLocalMaxima.scalar_local_max_iff
#print axioms TorusLocalMaxima.pair_local_max_iff
#print axioms TorusLocalMaxima.angle_local_max_iff
#print axioms TorusLocalMaxima.original_torus_local_maxima

end TorusLocalMaxima
