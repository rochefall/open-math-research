import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! The strict logarithmic distance inequality in the proof of MSE #5128694. -/

namespace BinomialLogVariance

open Set

/-- The quantile map from a sample of size `p` to size `q` has `a = p / q`. -/
noncomputable def transport (a x : ℝ) : ℝ :=
  -Real.log (1 - (1 - Real.exp (-x)) ^ a)

private noncomputable def slope (a t : ℝ) : ℝ :=
  a * t ^ a * (1 - t) / (t * (1 - t ^ a))

private theorem rpow_deriv {a t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u ^ a) (a * t ^ a / t) t := by
  simpa only [Real.rpow_sub_one ht.ne', mul_div_assoc] using
    (Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne'))

private theorem base_bounds {x : ℝ} (hx : 0 < x) :
    0 < 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) < 1 := by
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)),
    sub_lt_self _ (Real.exp_pos _)⟩

private theorem transport_deriv {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (transport a) (slope a (1 - Real.exp (-x))) x := by
  let t := 1 - Real.exp (-x)
  have ht : 0 < t := (base_bounds hx).1
  have ht1 : t < 1 := (base_bounds hx).2
  have hu : 0 < 1 - t ^ a := sub_pos.mpr (Real.rpow_lt_one ht.le ht1 ha)
  have hbase : HasDerivAt (fun z : ℝ => 1 - Real.exp (-z)) (Real.exp (-x)) x := by
    simpa using (((hasDerivAt_id x).neg.exp).const_sub 1)
  have hpower := (rpow_deriv (a := a) ht).comp x hbase
  have hlog := ((Real.hasDerivAt_log hu.ne').comp x (hpower.const_sub 1)).neg
  have he : Real.exp (-x) = 1 - t := by dsimp [t]; ring
  have hvalue : slope a t = -((1 - t ^ a)⁻¹ * (0 - (a * t ^ a / t * Real.exp (-x)))) := by
    rw [he, slope]
    field_simp [ht.ne', hu.ne']
    ring
  change HasDerivAt (transport a) (slope a t) x
  rw [hvalue]
  convert hlog using 1 <;> try rfl
  all_goals simp

private theorem slope_deriv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (slope a) (a * t ^ a * (t ^ a - (1 + a * (t - 1))) /
      (t ^ 2 * (1 - t ^ a) ^ 2)) t := by
  have hu : 0 < 1 - t ^ a := sub_pos.mpr (Real.rpow_lt_one ht.le ht1 ha)
  have hp := rpow_deriv (a := a) ht
  have hId := hasDerivAt_id t
  have hnum := (hp.const_mul a).mul (hId.const_sub 1)
  have hden := hId.mul (hp.const_sub 1)
  convert hnum.div hden (mul_ne_zero ht.ne' hu.ne') using 1 <;> try rfl
  simp only [Pi.mul_apply, id_eq]
  field_simp [ht.ne', hu.ne']
  ring

private theorem slope_strictAnti {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictAntiOn (slope a) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro t ht
    exact (slope_deriv ha ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    rw [(slope_deriv ha ht.1 ht.2).deriv]
    have hu : 0 < 1 - t ^ a := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 ha)
    have hlin : t ^ a < 1 + a * (t - 1) := by
      have h := rpow_one_add_lt_one_add_mul_self
        (s := t - 1) (by linarith [ht.1]) (by linarith [ht.2]) ha ha1
      rwa [show 1 + (t - 1) = t by ring] at h
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos ha (Real.rpow_pos_of_pos ht.1 _)) (sub_neg.mpr hlin))
      (mul_pos (pow_pos ht.1 _) (pow_pos hu _))

private theorem transport_continuous {a : ℝ} (ha : 0 < a) :
    ContinuousOn (transport a) (Ici 0) := by
  intro x hx
  have hb : 0 ≤ 1 - Real.exp (-x) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have hb1 : 1 - Real.exp (-x) < 1 := sub_lt_self _ (Real.exp_pos _)
  have hu : 0 < 1 - (1 - Real.exp (-x)) ^ a :=
    sub_pos.mpr (Real.rpow_lt_one hb hb1 ha)
  have hbase : Continuous (fun z : ℝ => 1 - Real.exp (-z)) := by fun_prop
  have hpower := (Real.continuous_rpow_const ha.le).comp hbase
  exact (((continuous_const.sub hpower).continuousAt.log hu.ne').neg).continuousWithinAt

/-- The quantile map preserves the ordering and strictly contracts log distances. -/
theorem log_distance {a x y : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x) (hxy : x < y) :
    0 < Real.log (transport a y) - Real.log (transport a x) ∧
    Real.log (transport a y) - Real.log (transport a x) < Real.log y - Real.log x := by
  have hy : 0 < y := hx.trans hxy
  have hzero : transport a 0 = 0 := by simp [transport, Real.zero_rpow ha.ne']
  have hc := transport_continuous ha
  have hmono : StrictMonoOn (transport a) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc ?_
    intro z hz
    rw [interior_Ici] at hz
    rw [(transport_deriv ha hz).deriv, slope]
    obtain ⟨ht, ht1⟩ := base_bounds hz
    exact div_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos ht _)) (sub_pos.mpr ht1))
      (mul_pos ht (sub_pos.mpr (Real.rpow_lt_one ht.le ht1 ha)))
  have hfx : 0 < transport a x := by
    simpa only [hzero] using hmono (show (0 : ℝ) ∈ Ici 0 from by simp) hx.le hx
  have hfxy := hmono hx.le hy.le hxy
  have hfy := hfx.trans hfxy
  refine ⟨sub_pos.mpr (Real.log_lt_log hfx hfxy), ?_⟩
  obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_slope (transport a) hx
    (hc.mono (by intro z hz; exact hz.1))
    (fun z hz => (transport_deriv ha hz.1).differentiableAt.differentiableWithinAt)
  obtain ⟨v, hv, hdv⟩ := exists_deriv_eq_slope (transport a) hxy
    (hc.mono (by intro z hz; exact hx.le.trans hz.1))
    (fun z hz => (transport_deriv ha (hx.trans hz.1)).differentiableAt.differentiableWithinAt)
  have huv : u < v := hu.2.trans hv.1
  have hv0 : 0 < v := hx.trans hv.1
  have hbase : 1 - Real.exp (-u) < 1 - Real.exp (-v) :=
    sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg huv)) 1
  have hslopes := slope_strictAnti ha ha1
    (show 1 - Real.exp (-u) ∈ Ioo 0 1 from base_bounds hu.1)
    (show 1 - Real.exp (-v) ∈ Ioo 0 1 from base_bounds hv0) hbase
  rw [← (transport_deriv ha hu.1).deriv, ← (transport_deriv ha hv0).deriv,
    hdu, hdv, hzero, sub_zero, sub_zero] at hslopes
  have hcross := (div_lt_div_iff₀ (sub_pos.mpr hxy) hx).mp hslopes
  have hratio : transport a y / transport a x < y / x :=
    (div_lt_div_iff₀ hfx hx).mpr (by nlinarith only [hcross])
  have hlogs := Real.log_lt_log (div_pos hfy hfx) hratio
  simpa only [Real.log_div hfy.ne' hfx.ne', Real.log_div hy.ne' hx.ne'] using hlogs

#print axioms log_distance

end BinomialLogVariance
