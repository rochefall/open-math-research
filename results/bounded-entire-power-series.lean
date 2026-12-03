import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Polynomial.Eval.SMul

open Filter Set MeasureTheory Polynomial
open scoped Topology BigOperators Interval

namespace BoundedEntireSeries

noncomputable def taylorPolynomial (a : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  ∑ n ∈ Finset.range N, C (a n) * X ^ n

noncomputable def series (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, a n * x ^ n

private theorem abs_summable_of_everywhere (a : ℕ → ℝ)
    (h : ∀ x : ℝ, Summable (fun n => a n * x ^ n)) (r : ℝ) :
    Summable (fun n => |a n| * |r| ^ n) := by
  let R := |r| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let q := |r| / R
  have hq : 0 ≤ q := div_nonneg (abs_nonneg _) hR.le
  have hql : q < 1 := (div_lt_one hR).2 (by dsimp [R]; linarith)
  have hRq : R * q = |r| := by dsimp [q]; field_simp
  have ht := (h R).tendsto_atTop_zero.norm
  have hb := ht.eventually_lt_const (u := (1 : ℝ)) (by simp)
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hq hql) ?_
  filter_upwards [hb] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    |a n| * |r| ^ n = ‖a n * R ^ n‖ * q ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hR, mul_assoc, ← mul_pow, hRq]
    _ ≤ q ^ n := mul_le_of_le_one_left (pow_nonneg hq _) hn.le

/-- The integral of the polynomial on the symmetric interval, computed from its coefficients. -/
noncomputable def moment (r : ℝ) (p : ℝ[X]) : ℝ :=
  p.sum fun k c => c * ((r ^ (k+1) - (-r) ^ (k+1)) / ((k : ℝ)+1))

noncomputable def test (a : ℕ → ℝ) (r : ℝ) (m N : ℕ) : ℝ :=
  moment r ((taylorPolynomial a N) ^ (2*m))

theorem moment_eq_integral (r : ℝ) (p : ℝ[X]) :
    moment r p = ∫ x in -r..r, p.eval x := by
  simp only [moment, Polynomial.eval_eq_sum, Polynomial.sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow]
  · intro k _
    exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _

private theorem continuous_series (a : ℕ → ℝ)
    (hs : ∀ r : ℝ, Summable (fun n => |a n| * |r| ^ n)) :
    Continuous (series a) := by
  rw [continuous_iff_continuousAt]
  intro x
  let r : ℝ := |x| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hx : x ∈ Ioo (-r) r := by
    exact ⟨by dsimp [r]; linarith [neg_abs_le x], by dsimp [r]; linarith [le_abs_self x]⟩
  have hh : ContinuousOn (series a) (Icc (-r) r) := by
    refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn) (hs r) ?_
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) _) (abs_nonneg _)
  exact hh.continuousAt (Icc_mem_nhds hx.1 hx.2)

private theorem tendsto_integral_taylor_powers (a : ℕ → ℝ)
    (hs : ∀ r : ℝ, Summable (fun n => |a n| * |r| ^ n)) (u v : ℝ) (d : ℕ) :
    Tendsto (fun N => ∫ x in u..v, (taylorPolynomial a N).eval x ^ d) atTop
      (𝓝 (∫ x in u..v, series a x ^ d)) := by
  let r : ℝ := max |u| |v|
  let A : ℝ := ∑' n, |a n| * |r| ^ n
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A^d)
    (.of_forall fun N => ((taylorPolynomial a N).continuous.pow _).aestronglyMeasurable)
    (.of_forall fun N => .of_forall fun x hx => ?_)
    (continuous_const.intervalIntegrable _ _) (.of_forall fun x _ => ?_)
  · have hxr : |x| ≤ |r| := by
      have hu : |u| ≤ r := le_max_left _ _
      have hv : |v| ≤ r := le_max_right _ _
      have hx' : x ∈ uIcc u v := uIoc_subset_uIcc hx
      exact (abs_le.mpr
        ⟨(le_min (abs_le.mp hu).1 (abs_le.mp hv).1).trans hx'.1,
          hx'.2.trans (max_le (abs_le.mp hu).2 (abs_le.mp hv).2)⟩).trans (le_abs_self r)
    have hbound : |(taylorPolynomial a N).eval x| ≤ A := by
      simp only [taylorPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      calc
        |∑ i ∈ Finset.range N, a i * x^i| ≤ ∑ i ∈ Finset.range N, |a i*x^i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range N, |a i| * |r|^i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxr _) (abs_nonneg _)
        _ ≤ A := Summable.sum_le_tsum _ (fun _ _ => by positivity) (hs r)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hbound _
  · have hxs : Summable (fun n => a n * x^n) := by
      apply Summable.of_norm
      simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using hs x
    have ht := hxs.hasSum.tendsto_sum_nat.pow d
    simpa only [taylorPolynomial, series, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using ht

theorem tendsto_test (a : ℕ → ℝ) (hs : ∀ r : ℝ, Summable (fun n => |a n| * |r| ^ n))
    (r : ℝ) (m : ℕ) :
    Tendsto (fun N => test a r m N) atTop (𝓝 (∫ x in -r..r, series a x ^ (2*m))) := by
  simpa only [test, moment_eq_integral, Polynomial.eval_pow] using
    tendsto_integral_taylor_powers a hs (-r) r (2*m)

private theorem moment_bound_iff (f : ℝ → ℝ) (hf : Continuous f) {B : ℝ} (hB : 0 < B) :
    (∀ x, |f x| ≤ B) ↔
      ∀ m : ℕ, 0 < m → (∫ x in -(m : ℝ)..(m : ℝ), f x ^ (2*m)) ≤ 2*(m : ℝ) * B^(2*m) := by
  have heven (m : ℕ) : Even (2*m) := ⟨m, two_mul m⟩
  have hpow (m : ℕ) (x : ℝ) : |f x|^(2*m) = f x^(2*m) := by
    rw [← abs_pow, abs_of_nonneg ((heven m).pow_nonneg _)]
  constructor
  · intro h m _
    let r : ℝ := m
    have hr : 0 ≤ r := Nat.cast_nonneg _
    calc
      (∫ x in -r..r, f x ^ (2*m)) ≤ ∫ _ in -r..r, B^(2*m) :=
        intervalIntegral.integral_mono_on (by linarith) ((hf.pow _).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun x _ => by
            rw [← hpow m x]
            exact pow_le_pow_left₀ (abs_nonneg _) (h x) _
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  · intro h x
    by_contra! hbad
    let L := (B+|f x|)/2
    have hBL : B < L := by dsimp [L]; linarith
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf.abs.continuousAt
      (|f x| - L) (by dsimp [L]; linarith)
    have hloc (y : ℝ) (hy : y ∈ Icc (x-δ/2) (x+δ/2)) : L ≤ |f y| := by
      have hd : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hh := hclose hd
      rw [Real.dist_eq, abs_lt] at hh
      linarith [hh.1]
    have hratio : 1 < L/B := (lt_div_iff₀ hB).2 (by simpa using hBL)
    have ht : Tendsto (fun m : ℕ => (m : ℝ)/(L/B)^m) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hratio
    have hradius : ∀ᶠ m : ℕ in atTop, |x|+δ+1 ≤ (m : ℝ) :=
      (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) _
    obtain ⟨m, hm, hmr, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (hradius.and (ht.eventually_lt_const (half_pos hδ)))).exists
    let r : ℝ := m
    have hl : -r ≤ x-δ/2 := by dsimp [r]; linarith [neg_abs_le x]
    have hu : x+δ/2 ≤ r := by dsimp [r]; linarith [le_abs_self x]
    have hlarge : 2*r < δ*(L/B)^m := by
      have hs := (div_lt_iff₀ (pow_pos (zero_lt_one.trans hratio) m)).1 hsmall
      dsimp [r]
      linarith
    have hlarge' := hlarge.trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio.le (show m ≤ 2*m by omega)) hδ.le)
    have hmul : 2*r*B^(2*m) < δ*L^(2*m) := by
      rw [div_pow, ← mul_div_assoc] at hlarge'
      exact (lt_div_iff₀ (pow_pos hB _)).1 hlarge'
    have hgap : δ*L^(2*m) ≤ ∫ y in (x-δ/2)..(x+δ/2), f y^(2*m) := by
      rw [← show (∫ _ in (x-δ/2)..(x+δ/2), L^(2*m)) = δ*L^(2*m) by
        rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
        ((hf.pow _).intervalIntegrable _ _) fun y hy => by
          rw [← hpow m y]
          exact pow_le_pow_left₀ (hB.le.trans hBL.le) (hloc y hy) _
    have hpart : (∫ y in (x-δ/2)..(x+δ/2), f y^(2*m)) ≤ ∫ y in -r..r, f y^(2*m) :=
      intervalIntegral.integral_mono_interval hl (by linarith) hu
        (.of_forall fun y => (heven m).pow_nonneg _) ((hf.pow _).intervalIntegrable _ _)
    exact (not_lt_of_ge (hgap.trans (hpart.trans (h m hm)))) hmul

/-- Boundedness is equivalent to eventual upper bounds on finite coefficient tests. -/
theorem moment_coefficient_criterion (a : ℕ → ℝ)
    (h : ∀ x : ℝ, Summable (fun n => a n * x^n)) :
    (∃ B : ℝ, ∀ x, |series a x| ≤ B) ↔
      ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 0 < m →
        ∀ᶠ N in atTop, test a m m N ≤ 2*(m : ℝ) * B^(2*m) := by
  have hs := abs_summable_of_everywhere a h
  constructor
  · rintro ⟨M, hM⟩
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    let B := M+1
    have hB : 0 < B := by dsimp [B]; linarith
    refine ⟨B, hB, fun m hm => ?_⟩
    let r : ℝ := m
    have hr : 0 < r := Nat.cast_pos.mpr hm
    have hh : (∫ x in -r..r, series a x^(2*m)) ≤ 2*r * M^(2*m) := by
      calc
        (∫ x in -r..r, series a x^(2*m)) ≤ ∫ _ in -r..r, M^(2*m) :=
          intervalIntegral.integral_mono_on (by linarith)
            (((continuous_series a hs).pow _).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun x _ => by
              have hb : Even (2*m) := ⟨m, two_mul m⟩
              rw [← abs_of_nonneg (hb.pow_nonneg (series a x)), abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hM x) _
        _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
    have hlt := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (show M < B by dsimp [B]; linarith) hM0 (show 2*m ≠ 0 by omega))
      (show 0 < 2*r by positivity)
    exact ((tendsto_test a hs r m).eventually_lt_const (hh.trans_lt hlt)).mono fun _ he => he.le
  · rintro ⟨B, hB, hh⟩
    refine ⟨B, (moment_bound_iff _ (continuous_series a hs) hB).2 ?_⟩
    intro m hm
    exact le_of_tendsto (tendsto_test a hs m m) (hh m hm)


/-- An interval increment of the antiderivative, evaluated using a finite coefficient sum. -/
noncomputable def linearTest (a : ℕ → ℝ) (u v : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, a n * ((v^(n+1) - u^(n+1)) / ((n : ℝ)+1))

theorem tendsto_linearTest (a : ℕ → ℝ)
    (hs : ∀ r : ℝ, Summable (fun n => |a n| * |r| ^ n)) (u v : ℝ) :
    Tendsto (linearTest a u v) atTop (𝓝 (∫ x in u..v, series a x)) := by
  have h (N : ℕ) : linearTest a u v N = ∫ x in u..v, (taylorPolynomial a N).eval x := by
    simp only [linearTest, taylorPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_pow]
    · intro k _
      exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
  simpa only [pow_one, ← h] using tendsto_integral_taylor_powers a hs u v 1

private theorem pointwise_le_of_integral_le {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (h : ∀ u v : ℚ, u < v → (∫ x in (u : ℝ)..(v : ℝ), f x) ≤ B*((v : ℝ)-(u : ℝ))) :
    ∀ x, f x ≤ B := by
  intro x
  by_contra! hx
  let L := (B + f x)/2
  have hBL : B < L := by dsimp [L]; linarith
  have hLx : L < f x := by dsimp [L]; linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt (f x-L) (sub_pos.mpr hLx)
  obtain ⟨u, hu, hux⟩ := exists_rat_btwn (sub_lt_self x hδ)
  obtain ⟨v, hxv, hv⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
  have huv : (u : ℝ) < (v : ℝ) := hux.trans hxv
  have hlow : (∫ _ in (u : ℝ)..(v : ℝ), L) ≤ ∫ y in (u : ℝ)..(v : ℝ), f y := by
    refine intervalIntegral.integral_mono_on huv.le (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) fun y hy => ?_
    have hyx : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hh := hclose hyx
    rw [Real.dist_eq, abs_lt] at hh
    linarith [hh.1]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlow
  exact (not_lt_of_ge (hlow.trans (h u v (by exact_mod_cast huv))))
    (mul_lt_mul_of_pos_right hBL (sub_pos.mpr huv))

private theorem abs_le_of_abs_integral_le {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (h : ∀ u v : ℚ, u < v → |∫ x in (u : ℝ)..(v : ℝ), f x| ≤ B*((v : ℝ)-(u : ℝ))) :
    ∀ x, |f x| ≤ B := by
  have hpos := pointwise_le_of_integral_le hf (fun u v hlt => (le_abs_self _).trans (h u v hlt))
  have hneg := pointwise_le_of_integral_le hf.neg (B := B) (fun u v hlt => by
    change (∫ x in (u : ℝ)..(v : ℝ), -f x) ≤ _
    rw [intervalIntegral.integral_neg]
    exact (show -(∫ x in (u : ℝ)..(v : ℝ), f x) ≤ |∫ x in (u : ℝ)..(v : ℝ), f x| by
      rw [← abs_neg (∫ x in (u : ℝ)..(v : ℝ), f x)]
      exact le_abs_self _).trans (h u v hlt))
  intro x
  have hn : -f x ≤ B := hneg x
  exact abs_le.mpr ⟨by linarith, hpos x⟩

/-- A coefficient-only boundedness criterion with tests that are linear in the coefficients. -/
theorem linear_coefficient_criterion (a : ℕ → ℝ)
    (h : ∀ x : ℝ, Summable (fun n => a n * x^n)) :
    (∃ B : ℝ, ∀ x, |series a x| ≤ B) ↔
      ∃ B : ℝ, ∀ u v : ℚ, u < v →
        ∀ᶠ N in atTop, |linearTest a u v N| ≤ B*((v : ℝ)-(u : ℝ)) := by
  have hs := abs_summable_of_everywhere a h
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M+1, fun u v huv => ?_⟩
    have hgap : 0 < (v : ℝ)-(u : ℝ) := sub_pos.mpr (by exact_mod_cast huv)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (u : ℝ)) (b := (v : ℝ)) (f := series a) (C := M)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hM x)
    rw [Real.norm_eq_abs, abs_of_pos hgap] at hbound
    have hlt := hbound.trans_lt (mul_lt_mul_of_pos_right (lt_add_one M) hgap)
    exact ((tendsto_linearTest a hs u v).abs.eventually_lt_const hlt).mono fun _ hN => hN.le
  · rintro ⟨B, hB⟩
    refine ⟨B, abs_le_of_abs_integral_le (continuous_series a hs) ?_⟩
    intro u v huv
    exact le_of_tendsto (tendsto_linearTest a hs u v).abs (hB u v huv)

noncomputable def gaussian (z : ℂ) : ℂ := Complex.exp (-(z^2))

theorem gaussian_entire : Differentiable ℂ gaussian := by
  unfold gaussian
  fun_prop

theorem gaussian_real_bound (x : ℝ) : |Real.exp (-(x^2))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (sq_nonneg x)

theorem no_single_cosine (a : ℝ) (h : ℂ → ℂ) (hh : Differentiable ℂ h) :
    ¬ ∀ x : ℝ, Real.exp (-(x^2)) = (a : ℂ) * Complex.cos (h x) := by
  intro hr
  have ha : a ≠ 0 := by
    intro ha
    simpa [ha] using hr 0
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  let g : ℂ → ℂ := fun z => (a : ℂ) * Complex.cos (h z)
  have hg : Differentiable ℂ g := by
    unfold g
    fun_prop
  have hfq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), gaussian z = g z := by
    rw [Metric.nhdsWithin_basis_ball.frequently_iff]
    intro ε hε
    refine ⟨(↑(ε/2) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith
    · simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_ne_zero] using
        (half_pos hε).ne'
    · simpa only [gaussian, g, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow] using hr (ε/2)
  have heq : gaussian = g := by
    funext z
    have hga : AnalyticOnNhd ℂ gaussian univ := fun u _ => gaussian_entire.analyticAt u
    exact hga.eqOn_of_preconnected_of_frequently_eq
      (fun u _ => hg.analyticAt u) isPreconnected_univ (mem_univ (0 : ℂ)) hfq (mem_univ z)
  let w : ℂ := -(↑|a| : ℂ)
  have hw : w ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (abs_pos.mpr ha).ne')
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-Complex.log w) (show 0 < 2 by decide)
  have hvalue : gaussian z = w := by
    rw [gaussian, hz, neg_neg, Complex.exp_log hw]
  have hzn : z ≠ 0 := by
    intro hzero
    rw [hzero] at hvalue
    have hn := congrArg Complex.re hvalue
    simp [gaussian, w] at hn
    linarith [abs_nonneg a]
  have hgvalue : (a : ℂ) * Complex.cos (h z) = w := (congrFun heq z).symm.trans hvalue
  have hcos : Complex.cos (h z)^2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hac)
    calc
      (a : ℂ)^2 * Complex.cos (h z)^2 = ((a : ℂ) * Complex.cos (h z))^2 := (mul_pow _ _ _).symm
      _ = w^2 := by rw [hgvalue]
      _ = (a : ℂ)^2 * 1 := by simp [w, ← Complex.ofReal_pow, sq_abs]
  have hsin : Complex.sin (h z) = 0 := by
    have hsum := Complex.cos_sq_add_sin_sq (h z)
    rw [hcos, add_eq_left] at hsum
    by_contra hn
    exact pow_ne_zero 2 hn hsum
  have hderg : HasDerivAt g 0 z := by
    have h := ((Complex.hasDerivAt_cos (h z)).comp z (hh z).hasDerivAt).const_mul (a : ℂ)
    simpa [g, hsin, Function.comp_def] using h
  have hderf : HasDerivAt gaussian ((-2*z) * gaussian z) z := by
    have hy := (Complex.hasDerivAt_exp (-(z^2))).comp z
      (((hasDerivAt_id z).pow 2).neg)
    convert hy using 1 <;> first | rfl | simp [gaussian, id, mul_comm]
  have hgzn : g z ≠ 0 := (by simpa only [heq] using hvalue : g z = w).trans_ne hw
  rw [heq] at hderf
  exact mul_ne_zero (mul_ne_zero (by norm_num) hzn) hgzn (hderf.unique hderg)

#print axioms BoundedEntireSeries.linear_coefficient_criterion
#print axioms BoundedEntireSeries.moment_coefficient_criterion
#print axioms BoundedEntireSeries.gaussian_entire
#print axioms BoundedEntireSeries.gaussian_real_bound
#print axioms BoundedEntireSeries.no_single_cosine

end BoundedEntireSeries
