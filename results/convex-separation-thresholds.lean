import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Sharp thresholds for convex separation

Source: https://math.stackexchange.com/questions/5152664/convex-separation

A norm is represented by a seminorm with zero kernel. The dual norm is represented
by the attained maximum of a linear functional on the closed unit ball, which
agrees with the dual norm in finite dimension by compactness and symmetry.
-/

namespace ConvexSeparation

open Set

def HasDualNorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (f : E →ₗ[ℝ] ℝ) (M : ℝ) : Prop :=
  IsGreatest (f '' {x | p x ≤ 1}) M

def UniformGuarantee (θ ε R : ℝ) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (pA pB : Seminorm ℝ E) (f : E →ₗ[ℝ] ℝ) (M : ℝ),
    (∀ x, pA x = 0 → x = 0) → (∀ x, pB x = 0 → x = 0) →
    pA ≤ pB → HasDualNorm pB f 1 → HasDualNorm pA f M → R ≤ M →
    ∃ x, pB x = 1 ∧ pA x ≤ ε ∧ θ ≤ f x

/-- Every linear functional on a finite-dimensional normed space attains its
dual norm on the closed unit ball. -/
theorem dualNorm_attained {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) (f : E →ₗ[ℝ] ℝ) (hp : ∀ x, p x = 0 → x = 0) :
    ∃ M, HasDualNorm p f M := by
  let n : AddGroupNorm E := { p.toAddGroupSeminorm with eq_zero_of_map_eq_zero' := hp }
  let _ : NormedAddCommGroup E := n.toNormedAddCommGroup
  let _ : NormedSpace ℝ E := { ‹Module ℝ E› with
    norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  have hball : {x | p x ≤ 1} = Metric.closedBall (0 : E) 1 := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    rfl
  have hc : IsCompact {x | p x ≤ 1} := by
    rw [hball]
    exact isCompact_closedBall (0 : E) 1
  exact (hc.image f.continuous_of_finiteDimensional).exists_isGreatest ⟨f 0, 0, by simp, rfl⟩

private theorem linear_le_norm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (f : E →ₗ[ℝ] ℝ) (hdef : ∀ x, p x = 0 → x = 0)
    (hf : HasDualNorm p f 1) (x : E) : f x ≤ p x := by
  by_cases hz : p x = 0
  · simp [hdef x hz]
  have hp : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hz)
  let y := (p x)⁻¹ • x
  have hy : p y ≤ 1 := by
    simp [y, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hp, hz]
  have hfy : f y ≤ 1 := hf.2 ⟨y, hy, rfl⟩
  calc
    f x = p x * f y := by simp [y, smul_eq_mul, hz]
    _ ≤ p x * 1 := mul_le_mul_of_nonneg_left hfy hp.le
    _ = p x := mul_one _

private theorem sufficient {θ ε R : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hθε : θ ≤ ε) (hR : 1 / ε ≤ R) : UniformGuarantee θ ε R := by
  intro E _ _ _ pA pB f M _ hB hAB hfB hfA hRM
  obtain ⟨u, hu, hfu⟩ := hfB.1
  obtain ⟨v, hv, hfv⟩ := hfA.1
  have huA : pA u ≤ 1 := (hAB u).trans hu
  have hεM : 1 ≤ ε * M := by
    have h := (div_le_iff₀ hε).mp (hR.trans hRM)
    linarith
  have hM1 : 1 ≤ M := by
    by_contra! hsmall
    have h := mul_lt_mul_of_pos_left hsmall hε
    linarith
  let z (t : ℝ) : E := ε • ((1 - t) • u + t • v)
  have hcont : Continuous (fun t : ℝ => pB (z t)) := by
    let _ : SeminormedAddCommGroup E := pB.toAddGroupSeminorm.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ E := { ‹Module ℝ E› with
      norm_smul_le := fun a x => (map_smul_eq_mul pB a x).le }
    change Continuous (fun t : ℝ => ‖z t‖)
    dsimp [z]
    fun_prop
  have hzero : pB (z 0) ≤ 1 := by
    have hu' : pB u ≤ 1 := hu
    simpa [z, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hε] using
      (mul_le_mul_of_nonneg_left hu' hε.le).trans (by simpa using hε1.le)
  have hone : 1 ≤ pB (z 1) := by
    have hv' : M ≤ pB v := hfv ▸ linear_le_norm pB f hB hfB v
    simpa [z, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hε] using
      hεM.trans (mul_le_mul_of_nonneg_left hv' hε.le)
  have htarget : (1 : ℝ) ∈ Icc (pB (z 0)) (pB (z 1)) := ⟨hzero, hone⟩
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn htarget
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hvA : pA v ≤ 1 := hv
  have hseg : pA ((1 - t) • u + t • v) ≤ 1 := calc
    _ ≤ pA ((1 - t) • u) + pA (t • v) := map_add_le_add pA _ _
    _ = (1 - t) * pA u + t * pA v := by
      simp [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ht', abs_of_nonneg ht.1]
    _ ≤ (1 - t) * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left huA ht')
      (mul_le_mul_of_nonneg_left hvA ht.1)
    _ = 1 := by ring
  refine ⟨z t, hzt, ?_, hθε.trans ?_⟩
  · change pA (ε • ((1 - t) • u + t • v)) ≤ ε
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hε]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hseg hε.le
  · have hval : (1 : ℝ) ≤ (1 - t) * 1 + t * M := by
      nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hM1)]
    change ε ≤ f (ε • ((1 - t) • u + t • v))
    rw [map_smul, map_add, map_smul, map_smul, hfu, hfv]
    simpa only [smul_eq_mul, mul_one] using mul_le_mul_of_nonneg_left hval hε.le

private noncomputable def scalarNorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) : Seminorm ℝ E := (normSeminorm ℝ ℝ).comp f

@[simp] private theorem scalarNorm_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (x : E) : scalarNorm f x = |f x| := by
  simp [scalarNorm, Real.norm_eq_abs]

private noncomputable def cubeNorm : Seminorm ℝ (ℝ × ℝ) :=
  scalarNorm (LinearMap.fst ℝ ℝ ℝ) ⊔ scalarNorm (LinearMap.snd ℝ ℝ ℝ)

@[simp] private theorem cubeNorm_apply (x : ℝ × ℝ) : cubeNorm x = max |x.1| |x.2| := by
  simp [cubeNorm, Seminorm.sup_apply]

private noncomputable def stripNorm (d L : ℝ) : Seminorm ℝ (ℝ × ℝ) :=
  scalarNorm ((1 + d)⁻¹ • (LinearMap.fst ℝ ℝ ℝ - d • LinearMap.snd ℝ ℝ ℝ)) ⊔
  scalarNorm (L⁻¹ • LinearMap.snd ℝ ℝ ℝ)

private theorem stripNorm_apply {d L : ℝ} (hd : 0 ≤ d) (hL : 0 < L) (x : ℝ × ℝ) :
    stripNorm d L x = max (|x.1 - d * x.2| / (1 + d)) (|x.2| / L) := by
  have hd1 : 0 < 1 + d := by linarith
  simp [stripNorm, Seminorm.sup_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hL), abs_of_pos (inv_pos.mpr hd1), div_eq_mul_inv, mul_comm]

private theorem cubeNorm_definite (x : ℝ × ℝ) (hx : cubeNorm x = 0) : x = 0 := by
  rw [cubeNorm_apply] at hx
  have h1 : |x.1| ≤ 0 := hx ▸ le_max_left _ _
  have h2 : |x.2| ≤ 0 := hx ▸ le_max_right _ _
  exact Prod.ext (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
    (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _)))

private theorem above_epsilon {θ ε R : ℝ} (hε : 0 < ε) (hθε : ε < θ)
    (hR : 1 ≤ R) : ¬ UniformGuarantee θ ε R := by
  intro h
  let d := (θ - ε) / (2 * (1 + ε))
  have hd : 0 < d := div_pos (sub_pos.mpr hθε) (by linarith)
  let L := 1 + R / d
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (div_nonneg (zero_le_one.trans hR) hd.le)
  have hL : 0 < L := by linarith
  have hd1 : 0 < 1 + d := by linarith
  let f := LinearMap.fst ℝ ℝ ℝ
  have hAdef (x : ℝ × ℝ) (hx : stripNorm d L x = 0) : x = 0 := by
    rw [stripNorm_apply hd.le hL] at hx
    have hy' : |x.2| / L ≤ 0 := hx ▸ le_max_right _ _
    have hy : |x.2| ≤ 0 := by simpa using (div_le_iff₀ hL).mp hy'
    have hy0 : x.2 = 0 := abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))
    have hx' : |x.1 - d * x.2| / (1 + d) ≤ 0 := hx ▸ le_max_left _ _
    rw [div_le_iff₀ hd1, zero_mul, hy0, mul_zero, sub_zero] at hx'
    exact Prod.ext (abs_eq_zero.mp (le_antisymm hx' (abs_nonneg _))) hy0
  have hAB : stripNorm d L ≤ cubeNorm := by
    intro x
    rw [stripNorm_apply hd.le hL, cubeNorm_apply, max_le_iff, div_le_iff₀ hd1,
      div_le_iff₀ hL]
    let m := max |x.1| |x.2|
    have hm : 0 ≤ m := (abs_nonneg x.1).trans (le_max_left _ _)
    constructor
    · have htri : |x.1 - d * x.2| ≤ |x.1| + d * |x.2| := by
        simpa only [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos hd] using
          abs_add_le x.1 (-(d * x.2))
      have hsum := add_le_add (le_max_left |x.1| |x.2|)
        (mul_le_mul_of_nonneg_left (le_max_right |x.1| |x.2|) hd.le)
      exact htri.trans (hsum.trans_eq (by ring))
    · exact (le_max_right _ _).trans (by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hL1)])
  have hfB : HasDualNorm cubeNorm f 1 := by
    refine ⟨⟨(1, 0), ?_, rfl⟩, ?_⟩
    · show cubeNorm (1, 0) ≤ 1
      simp
    · rintro _ ⟨x, hx, rfl⟩
      change cubeNorm x ≤ 1 at hx
      rw [cubeNorm_apply] at hx
      exact (le_abs_self x.1).trans ((le_max_left _ _).trans hx)
  let M := 1 + d + d * L
  have hfA : HasDualNorm (stripNorm d L) f M := by
    refine ⟨⟨(M, L), ?_, rfl⟩, ?_⟩
    · show stripNorm d L (M, L) ≤ 1
      rw [stripNorm_apply hd.le hL, max_le_iff]
      constructor
      · rw [show M - d * L = 1 + d by dsimp [M]; ring, abs_of_pos hd1, div_self hd1.ne']
      · rw [abs_of_pos hL, div_self hL.ne']
    · rintro _ ⟨x, hx, rfl⟩
      change stripNorm d L x ≤ 1 at hx
      rw [stripNorm_apply hd.le hL, max_le_iff, div_le_iff₀ hd1, div_le_iff₀ hL,
        one_mul, one_mul] at hx
      change x.1 ≤ M
      have hleft := (le_abs_self (x.1 - d * x.2)).trans hx.1
      have hright := mul_le_mul_of_nonneg_left ((le_abs_self x.2).trans hx.2) hd.le
      dsimp [M]
      linarith
  have hRM : R ≤ M := by
    have hmul : d * (R / d) = R := by field_simp
    dsimp [M, L]
    linarith only [hmul, hd, show d * (1 + R / d) = d + d * (R / d) by ring]
  obtain ⟨x, hxB, hxA, hfx⟩ := h (stripNorm d L) cubeNorm f M hAdef cubeNorm_definite hAB hfB hfA hRM
  have hy : x.2 ≤ 1 := calc
    x.2 ≤ |x.2| := le_abs_self _
    _ ≤ max |x.1| |x.2| := le_max_right _ _
    _ = 1 := (cubeNorm_apply x).symm.trans hxB
  rw [stripNorm_apply hd.le hL, max_le_iff, div_le_iff₀ hd1] at hxA
  have hu := (le_abs_self (x.1 - d * x.2)).trans hxA.1
  have hdval : d * (1 + ε) = (θ - ε) / 2 := by
    dsimp [d]
    field_simp
  have hbound : x.1 ≤ ε * (1 + d) + d := by
    linarith only [hu, mul_le_mul_of_nonneg_left hy hd.le]
  change θ ≤ x.1 at hfx
  nlinarith only [hfx, hbound, hθε, hdval]

private theorem below_threshold {θ ε R : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R) (hRlt : R < 1 / ε) : ¬ UniformGuarantee θ ε R := by
  intro h
  let M := (R + 1 / ε) / 2
  have hRM : R ≤ M := by dsimp [M]; linarith
  have hM1 : 1 ≤ M := hR.trans hRM
  have hM0 : 0 < M := by linarith
  have hMlt : M < 1 / ε := by dsimp [M]; linarith
  let f : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let pB := scalarNorm f
  let pA := scalarNorm (M⁻¹ • f)
  have hB (x : ℝ) : pB x = |x| := by simp [pB, f]
  have hA (x : ℝ) : pA x = |x| / M := by
    simp [pA, f, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM0), div_eq_mul_inv, mul_comm]
  have hAdef (x : ℝ) (hx : pA x = 0) : x = 0 := by
    rw [hA, div_eq_zero_iff] at hx
    exact abs_eq_zero.mp (hx.resolve_right hM0.ne')
  have hBdef (x : ℝ) (hx : pB x = 0) : x = 0 := abs_eq_zero.mp ((hB x).symm.trans hx)
  have hAB : pA ≤ pB := by
    intro x
    rw [hA, hB, div_le_iff₀ hM0]
    exact le_mul_of_one_le_right (abs_nonneg _) hM1
  have hfB : HasDualNorm pB f 1 := by
    refine ⟨⟨1, ?_, rfl⟩, ?_⟩
    · show pB 1 ≤ 1
      simp [hB]
    · rintro _ ⟨x, hx, rfl⟩
      change pB x ≤ 1 at hx
      exact (le_abs_self x).trans ((hB x).symm ▸ hx)
  have hfA : HasDualNorm pA f M := by
    refine ⟨⟨M, ?_, rfl⟩, ?_⟩
    · show pA M ≤ 1
      simp [hA, abs_of_pos hM0, hM0.ne']
    · rintro _ ⟨x, hx, rfl⟩
      change pA x ≤ 1 at hx
      rw [hA, div_le_iff₀ hM0, one_mul] at hx
      exact (le_abs_self x).trans hx
  obtain ⟨x, hxB, hxA, _⟩ := h pA pB f M hAdef hBdef hAB hfB hfA hRM
  rw [hB] at hxB
  rw [hA, hxB, div_le_iff₀ hM0] at hxA
  have hlt := (lt_div_iff₀ hε).mp hMlt
  linarith only [hxA, hlt]

/-- The uniform guarantee holds exactly for the stated two thresholds. -/
theorem classification {θ ε R : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hR : 1 ≤ R) :
    UniformGuarantee θ ε R ↔ θ ≤ ε ∧ 1 / ε ≤ R := by
  constructor
  · intro h
    exact ⟨le_of_not_gt (fun ht => above_epsilon hε ht hR h),
      le_of_not_gt (fun hr => below_threshold hε hR hr h)⟩
  · rintro ⟨hθε, hr⟩
    exact sufficient hε hε1 hθε hr

#print axioms dualNorm_attained
#print axioms classification

end ConvexSeparation
