import Mathlib

open Set Filter Topology

/-!
A rational sequence with its real limit is a point of a metrizable group.
The kernel of the limit map acts by translations. The orbit space is the
real line, while continuous paths in the original group are constant.
-/

namespace RealOrbitWithoutLifting

private def convergent : AddSubgroup (ℝ × (ℕ → ℚ)) where
  carrier := {x | Tendsto (fun n => (x.2 n : ℝ)) atTop (𝓝 x.1)}
  zero_mem' := by
    change Tendsto (fun _ : ℕ => ((0 : ℚ) : ℝ)) atTop (𝓝 (0 : ℝ))
    simp
  add_mem' := by
    intro a b ha hb
    change Tendsto (fun n => ((a.2 n + b.2 n : ℚ) : ℝ)) atTop (𝓝 (a.1 + b.1))
    simpa only [Rat.cast_add] using ha.add hb
  neg_mem' := by
    intro a ha
    change Tendsto (fun n => ((-a.2 n : ℚ) : ℝ)) atTop (𝓝 (-a.1))
    simpa only [Rat.cast_neg] using ha.neg

private abbrev X := Multiplicative convergent

private def value : X →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd x.toAdd.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev G := value.ker

private def realValue (x : X) : ℝ := (value x).toAdd

private theorem value_continuous : Continuous realValue :=
  continuous_fst.comp continuous_subtype_val

private noncomputable def approximation (r : ℝ) : ℕ → ℚ :=
  (Real.exists_seq_rat_strictMono_tendsto r).choose

private theorem approximation_limit (r : ℝ) :
    Tendsto (fun n => (approximation r n : ℝ)) atTop (𝓝 r) :=
  (Real.exists_seq_rat_strictMono_tendsto r).choose_spec.2.2

private noncomputable def represent (r : ℝ) : X :=
  Multiplicative.ofAdd ⟨(r, approximation r), approximation_limit r⟩

private theorem orbit_exact (a b : X) :
    a ∈ MulAction.orbit G b ↔ realValue a = realValue b := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    have hk : value (g : X) = 1 := g.property
    have ha : value a = value b := by
      rw [← hg]
      change value ((g : X) * b) = _
      rw [map_mul, hk, one_mul]
    exact congrArg Multiplicative.toAdd ha
  · intro h
    have heq : value a = value b := h
    have hk : a * b⁻¹ ∈ value.ker := by
      change value (a * b⁻¹) = 1
      rw [map_mul, map_inv, heq, mul_inv_cancel]
    exact ⟨⟨a * b⁻¹, hk⟩, inv_mul_cancel_right _ _⟩

private abbrev Orbit := Quotient (MulAction.orbitRel G X)

private def project : X → Orbit := Quotient.mk _

private def descended : Orbit → ℝ :=
  Quotient.lift realValue (fun a b h => (orbit_exact a b).mp (MulAction.orbitRel_apply.mp h))

private theorem project_fiber {a b : X} (h : realValue a = realValue b) :
    project a = project b :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ((orbit_exact a b).mpr h))

private noncomputable def splice (x : X) (r : ℝ) (k : ℕ) : X :=
  Multiplicative.ofAdd ⟨(r, fun i => if i < k then x.toAdd.val.2 i else approximation r i), by
    apply (approximation_limit r).congr'
    filter_upwards [eventually_ge_atTop k] with i hi
    simp [not_lt.mpr hi]⟩

private theorem splice_converges {x : X} {r : ℕ → ℝ}
    (h : Tendsto r atTop (𝓝 (realValue x))) :
    Tendsto (fun k => splice x (r k) k) atTop (𝓝 x) := by
  change Tendsto (fun k => (splice x (r k) k).toAdd) atTop (𝓝 x.toAdd)
  apply tendsto_subtype_rng.mpr
  apply Tendsto.prodMk_nhds h
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  change x.toAdd.val.2 i = (if i < k then x.toAdd.val.2 i else approximation (r k) i)
  rw [if_pos hk]

private theorem project_cont : Continuous project := continuous_quotient_mk'

private theorem quotient_section_cont : Continuous (fun r => project (represent r)) := by
  apply continuous_iff_seqContinuous.mpr
  intro r l h
  have hg : Tendsto (fun k => project (splice (represent l) (r k) k)) atTop
      (𝓝 (project (represent l))) :=
    project_cont.continuousAt.tendsto.comp (splice_converges h)
  apply hg.congr'
  exact Eventually.of_forall (fun k => project_fiber rfl)

private theorem any_path_constant (f : C(unitInterval, X)) (t u : unitInterval) : f t = f u := by
  have hcoords (n : ℕ) : (f t).toAdd.val.2 n = (f u).toAdd.val.2 n := by
    let g (s : unitInterval) := (f s).toAdd.val.2 n
    have hg : Continuous g :=
      (continuous_apply n).comp (continuous_snd.comp (continuous_subtype_val.comp f.continuous))
    exact (isPreconnected_range hg).subsingleton ⟨t, rfl⟩ ⟨u, rfl⟩
  have hseq : (f t).toAdd.val.2 = (f u).toAdd.val.2 := funext hcoords
  have ht := (f t).toAdd.property
  have hu := (f u).toAdd.property
  change Tendsto (fun n => ((f t).toAdd.val.2 n : ℝ)) atTop (𝓝 (f t).toAdd.val.1) at ht
  change Tendsto (fun n => ((f u).toAdd.val.2 n : ℝ)) atTop (𝓝 (f u).toAdd.val.1) at hu
  rw [← hseq] at hu
  exact Subtype.ext (Prod.ext (tendsto_nhds_unique ht hu) hseq)

theorem main :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : TopologicalSpace X) (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousSMul G X),
      (∀ x : X, IsClosed (MulAction.orbit G x)) ∧
      ∃ p : C(unitInterval, Quotient (MulAction.orbitRel G X)),
        ¬ ∃ lift : C(unitInterval, X),
          ∀ t, Quotient.mk (MulAction.orbitRel G X) (lift t) = p t := by
  have metrizable : TopologicalSpace.MetrizableSpace X := by
    let : MetricSpace (ℕ → ℚ) := PiCountable.metricSpace
    change TopologicalSpace.MetrizableSpace {x : ℝ × (ℕ → ℚ) // x ∈ convergent}
    infer_instance
  refine ⟨G, X, inferInstance, inferInstance, inferInstance, inferInstance, metrizable,
    inferInstance, inferInstance, ?_, ?_⟩
  · intro x
    have ho : MulAction.orbit G x = realValue ⁻¹' {realValue x} := by
      ext y
      exact orbit_exact y x
    rw [ho]
    exact isClosed_singleton.preimage value_continuous
  · let p : C(unitInterval, Orbit) :=
      ⟨fun t => project (represent (t : ℝ)), quotient_section_cont.comp continuous_subtype_val⟩
    refine ⟨p, ?_⟩
    rintro ⟨f, hf⟩
    have heq : p 0 = p 1 := by
      rw [← hf 0, ← hf 1, any_path_constant f 0 1]
    have hr := congrArg descended heq
    change (0 : ℝ) = 1 at hr
    exact zero_ne_one hr

end RealOrbitWithoutLifting
