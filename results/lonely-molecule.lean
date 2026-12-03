import Mathlib.NumberTheory.WellApproximable
import Mathlib.Tactic

/-!
# A periodic counterexample for the lonely molecule question

The position of a reflected coordinate is the norm of its phase on the
circle of circumference two. For nine planar particles, take velocities
`(1+2j, 2+2j)` for `j = 0,...,8`. If their initial phases are sufficiently
close to those of particle zero, that particle is never at distance `1/3`
from every other particle.
-/

namespace LonelyMolecule

abbrev Phase := AddCircle (2 : ℝ)

local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

def baseVelocity (axis : Fin 2) : ℝ := (axis.val : ℝ) + 1

def phase (initial : Fin 9 → Fin 2 → Phase) (particle : Fin 9) (axis : Fin 2)
    (time : ℝ) : Phase :=
  initial particle axis + ((baseVelocity axis*time : ℝ) : Phase) +
    particle.val • ((2*time : ℝ) : Phase)

/-- The phase formula corresponds to the straight-line velocity before reflection. -/
theorem phase_eq_linear (initial : Fin 9 → Fin 2 → Phase) (particle : Fin 9)
    (axis : Fin 2) (time : ℝ) :
    phase initial particle axis time = initial particle axis +
      (((baseVelocity axis + 2*(particle.val : ℝ))*time : ℝ) : Phase) := by
  have h : (baseVelocity axis + 2*(particle.val : ℝ))*time =
      baseVelocity axis*time + particle.val • (2*time) := by
    rw [nsmul_eq_mul]
    ring
  rw [phase, h, AddCircle.coe_add, AddCircle.coe_nsmul, add_assoc]

noncomputable def position (initial : Fin 9 → Fin 2 → Phase) (particle : Fin 9)
    (axis : Fin 2) (time : ℝ) : ℝ := ‖phase initial particle axis time‖

/-- A neighbor stays within the proposed radius at every time. -/
theorem particle_zero_never_lonely (initial : Fin 9 → Fin 2 → Phase)
    (near : ∀ (j : Fin 9) (axis : Fin 2), ‖initial j axis - initial 0 axis‖ ≤ 1/100)
    (time : ℝ) :
    ∃ j : Fin 9, j ≠ 0 ∧
      (position initial j 0 time-position initial 0 0 time)^2 +
        (position initial j 1 time-position initial 0 1 time)^2 < (1/3 : ℝ)^2 := by
  obtain ⟨k, hk, hsmall⟩ := AddCircle.exists_norm_nsmul_le ((2*time : ℝ) : Phase)
    (n := 8) (by omega)
  let j : Fin 9 := ⟨k, by have := hk.2; omega⟩
  have j_ne : j ≠ 0 := by
    intro h
    have hz := congrArg Fin.val h
    have hp := hk.1
    change k = 0 at hz
    omega
  have coord (axis : Fin 2) :
      |position initial j axis time - position initial 0 axis time| ≤ (1/100 : ℝ)+2/9 := by
    have diff : phase initial j axis time-phase initial 0 axis time =
        (initial j axis-initial 0 axis) + k • ((2*time : ℝ) : Phase) := by
      unfold phase
      change initial j axis + ((baseVelocity axis*time : ℝ) : Phase) + k • ((2*time : ℝ) : Phase) -
        (initial 0 axis + ((baseVelocity axis*time : ℝ) : Phase) + 0 • ((2*time : ℝ) : Phase)) = _
      simp only [zero_nsmul, add_zero]
      abel
    unfold position
    calc
      _ ≤ ‖phase initial j axis time-phase initial 0 axis time‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖initial j axis-initial 0 axis‖+‖k • ((2*time : ℝ) : Phase)‖ := by
        rw [diff]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add (near j axis) (by norm_num at hsmall ⊢; exact hsmall)
  have squared (x : ℝ) (hx : |x| ≤ (1/100 : ℝ)+2/9) : x^2 ≤ ((1/100 : ℝ)+2/9)^2 := by
    obtain ⟨hl, hr⟩ := abs_le.mp hx
    nlinarith [mul_nonneg (show 0 ≤ (1/100 : ℝ)+2/9-x by linarith)
      (show 0 ≤ (1/100 : ℝ)+2/9+x by linarith)]
  exact ⟨j, j_ne, by linarith [squared _ (coord 0), squared _ (coord 1)]⟩

noncomputable def reflect (x : ℝ) : ℝ := ‖(x : Phase)‖

private theorem same_reflection {x y : ℝ} (h : reflect x = reflect y) :
    (∃ k : ℤ, x-y = 2*(k : ℝ)) ∨ (∃ k : ℤ, x+y = 2*(k : ℝ)) := by
  change ‖(x : Phase)‖ = ‖(y : Phase)‖ at h
  rw [AddCircle.norm_eq, AddCircle.norm_eq] at h
  let a := round ((2 : ℝ)⁻¹*x)
  let b := round ((2 : ℝ)⁻¹*y)
  change |x-(a : ℝ)*2| = |y-(b : ℝ)*2| at h
  have hsq : (x-(a : ℝ)*2)^2 = (y-(b : ℝ)*2)^2 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr h
  have hf : ((x-(a : ℝ)*2)-(y-(b : ℝ)*2))*((x-(a : ℝ)*2)+(y-(b : ℝ)*2))=0 := by
    nlinarith
  rcases mul_eq_zero.mp hf with hdiff | hsum
  · left
    refine ⟨a-b, ?_⟩
    push_cast
    linarith
  · right
    refine ⟨a+b, ?_⟩
    push_cast
    linarith

/-- This periodic pair has no collision, even though its speeds are integral. -/
theorem no_pair_collision (t : ℝ) :
    ¬ (reflect (1/4+t) = reflect (1/4+3*t) ∧
      reflect (1/4+2*t) = reflect (3/4+4*t)) := by
  rintro ⟨hx,hy⟩
  rcases same_reflection hx with ⟨k,hkx⟩ | ⟨k,hkx⟩ <;>
    rcases same_reflection hy with ⟨l,hly⟩ | ⟨l,hly⟩
  · have h : (1 : ℝ) = 4*(k : ℝ)-4*(l : ℝ) := by linarith
    exact (by omega : (1 : ℤ) ≠ 4*k-4*l) (by exact_mod_cast h)
  · have h : (1 : ℝ) = 6*(k : ℝ)+2*(l : ℝ) := by linarith
    exact (by omega : (1 : ℤ) ≠ 6*k+2*l) (by exact_mod_cast h)
  · have h : (1 : ℝ) = -4*(k : ℝ)-8*(l : ℝ) := by linarith
    exact (by omega : (1 : ℤ) ≠ -4*k-8*l) (by exact_mod_cast h)
  · have h : (1 : ℝ) = -12*(k : ℝ)+8*(l : ℝ) := by linarith
    exact (by omega : (1 : ℤ) ≠ -12*k+8*l) (by exact_mod_cast h)

@[fun_prop] private theorem continuous_reflect : Continuous reflect := by
  exact (AddCircle.continuous_mk' (2 : ℝ)).norm

private theorem periodic_reflect (origin : ℝ) (speed : ℤ) :
    Function.Periodic (fun t : ℝ => reflect (origin+(speed : ℝ)*t)) 2 := by
  intro t
  have h : origin+(speed : ℝ)*(t+2) = origin+(speed : ℝ)*t+speed • (2 : ℝ) := by
    rw [zsmul_eq_mul]
    ring
  simp [reflect, h]

/-- The same pair remains a positive distance apart, uniformly in time. -/
theorem pair_uniform_separation : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ,
    ε ≤ (reflect (1/4+t)-reflect (1/4+3*t))^2 +
      (reflect (1/4+2*t)-reflect (3/4+4*t))^2 := by
  let distSq (t : ℝ) := (reflect (1/4+t)-reflect (1/4+3*t))^2 +
    (reflect (1/4+2*t)-reflect (3/4+4*t))^2
  have hcont : Continuous distSq := by
    unfold distSq
    fun_prop
  have hper : Function.Periodic distSq 2 := by
    intro t
    unfold distSq
    have h1 : reflect (1/4+(t+2)) = reflect (1/4+t) := by
      simpa using periodic_reflect (1/4) 1 t
    have h2 : reflect (1/4+2*(t+2)) = reflect (1/4+2*t) := by
      simpa using periodic_reflect (1/4) 2 t
    have h3 : reflect (1/4+3*(t+2)) = reflect (1/4+3*t) := by
      simpa using periodic_reflect (1/4) 3 t
    have h4 : reflect (3/4+4*(t+2)) = reflect (3/4+4*t) := by
      simpa using periodic_reflect (3/4) 4 t
    rw [h1, h2, h3, h4]
  have hp (t : ℝ) : 0 < distSq t := by
    unfold distSq
    by_contra h
    have hx : (reflect (1/4+t)-reflect (1/4+3*t))^2 = 0 := by
      nlinarith [sq_nonneg (reflect (1/4+t)-reflect (1/4+3*t)),
        sq_nonneg (reflect (1/4+2*t)-reflect (3/4+4*t))]
    have hy : (reflect (1/4+2*t)-reflect (3/4+4*t))^2 = 0 := by
      nlinarith [sq_nonneg (reflect (1/4+2*t)-reflect (3/4+4*t))]
    have hx' := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hx
    have hy' := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hy
    exact no_pair_collision t ⟨sub_eq_zero.mp hx', sub_eq_zero.mp hy'⟩
  have nonempty : (Set.Icc (0 : ℝ) 2).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn nonempty hcont.continuousOn
  refine ⟨distSq t₀, hp t₀, ?_⟩
  intro t
  obtain ⟨u, hu, htu⟩ := hper.exists_mem_Ico₀ (by norm_num) t
  change distSq t₀ ≤ distSq t
  rw [htu]
  exact hmin ⟨hu.1, hu.2.le⟩

end LonelyMolecule
