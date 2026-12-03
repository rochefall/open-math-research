import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Erdos982NearCircle

/-- If the squared distances of an outsider repeat every chord length of an
even regular polygon twice, its farthest distance exceeds the diameter. -/
theorem even_regular_far {m r c : ℝ} (hm : 4 ≤ m) (hr : 0 < r)
    (hr2 : r ^ 2 = 1 + 4 / m) (hc : 1 - 2 / m ≤ c) :
    4 < 1 + r ^ 2 + 2 * r * c := by
  have hm0 : 0 < m := by linarith
  have h4m : 0 < 4 / m := by positivity
  have hr1 : 1 < r := by
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hr.le).mp
    rw [hr2]
    linarith
  have htwo : 2 / m ≤ 1 / 2 := by
    apply (div_le_iff₀ hm0).mpr
    linarith
  have hcpos : 0 < c := by linarith
  calc
    4 = 1 + r ^ 2 + 2 * (1 - 2 / m) := by rw [hr2]; ring
    _ ≤ 1 + r ^ 2 + 2 * c := by linarith
    _ < 1 + r ^ 2 + 2 * r * c := by
      have h := mul_lt_mul_of_pos_right hr1 hcpos
      linarith

/-- Squared distance to a vertex adjacent to the missing vertex of an odd
regular polygon exceeds the square of its largest chord. -/
theorem missing_vertex_far {m r c D : ℝ} (hm : 0 < m) (hr : r = 1 + 2 / m)
    (hc : 1 - 4 / (m + 1) ≤ c) (hD : D ≤ 4 - 4 / (m + 1) ^ 2) :
    D < 1 + r ^ 2 + 2 * r * c := by
  have hm1 : 0 < m + 1 := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  calc
    D ≤ 4 - 4 / (m + 1) ^ 2 := hD
    _ < (4 - 4 / (m + 1) ^ 2) + 4 / (m ^ 2 * (m + 1) ^ 2) := by
      exact lt_add_of_pos_right _ (by positivity)
    _ = 1 + r ^ 2 + 2 * r * (1 - 4 / (m + 1)) := by
      rw [hr]
      field_simp [hm.ne', hm1.ne']
      ring
    _ ≤ 1 + r ^ 2 + 2 * r * c := by
      gcongr

/-- For an outsider at distance two from the vertex opposite the inserted
midpoint, a neighboring vertex has distance beyond the chord lengths of
the original odd regular polygon. -/
theorem inserted_midpoint_far {c s x y : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s) (hs2 : s ^ 2 = 1 - c ^ 2)
    (hx0 : 0 ≤ x) (hx : x ≤ (1 + c) / 2)
    (hy : 0 ≤ y) (hy2 : y ^ 2 = 4 - (x + 1) ^ 2) :
    2 + 2 * c < 4 - 2 * x * (1 - (2 * c ^ 2 - 1)) + 2 * y * (2 * s * c) := by
  let x₀ : ℝ := (1 + c) / 2
  let y₀ : ℝ := Real.sqrt ((1 - c) * (7 + c)) / 2
  have h1c : 0 < 1 - c := by linarith
  have h7c : 0 < 7 + c := by linarith
  have hxle : x ≤ x₀ := hx
  have hx₀ : 0 ≤ x₀ := by dsimp [x₀]; positivity
  have hy₀ : 0 ≤ y₀ := by dsimp [y₀]; positivity
  have hy₀sq : y₀ ^ 2 = (1 - c) * (7 + c) / 4 := by
    dsimp [y₀]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hy₀alt : y₀ ^ 2 = 4 - (x₀ + 1) ^ 2 := by
    rw [hy₀sq]
    dsimp [x₀]
    ring
  have hyle : y₀ ≤ y := by
    apply (sq_le_sq₀ hy₀ hy).mp
    rw [hy₀alt, hy2]
    apply sub_le_sub_left
    apply (sq_le_sq₀ (by positivity : 0 ≤ x + 1) (by positivity : 0 ≤ x₀ + 1)).mpr
    linarith only [hxle]
  have hprod : (1 - c) * (c + 2) < 2 * y₀ * s := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    calc
      ((1 - c) * (c + 2)) ^ 2 = (1 - c) ^ 2 * (c + 2) ^ 2 := by ring
      _ < (1 - c) ^ 2 * ((7 + c) * (1 + c)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        nlinarith
      _ = (2 * y₀ * s) ^ 2 := by
        rw [mul_pow, mul_pow, hy₀sq, hs2]
        ring
  have hcos : 0 ≤ 1 - (2 * c ^ 2 - 1) := by nlinarith
  calc
    2 + 2 * c < 2 + 2 * c + (2 * c) * (2 * y₀ * s - (1 - c) * (c + 2)) := by
      exact lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr hprod))
    _ = 4 - 2 * x₀ * (1 - (2 * c ^ 2 - 1)) + 2 * y₀ * (2 * s * c) := by
      dsimp [x₀]
      ring
    _ ≤ 4 - 2 * x * (1 - (2 * c ^ 2 - 1)) + 2 * y * (2 * s * c) := by
      have hl := mul_le_mul_of_nonneg_right hxle hcos
      have hr := mul_le_mul_of_nonneg_right hyle (show 0 ≤ 2 * s * c by positivity)
      linarith only [hl, hr]

/-- Moving from an interior point of a diameter disk toward one endpoint
increases its squared distance from the other endpoint. -/
theorem diameter_segment_strict {a x y t : ℝ} (hxa : x < a) (ht : 0 < t)
    (hdisk : y ^ 2 ≤ x * (a - x)) :
    x ^ 2 + y ^ 2 < (x + t * (a - x)) ^ 2 + (y - t * y) ^ 2 := by
  have hproj : 0 ≤ x * (a - x) - y ^ 2 := sub_nonneg.mpr hdisk
  have ha : 0 < a - x := sub_pos.mpr hxa
  have hsum : 0 < (a - x) ^ 2 + y ^ 2 := by positivity
  calc
    x ^ 2 + y ^ 2
      < x ^ 2 + y ^ 2 + (2 * t * (x * (a - x) - y ^ 2) +
          t ^ 2 * ((a - x) ^ 2 + y ^ 2)) := by
        exact lt_add_of_pos_right _ (by positivity)
    _ = (x + t * (a - x)) ^ 2 + (y - t * y) ^ 2 := by ring

#print axioms diameter_segment_strict
#print axioms even_regular_far
#print axioms missing_vertex_far
#print axioms inserted_midpoint_far

end Erdos982NearCircle
