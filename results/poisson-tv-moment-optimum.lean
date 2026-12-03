import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open scoped BigOperators Topology

namespace PoissonMomentOptimum

structure Law where
  mass : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : HasSum mass 1

noncomputable def mean (ν : Law) : ℝ := ∑' i : ℕ, (i : ℝ) * ν.mass i

noncomputable def common (μ ν : Law) (i : ℕ) : ℝ := min (μ.mass i) (ν.mass i)

noncomputable def tv (μ ν : Law) : ℝ := 1 - ∑' i, common μ ν i

noncomputable def score (K i : ℕ) : ℝ := min (i : ℝ) (K : ℝ)

noncomputable def clippedMean (μ : Law) (K : ℕ) : ℝ :=
  ∑' i, score K i * μ.mass i

private theorem common_nonneg (μ ν : Law) (i : ℕ) : 0 ≤ common μ ν i :=
  le_min (μ.nonneg i) (ν.nonneg i)

private theorem common_summable (μ ν : Law) : Summable (common μ ν) :=
  μ.total.summable.of_nonneg_of_le (common_nonneg μ ν) (fun _ => min_le_left _ _)

private theorem clipped_summable (μ : Law) (K : ℕ) :
    Summable (fun i => score K i * μ.mass i) := by
  refine (μ.total.summable.mul_left (K : ℝ)).of_nonneg_of_le (fun _ => ?_) (fun i => ?_)
  · exact mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (μ.nonneg _)
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (μ.nonneg i)

theorem tv_eq_half_l1 (μ ν : Law) :
    tv μ ν = (∑' i, |μ.mass i - ν.mass i|) / 2 := by
  have hf (i : ℕ) : |μ.mass i - ν.mass i| =
      μ.mass i + ν.mass i - 2 * common μ ν i := by
    rcases le_total (μ.mass i) (ν.mass i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), common, min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), common, min_eq_right h]
      ring
  simp_rw [hf]
  rw [Summable.tsum_sub (μ.total.summable.add ν.total.summable)
      ((common_summable μ ν).mul_left 2),
    Summable.tsum_add μ.total.summable ν.total.summable,
    μ.total.tsum_eq, ν.total.tsum_eq, tsum_mul_left, tv]
  ring

noncomputable def penalty (μ ν : Law) (K i : ℕ) : ℝ :=
  ((i : ℝ) - score K i) * ν.mass i +
    ((K : ℝ) - score K i) * (μ.mass i - common μ ν i) +
    score K i * (ν.mass i - common μ ν i)

private theorem penalty_parts_nonneg (μ ν : Law) (K i : ℕ) :
    0 ≤ ((i : ℝ) - score K i) * ν.mass i ∧
      0 ≤ ((K : ℝ) - score K i) * (μ.mass i - common μ ν i) ∧
      0 ≤ score K i * (ν.mass i - common μ ν i) := by
  exact ⟨mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (ν.nonneg i),
    mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr (min_le_left _ _)),
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sub_nonneg.mpr (min_le_right _ _))⟩

theorem penalty_nonneg (μ ν : Law) (K i : ℕ) : 0 ≤ penalty μ ν K i := by
  obtain ⟨h₁, h₂, h₃⟩ := penalty_parts_nonneg μ ν K i
  exact add_nonneg (add_nonneg h₁ h₂) h₃

private theorem penalty_summable (μ ν : Law) (K : ℕ)
    (hν : Summable (fun i : ℕ => (i : ℝ) * ν.mass i)) :
    Summable (penalty μ ν K) := by
  have he (i : ℕ) : penalty μ ν K i =
      (i : ℝ) * ν.mass i + (K : ℝ) * (μ.mass i - common μ ν i) - score K i * μ.mass i := by
    unfold penalty
    ring
  change Summable (fun i => penalty μ ν K i)
  simp_rw [he]
  exact (hν.add ((μ.total.summable.sub (common_summable μ ν)).mul_left (K : ℝ))).sub
    (clipped_summable μ K)

/-- The slack of the clipped-mean bound is a sum of three nonnegative terms at each atom. -/
theorem cutoff_certificate (μ ν : Law) (K : ℕ)
    (hν : Summable (fun i : ℕ => (i : ℝ) * ν.mass i)) :
    (∑' i, penalty μ ν K i) = mean ν + (K : ℝ) * tv μ ν - clippedMean μ K := by
  have he (i : ℕ) : penalty μ ν K i =
      (i : ℝ) * ν.mass i + (K : ℝ) * (μ.mass i - common μ ν i) - score K i * μ.mass i := by
    unfold penalty
    ring
  have hd := μ.total.summable.sub (common_summable μ ν)
  simp_rw [he]
  rw [Summable.tsum_sub (hν.add (hd.mul_left _)) (clipped_summable μ K),
    Summable.tsum_add hν (hd.mul_left _), tsum_mul_left,
    Summable.tsum_sub μ.total.summable (common_summable μ ν), μ.total.tsum_eq]
  rfl

theorem cutoff_lower_bound (μ ν : Law) {K : ℕ} (hK : 0 < K)
    (hν : Summable (fun i : ℕ => (i : ℝ) * ν.mass i)) :
    (clippedMean μ K - mean ν) / (K : ℝ) ≤ tv μ ν := by
  have h : 0 ≤ ∑' i, penalty μ ν K i := tsum_nonneg (penalty_nonneg μ ν K)
  rw [cutoff_certificate μ ν K hν] at h
  apply (div_le_iff₀ (Nat.cast_pos.mpr hK)).2
  linarith

/-- Equality in the lower bound forces truncation of the positive atoms at the cutoff. -/
theorem cutoff_rigidity (μ ν : Law) (K : ℕ)
    (hν : Summable (fun i : ℕ => (i : ℝ) * ν.mass i))
    (he : mean ν + (K : ℝ) * tv μ ν = clippedMean μ K) :
    (∀ i, K < i → ν.mass i = 0) ∧
      (∀ i, 0 < i → i < K → ν.mass i = μ.mass i) ∧
      (∀ i, 0 < i → ν.mass i ≤ μ.mass i) := by
  have hz (i : ℕ) : penalty μ ν K i = 0 := by
    have hs := (penalty_summable μ ν K hν).sum_le_tsum {i}
      (fun k _ => penalty_nonneg μ ν K k)
    rw [Finset.sum_singleton, cutoff_certificate μ ν K hν, he, sub_self] at hs
    exact le_antisymm hs (penalty_nonneg μ ν K i)
  constructor
  · intro i hi
    have hi' : (K : ℝ) < i := Nat.cast_lt.mpr hi
    obtain ⟨h₁, h₂, h₃⟩ := penalty_parts_nonneg μ ν K i
    have hprod : ((i : ℝ) - score K i) * ν.mass i = 0 := by
      have h := hz i
      unfold penalty at h
      linarith
    rw [score, min_eq_right hi'.le] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hi'.ne')
  · have hn (i : ℕ) (hi : 0 < i) : ν.mass i = common μ ν i := by
      have hp : 0 < score K i ∨ K = 0 := by
        rcases Nat.eq_zero_or_pos K with h | h
        · exact Or.inr h
        · exact Or.inl (lt_min (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr h))
      rcases hp with hp | hK
      · obtain ⟨h₁, h₂, h₃⟩ := penalty_parts_nonneg μ ν K i
        have hprod : score K i * (ν.mass i - common μ ν i) = 0 := by
          have h := hz i
          unfold penalty at h
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hp.ne')
      · have hpν : ν.mass i = 0 := by
          have h := hz i
          simpa [hK, penalty, score, min_eq_right (Nat.cast_nonneg i),
            (Nat.cast_pos.mpr hi).ne'] using h
        simp [common, hpν, min_eq_right (μ.nonneg i)]
    constructor
    · intro i hi hlt
      have hlt' : (i : ℝ) < K := Nat.cast_lt.mpr hlt
      obtain ⟨h₁, h₂, h₃⟩ := penalty_parts_nonneg μ ν K i
      have hprod : ((K : ℝ) - score K i) * (μ.mass i - common μ ν i) = 0 := by
        have h := hz i
        unfold penalty at h
        linarith
      rw [score, min_eq_left hlt'.le] at hprod
      exact (hn i hi).trans
        (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hlt'.ne'))).symm
    · intro i hi
      rw [hn i hi]
      exact min_le_left _ _

/-- A law with the specified cutoff profile realizes equality in the clipped-mean bound. -/
theorem cutoff_profile_optimal (μ ν : Law) (K : ℕ)
    (hν : Summable (fun i : ℕ => (i : ℝ) * ν.mass i))
    (hzero : μ.mass 0 ≤ ν.mass 0)
    (hkeep : ∀ i, 0 < i → i < K → ν.mass i = μ.mass i)
    (hcut : ∀ i, K < i → ν.mass i = 0)
    (hle : ∀ i, 0 < i → ν.mass i ≤ μ.mass i) :
    mean ν + (K : ℝ) * tv μ ν = clippedMean μ K := by
  have hz (i : ℕ) : penalty μ ν K i = 0 := by
    by_cases hi : i = 0
    · subst i
      simp [penalty, score, common, min_eq_left hzero]
    · have hip := Nat.pos_of_ne_zero hi
      have hc : common μ ν i = ν.mass i := min_eq_right (hle i hip)
      rcases lt_trichotomy i K with h | rfl | h
      · have h' : (i : ℝ) ≤ K := Nat.cast_le.mpr h.le
        simp [penalty, score, min_eq_left h', hc, hkeep i hip h]
      · simp [penalty, score, hc]
      · have h' : (K : ℝ) ≤ i := Nat.cast_le.mpr h.le
        simp [penalty, score, min_eq_right h', hc, hcut i h]
  have h := cutoff_certificate μ ν K hν
  simp only [hz, tsum_zero] at h
  linarith

/-- The polynomial that certifies the minimal factorial moment at a specified mean. -/
def momentPolynomial (j i : ℕ) : ℝ :=
  ((i : ℝ) - j) * ((i : ℝ) - j - 1)

theorem momentPolynomial_nonneg (j i : ℕ) : 0 ≤ momentPolynomial j i := by
  rcases le_or_gt i j with h | h
  · have h' : (i : ℝ) ≤ j := Nat.cast_le.mpr h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

theorem momentPolynomial_at_adjacent (j : ℕ) :
    momentPolynomial j j = 0 ∧ momentPolynomial j (j+1) = 0 := by
  constructor
  · simp [momentPolynomial]
  · push_cast [momentPolynomial]
    ring

theorem momentPolynomial_move (j a b : ℕ)
    (hab : a ≤ b) (habj : 2*j+1 ≤ a+b) : momentPolynomial j a ≤ momentPolynomial j b := by
  have ha : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have hh : 2*(j : ℝ)+1 ≤ (a : ℝ)+b := by exact_mod_cast habj
  have hprod : 0 ≤ ((b : ℝ)-a)*((a : ℝ)+b - 2*(j : ℝ)-1) :=
    mul_nonneg (sub_nonneg.mpr ha) (by linarith)
  unfold momentPolynomial
  nlinarith

/-- A move on four atoms that preserves the first two moments and total mass. -/
theorem four_atom_perturbation (k : ℝ) :
    1 - (k+1)*(k+2)/2 + k*(k+2) - k*(k+1)/2 = 0 ∧
    (- (k+1)*(k+2)/2)*k + k*(k+2)*(k+1) - (k*(k+1)/2)*(k+2) = 0 ∧
    (- (k+1)*(k+2)/2)*k^2 + k*(k+2)*(k+1)^2 - (k*(k+1)/2)*(k+2)^2 = 0 := by
  exact ⟨by ring, by ring, by ring⟩


noncomputable def poissonOneMass (i : ℕ) : ℝ := Real.exp (-1) / i.factorial

private theorem exp_one_series : (∑' i : ℕ, 1 / (i.factorial : ℝ)) = Real.exp 1 := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp

noncomputable def poissonOne : Law where
  mass := poissonOneMass
  nonneg := fun _ => by unfold poissonOneMass; positivity
  total := by
    have hs : Summable (fun i : ℕ => 1 / (i.factorial : ℝ)) := by
      simpa using Real.summable_pow_div_factorial (1 : ℝ)
    have hh := hs.hasSum.mul_left (Real.exp (-1))
    rw [exp_one_series, ← Real.exp_add] at hh
    norm_num at hh
    change HasSum (fun i : ℕ => Real.exp (-1) / (i.factorial : ℝ)) 1
    simpa only [div_eq_mul_inv] using hh

private def factWeight (i : ℕ) : ℝ := (i : ℝ) * ((i : ℝ) - 1)

noncomputable def factMoment (ν : Law) : ℝ := ∑' i, factWeight i * ν.mass i

theorem clipped_poisson_two : clippedMean poissonOne 2 = 2 - 3 * Real.exp (-1) := by
  let a := Real.exp (-1)
  have hm0 : poissonOne.mass 0 = a := by simp [poissonOne, poissonOneMass, a]
  have hm1 : poissonOne.mass 1 = a := by simp [poissonOne, poissonOneMass, a]
  have h (i : ℕ) : score 2 i * poissonOne.mass i =
      2 * poissonOne.mass i - (if i = 0 then 2*a else 0) - (if i = 1 then a else 0) := by
    rcases i with _ | _ | i
    · simp [hm0, score]
    · norm_num [hm1, score]
      ring
    · have hi : (2 : ℝ) ≤ (i : ℝ) + 1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
      simp [score, min_eq_right hi]
  unfold clippedMean
  simp_rw [h]
  have h0 := (hasSum_ite_eq (0 : ℕ) (2*a)).summable
  have h1 := (hasSum_ite_eq (1 : ℕ) a).summable
  have hp := poissonOne.total.summable.mul_left 2
  rw [Summable.tsum_sub (hp.sub h0) h1, Summable.tsum_sub hp h0, tsum_mul_left,
    poissonOne.total.tsum_eq]
  simp only [tsum_ite_eq, mul_one]
  dsimp [a]
  ring

private theorem strip_mean_two (ν : Law) (hν : ∀ i, 2 < i → ν.mass i = 0) :
    mean ν = ν.mass 1 + 2*ν.mass 2 := by
  unfold mean
  rw [tsum_eq_sum (s := {0,1,2})]
  · norm_num
  · intro i hi
    have hi' : 2 < i := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      omega
    rw [hν i hi', mul_zero]

private theorem strip_fact_two (ν : Law) (hν : ∀ i, 2 < i → ν.mass i = 0) :
    factMoment ν = 2*ν.mass 2 := by
  unfold factMoment
  rw [tsum_eq_sum (s := {0,1,2})]
  · norm_num [factWeight]
  · intro i hi
    have hi' : 2 < i := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      omega
    rw [hν i hi', mul_zero]

/-- At mean and variance 1/2 every law lies strictly above the sharp infimum. -/
theorem half_strict_bound (ν : Law) (hsm : Summable (fun i : ℕ => (i : ℝ) * ν.mass i))
    (hm : mean ν = 1/2) (hf : factMoment ν = 1/4) :
    3/4 - (3/2) * Real.exp (-1) < tv poissonOne ν := by
  have hl := cutoff_lower_bound poissonOne ν (K := 2) (by decide) hsm
  rw [clipped_poisson_two, hm] at hl
  push_cast at hl
  by_contra! hh
  have hs : mean ν + (↑(2 : ℕ) : ℝ) * tv poissonOne ν = clippedMean poissonOne 2 := by
    rw [hm, clipped_poisson_two]
    push_cast
    linarith
  obtain ⟨hcut, hkeep, _⟩ := cutoff_rigidity poissonOne ν 2 hsm hs
  have h1 := hkeep 1 (by decide) (by decide)
  have ha : (1/4 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  change ν.mass 1 = Real.exp (-1) / (1 : ℕ).factorial at h1
  norm_num at h1
  rw [strip_mean_two ν hcut] at hm
  rw [strip_fact_two ν hcut] at hf
  linarith


private def atom (i : ℕ) (x : ℝ) (k : ℕ) : ℝ := if k = i then x else 0

private def fourMass (M : ℕ) (x₀ x₁ x₂ xM : ℝ) (k : ℕ) : ℝ :=
  atom 0 x₀ k + atom 1 x₁ k + atom 2 x₂ k + atom M xM k

private theorem hasSum_fourMass_weighted (w : ℕ → ℝ) (M : ℕ) (x₀ x₁ x₂ xM : ℝ) :
    HasSum (fun k => w k * fourMass M x₀ x₁ x₂ xM k)
      (w 0*x₀ + w 1*x₁ + w 2*x₂ + w M*xM) := by
  have hh (i : ℕ) (x : ℝ) : HasSum (fun k => w k * atom i x k) (w i*x) := by
    have he (k : ℕ) : w k * atom i x k = if k = i then w i*x else 0 := by
      by_cases hk : k = i <;> simp [atom, hk]
    simp_rw [he]
    exact hasSum_ite_eq i (w i*x)
  simpa only [fourMass, mul_add] using (((hh 0 x₀).add (hh 1 x₁)).add (hh 2 x₂)).add (hh M xM)

/-- Construct admissible four-atom laws approaching the exact lower bound at 1/2. -/
theorem half_approximation (M : ℕ) (hM : 3 ≤ M) :
    ∃ ν : Law, Summable (fun i : ℕ => (i : ℝ) * ν.mass i) ∧
      mean ν = 1/2 ∧ factMoment ν = 1/4 ∧
      tv poissonOne ν ≤ 3/4 - (3/2)*Real.exp (-1) +
        (Real.exp (-1) - 1/4) / ((M : ℝ)-1) := by
  let a := Real.exp (-1)
  have ha : (1/4 : ℝ) < a := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  have ha' : a < 1/2 := Real.exp_neg_one_lt_half
  let m : ℝ := M
  have hm : 3 ≤ m := by
    change (3 : ℝ) ≤ (M : ℝ)
    exact_mod_cast hM
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  let v := (a-1/4)/(m*(m-1))
  have hv : 0 ≤ v := div_nonneg (by linarith) (by positivity)
  have hmv : m*v = (a-1/4)/(m-1) := by
    dsimp [v]
    field_simp
  have hmv' : m*(m-1)*v = a-1/4 := by
    dsimp [v]
    field_simp
  have hsmall : m*v ≤ a-1/4 := by
    rw [hmv, div_le_iff₀ hm1]
    nlinarith
  let p₁ := a-m*v
  let p₂ := (1/2-a)/2
  let p₀ := 1-p₁-p₂-v
  have h₁ : 0 ≤ p₁ := by dsimp [p₁]; linarith
  have h₂ : 0 ≤ p₂ := by dsimp [p₂]; linarith
  have h₀ : a ≤ p₀ := by dsimp [p₀, p₁, p₂]; nlinarith
  let ν : Law :=
    { mass := fourMass M p₀ p₁ p₂ v
      nonneg := fun k => by
        have hatom (i : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ atom i x k := by
          simp only [atom]
          split <;> positivity
        exact add_nonneg (add_nonneg (add_nonneg (hatom 0 (by linarith))
          (hatom 1 h₁)) (hatom 2 h₂)) (hatom M hv)
      total := by
        have h := hasSum_fourMass_weighted (fun _ => (1 : ℝ)) M p₀ p₁ p₂ v
        simp only [one_mul] at h
        convert h using 1
        dsimp [p₀]
        ring }
  have hf := hasSum_fourMass_weighted (fun k => (k : ℝ)) M p₀ p₁ p₂ v
  have hg := hasSum_fourMass_weighted factWeight M p₀ p₁ p₂ v
  refine ⟨ν, hf.summable, ?_, ?_, ?_⟩
  · change (∑' k : ℕ, (k : ℝ) * fourMass M p₀ p₁ p₂ v k) = 1/2
    rw [hf.tsum_eq]
    norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add]
    change p₁ + 2*p₂ + m*v = 1/2
    dsimp [p₁, p₂]
    ring
  · change (∑' k, factWeight k * fourMass M p₀ p₁ p₂ v k) = 1/4
    rw [hg.tsum_eq]
    norm_num [factWeight]
    change 2*p₂ + m*(m-1)*v = 1/4
    rw [hmv']
    dsimp [p₂]
    ring
  · have hM0 : M ≠ 0 := by omega
    have hM1 : M ≠ 1 := by omega
    have hM2 : M ≠ 2 := by omega
    have hp₁ : p₁ ≤ a := by dsimp [p₁]; nlinarith
    have hp₂ : p₂ ≤ a/2 := by dsimp [p₂]; linarith
    have hh0 : common poissonOne ν 0 = a := by
      have h : ν.mass 0 = p₀ := by simp [ν, fourMass, atom, Ne.symm hM0]
      simpa [common, h, poissonOne, poissonOneMass, a] using min_eq_left h₀
    have hh1 : common poissonOne ν 1 = p₁ := by
      have h : ν.mass 1 = p₁ := by simp [ν, fourMass, atom, Ne.symm hM1]
      simpa [common, h, poissonOne, poissonOneMass, a] using min_eq_right hp₁
    have hh2 : common poissonOne ν 2 = p₂ := by
      have h : ν.mass 2 = p₂ := by simp [ν, fourMass, atom, Ne.symm hM2]
      change min (Real.exp (-1) / ((Nat.factorial 2 : ℕ) : ℝ)) (ν.mass 2) = p₂
      rw [h]
      norm_num
      exact hp₂
    have hh := (common_summable poissonOne ν).sum_le_tsum {0,1,2}
      (fun i _ => common_nonneg poissonOne ν i)
    have hh' : a+p₁+p₂ ≤ ∑' i, common poissonOne ν i := by
      simpa [Finset.sum_insert, hh0, hh1, hh2, add_assoc] using hh
    change 1-(∑' i, common poissonOne ν i) ≤ 3/4-(3/2)*a + (a-1/4)/(m-1)
    rw [← hmv]
    dsimp only [p₁, p₂] at hh'
    linarith

def halfDistances : Set ℝ :=
  {d | ∃ ν : Law, Summable (fun i : ℕ => (i : ℝ) * ν.mass i) ∧
    mean ν = 1/2 ∧ factMoment ν = 1/4 ∧ tv poissonOne ν = d}

/-- Exact, unattained infimum for a mean and variance of 1/2. -/
theorem half_infimum : IsGLB halfDistances (3/4 - (3/2)*Real.exp (-1)) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    obtain ⟨ν, hs, hm, hf, rfl⟩ := hd
    exact (half_strict_bound ν hs hm hf).le
  · intro b hb
    by_contra! hbad
    let a := Real.exp (-1)
    let e := b - (3/4-(3/2)*a)
    have he : 0 < e := sub_pos.mpr hbad
    obtain ⟨M, hM⟩ := exists_nat_gt (max 3 ((a-1/4)/e+1))
    have hM3 : (3 : ℝ) < M := (le_max_left _ _).trans_lt hM
    have hM' : 3 ≤ M := by exact_mod_cast hM3.le
    have hbig : (a-1/4)/e < (M : ℝ)-1 := by
      have h := (le_max_right (3 : ℝ) _).trans_lt hM
      linarith
    have hsmall : (a-1/4)/((M : ℝ)-1) < e := by
      have hh := (div_lt_iff₀ he).1 hbig
      exact (div_lt_iff₀ (by linarith : 0 < (M : ℝ)-1)).2 (by simpa [mul_comm] using hh)
    obtain ⟨ν, hs, hm, hf, hu⟩ := half_approximation M hM'
    have hv := hb (show tv poissonOne ν ∈ halfDistances from ⟨ν, hs, hm, hf, rfl⟩)
    dsimp only [e, a] at hsmall
    linarith


noncomputable def centeredSecondMoment (ν : Law) (c : ℝ) : ℝ :=
  ∑' i : ℕ, ((i : ℝ)-c)^2 * ν.mass i

theorem half_centered_second_moment (ν : Law) :
    centeredSecondMoment ν (1/2) = 1/2 ↔ factMoment ν = 1/4 := by
  have h (i : ℕ) : ((i : ℝ)-1/2)^2 * ν.mass i =
      factWeight i * ν.mass i + (1/4)*ν.mass i := by
    unfold factWeight
    ring
  unfold centeredSecondMoment factMoment
  simp_rw [h]
  have hc := ν.total.summable.mul_left (1/4 : ℝ)
  by_cases hf : Summable (fun i => factWeight i * ν.mass i)
  · rw [Summable.tsum_add hf hc, tsum_mul_left, ν.total.tsum_eq, mul_one]
    constructor <;> intro hh <;> linarith
  · have hn : ¬ Summable (fun i => factWeight i * ν.mass i + (1/4)*ν.mass i) := by
      intro hs
      apply hf
      exact (hs.sub hc).congr (fun i => add_sub_cancel_right _ _)
    rw [tsum_eq_zero_of_not_summable hn, tsum_eq_zero_of_not_summable hf]
    norm_num

theorem half_variance_infimum :
    IsGLB
      {d : ℝ | ∃ ν : Law, Summable (fun i : ℕ => (i : ℝ) * ν.mass i) ∧
        mean ν = 1/2 ∧ centeredSecondMoment ν (1/2) = 1/2 ∧ tv poissonOne ν = d}
      (3/4-(3/2)*Real.exp (-1)) := by
  have he :
      {d : ℝ | ∃ ν : Law, Summable (fun i : ℕ => (i : ℝ) * ν.mass i) ∧
        mean ν = 1/2 ∧ centeredSecondMoment ν (1/2) = 1/2 ∧ tv poissonOne ν = d} =
        halfDistances := by
    ext d
    simp only [Set.mem_ofPred_eq, halfDistances, half_centered_second_moment]
  rw [he]
  exact half_infimum

theorem half_variance_strict (ν : Law)
    (hs : Summable (fun i : ℕ => (i : ℝ) * ν.mass i)) (hm : mean ν = 1/2)
    (hv : centeredSecondMoment ν (1/2) = 1/2) :
    3/4-(3/2)*Real.exp (-1) < tv poissonOne ν :=
  half_strict_bound ν hs hm ((half_centered_second_moment ν).1 hv)

#print axioms PoissonMomentOptimum.tv_eq_half_l1
#print axioms PoissonMomentOptimum.cutoff_lower_bound
#print axioms PoissonMomentOptimum.cutoff_rigidity
#print axioms PoissonMomentOptimum.cutoff_profile_optimal
#print axioms PoissonMomentOptimum.momentPolynomial_move
#print axioms PoissonMomentOptimum.four_atom_perturbation
#print axioms PoissonMomentOptimum.half_variance_infimum
#print axioms PoissonMomentOptimum.half_variance_strict

end PoissonMomentOptimum
