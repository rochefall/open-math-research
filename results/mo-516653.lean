import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace CyclicPowerEquation

/-- The power comparison obtained from the decrease of log(x) / x for x ≥ e. -/
private theorem flipped_power {a c : ℕ} (ha : 3 ≤ a) (hac : a ≤ c) :
    c ^ a ≤ a ^ c := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hac' : (a : ℝ) ≤ c := by exact_mod_cast hac
  have ha0 : 0 < (a : ℝ) := by linarith
  have hc0 : 0 < (c : ℝ) := ha0.trans_le hac'
  have hae : Real.exp 1 ≤ (a : ℝ) := Real.exp_one_lt_three.le.trans ha'
  have hce : Real.exp 1 ≤ (c : ℝ) := hae.trans hac'
  have hlog := Real.log_div_self_antitoneOn hae hce hac'
  have hproduct : Real.log (c : ℝ) * a ≤ Real.log (a : ℝ) * c :=
    (div_le_div_iff₀ hc0 ha0).mp hlog
  have hpow : (c : ℝ) ^ a ≤ (a : ℝ) ^ c := by
    apply (Real.log_le_log_iff (pow_pos hc0 _) (pow_pos ha0 _)).mp
    rw [Real.log_pow, Real.log_pow]
    simpa [mul_comm] using hproduct
  exact_mod_cast hpow

private theorem square_le_two_pow (c : ℕ) (hc : 4 ≤ c) : c ^ 2 ≤ 2 ^ c := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hg : 4 ≤ c
    · have hmul : 3 * c ≤ c * c := Nat.mul_le_mul_right c (by omega)
      calc
        (c + 1) ^ 2 ≤ 2 * c ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ c := Nat.mul_le_mul_left 2 (ih hg)
        _ = 2 ^ (c + 1) := by rw [pow_succ]; ac_rfl
    · have ec : c = 3 := by omega
      subst c
      decide

/-- The pair (2, 3) is the sole possible loss in the flipped comparison,
and its loss is one. -/
private theorem flipped_power_with_slack {a c : ℕ} (ha : 2 ≤ a) (hac : a < c) :
    c ^ a ≤ a ^ c + 1 := by
  by_cases ha3 : 3 ≤ a
  · exact (flipped_power ha3 hac.le).trans (Nat.le_succ _)
  have ea : a = 2 := by omega
  subst a
  by_cases hc4 : 4 ≤ c
  · exact (square_le_two_pow c hc4).trans (Nat.le_succ _)
  · have ec : c = 3 := by omega
    subst c
    decide

/-- The additive form keeps all six terms in the natural numbers. -/
def Equation (a b c : ℕ) : Prop :=
  a ^ c + c ^ b + b ^ c = c ^ a + a ^ b + b ^ a

/-- In the question's domain, the order of the sums is determined by a and c. -/
theorem sums_strict {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hac : a < c) :
    c ^ a + a ^ b + b ^ a < a ^ c + c ^ b + b ^ c := by
  have hflip := flipped_power_with_slack ha hac
  have hbase : a ^ b < c ^ b :=
    pow_lt_pow_left₀ hac (Nat.zero_le a) (by omega)
  have hexponent : b ^ a < b ^ c :=
    pow_right_strictMono₀ (show 1 < b by omega) hac
  omega

private theorem ordered_solution {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hac : a < c)
    (he : Equation a b c) :
    b = 1 ∧ (a = 1 ∨ (a = 2 ∧ c = 3)) := by
  unfold Equation at he
  by_cases ha2 : 2 ≤ a
  · have hb1 : b = 1 := by
      by_contra! hbne
      exact (sums_strict ha2 (by omega) hac).ne he.symm
    subst b
    simp only [one_pow, pow_one] at he
    constructor
    · rfl
    · right
      have ha3 : ¬ 3 ≤ a := by
        intro h
        have := flipped_power h hac.le
        omega
      have ea : a = 2 := by omega
      subst a
      have hc4 : ¬ 4 ≤ c := by
        intro h
        have := square_le_two_pow c h
        omega
      exact ⟨rfl, by omega⟩
  · have ea : a = 1 := by omega
    subst a
    simp only [one_pow, pow_one] at he
    constructor
    · by_contra! hbne
      have h₁ : c < c ^ b := by
        simpa using (pow_right_strictMono₀ hac (show 1 < b by omega))
      have h₂ : b ≤ b ^ c := by
        simpa using (pow_right_mono₀ (show 1 ≤ b by omega) hac.le)
      omega
    · exact Or.inl rfl

/-- The full classification, including the boundary values with a variable equal to one. -/
theorem classify_positive {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Equation a b c ↔
      a = c ∨ (b = 1 ∧ (a = 1 ∨ c = 1 ∨ (a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2))) := by
  constructor
  · intro he
    rcases lt_trichotomy a c with hac | hac | hca
    · obtain ⟨hb1, ha1 | ⟨ha2, hc3⟩⟩ := ordered_solution ha hb hac he
      · exact Or.inr ⟨hb1, Or.inl ha1⟩
      · exact Or.inr ⟨hb1, Or.inr (Or.inr (Or.inl ⟨ha2, hc3⟩))⟩
    · exact Or.inl hac
    · have he' : Equation c b a := Eq.symm he
      obtain ⟨hb1, hc1 | ⟨hc2, ha3⟩⟩ := ordered_solution hc hb hca he'
      · exact Or.inr ⟨hb1, Or.inr (Or.inl hc1)⟩
      · exact Or.inr ⟨hb1, Or.inr (Or.inr (Or.inr ⟨ha3, hc2⟩))⟩
  · rintro (rfl | ⟨rfl, h⟩)
    · rfl
    rcases h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Equation, Nat.add_comm]

theorem original_form_iff {a b c : ℕ} :
    (a : ℤ)^c + (c : ℤ)^b - (b : ℤ)^a = (c : ℤ)^a - (b : ℤ)^c + (a : ℤ)^b ↔
      Equation a b c := by
  unfold Equation
  constructor
  · intro h
    have hs : (a : ℤ)^c + (c : ℤ)^b + (b : ℤ)^c =
        (c : ℤ)^a + (a : ℤ)^b + (b : ℤ)^a := by linarith only [h]
    exact_mod_cast hs
  · intro h
    have hs : (a : ℤ)^c + (c : ℤ)^b + (b : ℤ)^c =
        (c : ℤ)^a + (a : ℤ)^b + (b : ℤ)^a := by exact_mod_cast h
    linarith only [hs]

/-- The original MathOverflow conjecture, strengthened to an if and only if. -/
theorem original_conjecture {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (a : ℤ)^c + (c : ℤ)^b - (b : ℤ)^a = (c : ℤ)^a - (b : ℤ)^c + (a : ℤ)^b ↔
      a = c := by
  rw [original_form_iff, classify_positive (by omega) (by omega) (by omega)]
  simp [show b ≠ 1 by omega]

#print axioms original_conjecture
#print axioms classify_positive

end CyclicPowerEquation
