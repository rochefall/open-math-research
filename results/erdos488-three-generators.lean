import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Erdos488Small

/-- The positive multiples of at least one generator, through the cutoff. -/
def multiples (A : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 n).filter fun k => ∃ a ∈ A, a ∣ k

private def one (a n : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 n).filter (a ∣ ·)

private theorem multiples_insert (a n : ℕ) (A : Finset ℕ) :
    multiples (insert a A) n = one a n ∪ multiples A n := by
  ext k
  simp only [multiples, one, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
  aesop

private theorem multiples_singleton (a n : ℕ) : multiples {a} n = one a n := by
  ext k
  simp [multiples, one]

private theorem card_one (a n : ℕ) : (one a n).card = n / a :=
  Nat.Ioc_filter_dvd_card_eq_div n a

private theorem card_inter (a b n : ℕ) :
    (one a n ∩ one b n).card = n / a.lcm b := by
  rw [← card_one (a.lcm b) n]
  congr 1
  ext k
  simp [one, Nat.lcm_dvd_iff, and_left_comm, and_assoc]

private theorem pair_overlap {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hnd : ¬ a ∣ b) :
    3 * (n / a.lcm b) ≤ n / a ∧
    2 * (n / a.lcm b) ≤ n / b ∧
    n / a.lcm b + n / b ≤ n / a := by
  let L := a.lcm b
  have hb : 0 < b := ha.trans hab
  have hL : 0 < L := Nat.lcm_pos ha hb
  obtain ⟨r, hr⟩ := Nat.dvd_lcm_left a b
  obtain ⟨s, hs⟩ := Nat.dvd_lcm_right a b
  change L = a * r at hr
  change L = b * s at hs
  have hspos : 0 < s := by
    by_contra! h
    have : s = 0 := by omega
    simp [this, hL.ne'] at hs
  have hs2 : 2 ≤ s := by
    by_contra! h
    have : s = 1 := by omega
    apply hnd
    exact ⟨r, by simpa [this] using hs.symm.trans hr⟩
  have hrs : s < r := by
    by_contra! h
    have h1 : a * r ≤ a * s := Nat.mul_le_mul_left a h
    have h2 : a * s < b * s := Nat.mul_lt_mul_of_pos_right hab hspos
    omega
  let q := n / L
  let t := n % L
  have hqt : t + L * q = n := Nat.mod_add_div n L
  have hna : n / a = r * q + t / a := by
    calc
      n / a = (t + a * (r * q)) / a := by
        rw [← hqt, hr]
        ac_rfl
      _ = r * q + t / a := by rw [Nat.add_mul_div_left _ _ ha]; omega
  have hnb : n / b = s * q + t / b := by
    calc
      n / b = (t + b * (s * q)) / b := by
        rw [← hqt, hs]
        ac_rfl
      _ = s * q + t / b := by rw [Nat.add_mul_div_left _ _ hb]; omega
  have hrem : t / b ≤ t / a := Nat.div_le_div_left hab.le ha
  have h3 := Nat.mul_le_mul_right q (show 3 ≤ r by omega)
  have h2 := Nat.mul_le_mul_right q hs2
  have hdiff := Nat.mul_le_mul_right q (show s + 1 ≤ r by omega)
  rw [Nat.add_mul, Nat.one_mul] at hdiff
  change 3 * q ≤ n / a ∧ 2 * q ≤ n / b ∧ q + n / b ≤ n / a
  rw [hna, hnb]
  refine ⟨h3.trans (Nat.le_add_right _ _), h2.trans (Nat.le_add_right _ _), ?_⟩
  calc
    q + (s * q + t / b) = (s * q + q) + t / b := by ac_rfl
    _ ≤ r * q + t / a := Nat.add_le_add hdiff hrem

private theorem triple_arithmetic {u v w x y z : ℕ}
    (hw : 1 ≤ w) (hwv : w ≤ v) (hvu : v ≤ u)
    (hx₃ : 3*x ≤ u) (hy₃ : 3*y ≤ u) (hz₃ : 3*z ≤ v)
    (hx₂ : 2*x ≤ v) (hy₂ : 2*y ≤ w) (hz₂ : 2*z ≤ w)
    (hx_diff : x+v ≤ u) : u+v+w ≥ 2*(x+y+z)+3 := by
  by_cases hu : w + 3 ≤ u
  · omega
  by_cases hw' : 3 ≤ w
  · omega
  have hv4 : v ≤ 4 := by omega
  have hu4 : u ≤ 4 := by omega
  interval_cases w <;> interval_cases v <;> interval_cases u <;> omega

private theorem three_sets {U V W : Finset ℕ} :
    U.card + V.card + W.card ≤ ((U ∪ V) ∪ W).card +
      (U ∩ V).card + (U ∩ W).card + (V ∩ W).card := by
  have hab := Finset.card_union_add_card_inter U V
  have habc := Finset.card_union_add_card_inter (U ∪ V) W
  have hsplit : (U ∪ V) ∩ W = (U ∩ W) ∪ (V ∩ W) := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [hsplit] at habc
  have hh := Finset.card_union_le (U ∩ W) (V ∩ W)
  omega

private theorem floor_bound_one {a n : ℕ} (ha : 0 < a) (han : a ≤ n) :
    n/a+1 ≤ 2 * (multiples {a} n).card := by
  rw [multiples_singleton, card_one]
  have := Nat.div_pos han ha
  omega

private theorem floor_bound_two {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hbn : b ≤ n) (habnd : ¬ a ∣ b) :
    n/a+1 + (n/b+1) ≤ 2 * (multiples {a,b} n).card := by
  have hcount := Finset.card_union_add_card_inter (one a n) (one b n)
  rw [card_one, card_one, card_inter] at hcount
  rw [multiples_insert, multiples_singleton]
  have hu := Nat.div_pos (hab.le.trans hbn) ha
  have hv := Nat.div_pos hbn (ha.trans hab)
  obtain ⟨h3, h2, _⟩ := pair_overlap ha hab habnd (n := n)
  omega

/-- Three floor-count estimates for positive incomparable generators.
The second and third inequalities bound the gap from below by
`n/a - n/c` and `3 * (n/c) / 4`, respectively, in rational arithmetic. -/
theorem floor_estimates_three {a b c n : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcn : c ≤ n) (habnd : ¬ a ∣ b) (hacnd : ¬ a ∣ c) (hbcnd : ¬ b ∣ c) :
    let u := n / a
    let v := n / b
    let w := n / c
    let F := (multiples {a,b,c} n).card
    u+1 + (v+1) + (w+1) ≤ 2 * F ∧
      2*u+v ≤ 2*F ∧
      4*(u+v+w)+3*w ≤ 8*F := by
  dsimp only
  have hb := ha.trans hab
  have hw := Nat.div_pos hcn (hb.trans hbc)
  have hwv := Nat.div_le_div_left hbc.le hb (a := n)
  have hvu := Nat.div_le_div_left hab.le ha (a := n)
  obtain ⟨hab3, hab2, habdiff⟩ := pair_overlap ha hab habnd (n := n)
  obtain ⟨hac3, hac2, _⟩ := pair_overlap ha (hab.trans hbc) hacnd (n := n)
  obtain ⟨hbc3, hbc2, _⟩ := pair_overlap hb hbc hbcnd (n := n)
  have hnumeric := triple_arithmetic hw hwv hvu hab3 hac3 hbc3 hab2 hac2 hbc2 habdiff
  have hcount := three_sets (U := one a n) (V := one b n) (W := one c n)
  rw [card_one, card_one, card_one, card_inter, card_inter, card_inter] at hcount
  rw [Finset.union_assoc] at hcount
  rw [multiples_insert, multiples_insert, multiples_singleton]
  omega

private theorem split_minimum {A : Finset ℕ} (hA : A.Nonempty) :
    ∃ a B, a ∉ B ∧ (∀ b ∈ B, a < b) ∧ A = insert a B := by
  let a := A.min' hA
  have ha := Finset.min'_mem A hA
  refine ⟨a, A.erase a, Finset.notMem_erase _ _, ?_, (Finset.insert_erase ha).symm⟩
  intro b hb
  exact (Finset.min'_le A b (Finset.mem_of_mem_erase hb)).lt_of_ne
    (Finset.ne_of_mem_erase hb).symm

private def Primitive (A : Finset ℕ) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → b ∈ A → a < b → ¬ a ∣ b

private theorem primitive_floor_bound {A : Finset ℕ} {n : ℕ} (hA : A.Nonempty)
    (hcard : A.card ≤ 3) (hpos : ∀ a ∈ A, 0 < a) (hn : ∀ a ∈ A, a ≤ n)
    (hp : Primitive A) :
    (∑ a ∈ A, (n/a+1)) ≤ 2 * (multiples A n).card := by
  obtain ⟨a, B, haB, ha_lt, rfl⟩ := split_minimum hA
  have ha : a ∈ insert a B := Finset.mem_insert_self a B
  by_cases hB : B.Nonempty
  · obtain ⟨b, C, hbC, hb_lt, rfl⟩ := split_minimum hB
    have hbB : b ∈ insert b C := Finset.mem_insert_self b C
    have hb : b ∈ insert a (insert b C) := Finset.mem_insert_of_mem hbB
    have hab := ha_lt b hbB
    by_cases hC : C.Nonempty
    · obtain ⟨c, D, hcD, _, rfl⟩ := split_minimum hC
      have hcC : c ∈ insert c D := Finset.mem_insert_self c D
      have hcB : c ∈ insert b (insert c D) := Finset.mem_insert_of_mem hcC
      have hc : c ∈ insert a (insert b (insert c D)) := Finset.mem_insert_of_mem hcB
      have hbc := hb_lt c hcC
      have hD : D = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_insert_of_notMem haB, Finset.card_insert_of_notMem hbC,
          Finset.card_insert_of_notMem hcD] at hcard
        omega
      subst D
      have hbound := (floor_estimates_three (hpos a ha) hab hbc (hn c hc)
        (hp ha hb hab) (hp ha hc (hab.trans hbc)) (hp hb hc hbc)).1
      rw [Finset.sum_insert haB, Finset.sum_insert hbC, Finset.sum_insert hcD, Finset.sum_empty, add_zero]
      simpa [Nat.add_assoc] using hbound
    · have hCempty := Finset.not_nonempty_iff_eq_empty.mp hC
      subst C
      rw [Finset.sum_insert haB, Finset.sum_insert hbC, Finset.sum_empty, add_zero]
      exact floor_bound_two (hpos a ha) hab (hn b hb) (hp ha hb hab)
  · have hBempty := Finset.not_nonempty_iff_eq_empty.mp hB
    subst B
    simpa using floor_bound_one (hpos a ha) (hn a ha)

private theorem count_le_sum (A : Finset ℕ) (m : ℕ) :
    (multiples A m).card ≤ ∑ a ∈ A, m / a := by
  have h : multiples A m = A.biUnion (fun a => one a m) := by
    ext k
    simp only [multiples, one, Finset.mem_filter, Finset.mem_biUnion]
    aesop
  rw [h]
  simpa only [card_one] using (Finset.card_biUnion_le (s := A) (t := fun a => one a m))

private theorem primitive_density {A : Finset ℕ} {m n : ℕ} (hA : A.Nonempty)
    (hcard : A.card ≤ 3) (hpos : ∀ a ∈ A, 0 < a) (hn : ∀ a ∈ A, a ≤ n)
    (hm : 0 < m) (hp : Primitive A) :
    ((multiples A m).card : ℚ) / m < 2 * (((multiples A n).card : ℚ) / n) := by
  obtain ⟨a, ha⟩ := hA
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (hpos a ha).trans_le (hn a ha)
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  calc
    ((multiples A m).card : ℚ) / m
      ≤ (↑(∑ b ∈ A, m/b) : ℚ) / m :=
        (div_le_div_iff_of_pos_right hmQ).2 (by exact_mod_cast count_le_sum A m)
    _ = ∑ b ∈ A, ((m/b : ℕ) : ℚ) / m := by
      simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ b ∈ A, (1 : ℚ) / b := by
      apply Finset.sum_le_sum
      intro b hb
      have hbQ : (0 : ℚ) < b := by exact_mod_cast hpos b hb
      apply (div_le_div_iff₀ hmQ hbQ).2
      rw [one_mul]
      exact_mod_cast Nat.div_mul_le_self m b
    _ < ∑ b ∈ A, (((n/b+1 : ℕ) : ℚ) / n) := by
      apply Finset.sum_lt_sum_of_nonempty ⟨a, ha⟩
      intro b hb
      have hbQ : (0 : ℚ) < b := by exact_mod_cast hpos b hb
      apply (div_lt_div_iff₀ hbQ hnQ).2
      rw [one_mul, mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ n (hpos b hb)
    _ = (↑(∑ b ∈ A, (n/b+1)) : ℚ) / n := by
      simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hnQ).2
      exact_mod_cast primitive_floor_bound ⟨a, ha⟩ hcard hpos hn hp

private theorem erase_redundant {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hab : a ≠ b) (hd : a ∣ b) (n : ℕ) :
    multiples (A.erase b) n = multiples A n := by
  ext k
  simp only [multiples, Finset.mem_filter, Finset.mem_erase]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨c, hc, hck⟩
    exact ⟨c, hc.2, hck⟩
  · rintro ⟨c, hc, hck⟩
    by_cases hcb : c = b
    · subst c
      exact ⟨a, ⟨hab, ha⟩, hd.trans hck⟩
    · exact ⟨c, ⟨hcb, hc⟩, hck⟩

/-- The factor-two density bound holds for any nonempty set of at most three generators.
The comparison cutoff may be any positive integer. -/
theorem density_lt_two (A : Finset ℕ) {m n : ℕ} (hA : A.Nonempty)
    (hcard : A.card ≤ 3) (hpos : ∀ a ∈ A, 0 < a) (hn : ∀ a ∈ A, a ≤ n)
    (hm : 0 < m) :
    ((multiples A m).card : ℚ) / m < 2 * (((multiples A n).card : ℚ) / n) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hp : Primitive A
    · exact primitive_density hA hcard hpos hn hm hp
    · unfold Primitive at hp
      push Not at hp
      obtain ⟨a, b, ha, hb, hab, hd⟩ := hp
      have hae : a ∈ A.erase b := Finset.mem_erase.mpr ⟨hab.ne, ha⟩
      have hs := Finset.erase_subset b A
      have hf := ih (A.erase b) (Finset.erase_ssubset hb) ⟨a, hae⟩
        ((Finset.card_le_card hs).trans hcard)
        (fun c hc => hpos c (hs hc)) (fun c hc => hn c (hs hc))
      rwa [erase_redundant ha hab.ne hd m, erase_redundant ha hab.ne hd n] at hf

#print axioms floor_estimates_three
#print axioms density_lt_two

end Erdos488Small
