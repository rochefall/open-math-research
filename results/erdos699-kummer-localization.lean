import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Kummer localization for Erdős Problem 699

At a prime `p ≥ i`, the valuation of `n.choose i` is equivalent to a small
remainder of `n` at a particular power of `p`. In the boundary case `p = i`,
the first carry level is absent and the power shifts up by one. If `p` does
not divide `n.choose j`, the same remainder locates `j` and `n - j` and
transfers the prime power to both corresponding binomial coefficients.
-/

namespace Erdos699Localization

open scoped BigOperators

private theorem carry_iff {n k m : ℕ} (hk : k ≤ n) (hm : 0 < m) :
    m ≤ k % m + (n-k) % m ↔ n % m < k % m := by
  have h₁ := Nat.mod_lt k hm
  have h₂ := Nat.mod_lt (n-k) hm
  have hadd : n % m = (k % m + (n-k) % m) % m := by
    nth_rw 1 [← Nat.add_sub_of_le hk]
    exact Nat.add_mod k (n-k) m
  by_cases h : m ≤ k % m + (n-k) % m
  · have hlt : k % m + (n-k) % m - m < m := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt] at hadd
    omega
  · have hlt : k % m + (n-k) % m < m := Nat.lt_of_not_ge h
    rw [Nat.mod_eq_of_lt hlt] at hadd
    omega

private theorem remainder_power_mono (n p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    n % p^a ≤ n % p^b := by
  rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p hab)]
  exact Nat.mod_le _ _

/-- If `p` does not divide `n.choose j`, the residues of `j` and `n-j`
add without a carry at each power of `p`. -/
theorem no_carry_at_power {n j p a : ℕ} (hp : p.Prime) (hj : j ≤ n)
    (ha : 0 < a) (hndvd : ¬ p ∣ n.choose j) :
    j % p^a + (n-j) % p^a = n % p^a := by
  let : Fact p.Prime := ⟨hp⟩
  let b := max (Nat.log p n) a + 1
  have hlog : Nat.log p n < b := by dsimp [b]; omega
  have hab : a < b := by dsimp [b]; omega
  have hcount := padicValNat_choose (p := p) hj hlog
  rw [padicValNat.eq_zero_of_not_dvd hndvd] at hcount
  have hsmall : j % p^a + (n-j) % p^a < p^a := by
    by_contra! hcarry
    have hmem : a ∈ (Finset.Ico 1 b).filter (fun k =>
        p^k ≤ j % p^k + (n-j) % p^k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha, hab⟩, hcarry⟩
    have hc := Finset.card_pos.mpr ⟨a,hmem⟩
    omega
  have hadd : n % p^a = (j % p^a + (n-j) % p^a) % p^a := by
    nth_rw 1 [← Nat.add_sub_of_le hj]
    exact Nat.add_mod j (n-j) (p^a)
  rw [Nat.mod_eq_of_lt hsmall] at hadd
  exact hadd.symm

/-- Above the first carry level, `i` fits in the modulus. At equality
`p = i` the level 1 has no carry because `i % p = 0`. -/
private theorem carry_at_index {n i p k : ℕ} (hp : p.Prime) (hip : i ≤ p)
    (hi : i ≤ n) (hk : 0 < k) :
    p^k ≤ i % p^k + (n-i) % p^k ↔
      ((if p = i then 1 else 0) < k ∧ n % p^k < i) := by
  rw [carry_iff hi (pow_pos hp.pos _)]
  by_cases heq : p = i
  · subst i
    simp only [if_true]
    by_cases hk1 : k = 1
    · subst k
      simp
    · have hbig : p < p^k := by
        have hpow : p^1 < p^k := Nat.pow_lt_pow_right hp.one_lt (by omega)
        simpa using hpow
      rw [Nat.mod_eq_of_lt hbig]
      omega
  · simp only [if_neg heq, hk, true_and]
    have hp_le : p ≤ p^k := by
      have hp1 : p^1 ≤ p^k := Nat.pow_le_pow_right hp.pos hk
      simpa using hp1
    rw [Nat.mod_eq_of_lt (show i < p^k by omega)]

/-- Exact prime-power test for `n.choose i` when `i ≤ p`. For `i=p`,
the test uses `p^(a+1)` rather than `p^a`. -/
theorem pow_dvd_choose_iff {n i p a : ℕ} (hp : p.Prime) (hip : i ≤ p)
    (hi : i ≤ n) (ha : 0 < a) :
    p^a ∣ n.choose i ↔ n % p^(a + if p = i then 1 else 0) < i := by
  let : Fact p.Prime := ⟨hp⟩
  let shift := if p = i then 1 else 0
  let b := max (Nat.log p n) (a+shift) + 1
  let carries := (Finset.Ico 1 b).filter (fun k => p^k ≤ i % p^k + (n-i) % p^k)
  have hlog : Nat.log p n < b := by dsimp [b]; omega
  have hab : a + shift < b := by dsimp [b]; omega
  have hcount : padicValNat p (n.choose i) = carries.card := padicValNat_choose hi hlog
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.choose_ne_zero hi), hcount]
  change a ≤ carries.card ↔ n % p^(a+shift) < i
  constructor
  · intro hge
    by_contra! hrem
    have hs : carries ⊆ Finset.Ico (shift+1) (a+shift) := by
      intro k hk
      obtain ⟨hkIco,hcarry⟩ := Finset.mem_filter.mp hk
      have hkpos := (Finset.mem_Ico.mp hkIco).1
      obtain ⟨hshift,hsmall⟩ := (carry_at_index hp hip hi hkpos).mp hcarry
      change shift < k at hshift
      have hlt : k < a+shift := by
        by_contra! hge'
        have hmono := remainder_power_mono n p hge'
        omega
      exact Finset.mem_Ico.mpr ⟨by omega,hlt⟩
    have hc := Finset.card_le_card hs
    rw [Nat.card_Ico] at hc
    omega
  · intro hrem
    have hs : Finset.Ico (shift+1) (a+shift+1) ⊆ carries := by
      intro k hk
      obtain ⟨hklo,hkhi⟩ := Finset.mem_Ico.mp hk
      have hmono := remainder_power_mono n p (show k ≤ a+shift by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have hkShift : shift < k := by omega
      exact (carry_at_index hp hip hi (by omega)).mpr ⟨hkShift, hmono.trans_lt hrem⟩
    have hc := Finset.card_le_card hs
    rw [Nat.card_Ico] at hc
    omega

/-- Under the absence of a common prime, the residue pair belongs to the
triangle of points whose coordinates sum to less than `i`. -/
theorem localize_at_prime_power {n i j p a : ℕ} (hp : p.Prime) (hip : i ≤ p)
    (hi : i ≤ n) (hj : j ≤ n) (ha : 0 < a) (hdvd : p^a ∣ n.choose i)
    (hndvd : ¬ p ∣ n.choose j) :
    j % p^(a + if p = i then 1 else 0) + (n-j) % p^(a + if p = i then 1 else 0) < i := by
  rw [no_carry_at_power hp hj (by omega) hndvd]
  exact (pow_dvd_choose_iff hp hip hi ha).mp hdvd

/-- The rough prime power divides both transferred binomial coefficients. -/
theorem transfer_prime_power {n i j p a : ℕ} (hp : p.Prime) (hip : i ≤ p)
    (hij : i ≤ j) (hic : i ≤ n-j) (hj : j ≤ n) (ha : 0 < a)
    (hdvd : p^a ∣ n.choose i) (hndvd : ¬ p ∣ n.choose j) :
    p^a ∣ j.choose i ∧ p^a ∣ (n-j).choose i := by
  have hloc := localize_at_prime_power hp hip (hij.trans hj) hj ha hdvd hndvd
  exact ⟨(pow_dvd_choose_iff hp hip hij ha).mpr ((Nat.le_add_right _ _).trans_lt hloc),
    (pow_dvd_choose_iff hp hip hic ha).mpr ((Nat.le_add_left _ _).trans_lt hloc)⟩

/-- A modulus above `j` makes the prime-power test decisive for a common
prime. The modulus includes the extra level when `p = i`. -/
theorem common_of_large_modulus {n i j p a : ℕ} (hp : p.Prime) (hip : i ≤ p)
    (hij : i ≤ j) (hj : j ≤ n) (ha : 0 < a) (hdvd : p^a ∣ n.choose i)
    (hlarge : j < p^(a + if p = i then 1 else 0)) :
    p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hpbase : p ∣ p^a := by simpa using (pow_dvd_pow p ha : p^1 ∣ p^a)
  have hpi : p ∣ n.choose i := hpbase.trans hdvd
  apply Nat.dvd_gcd hpi
  by_contra hndvd
  have hloc := localize_at_prime_power hp hip (hij.trans hj) hj ha hdvd hndvd
  have hsmall : j % p^(a + if p = i then 1 else 0) < i :=
    (Nat.le_add_right _ _).trans_lt hloc
  exact (not_lt_of_ge hij) ((Nat.mod_eq_of_lt hlarge) ▸ hsmall)

/-- If the small row residue has parity opposite to `n-2*j`, a sufficiently
large prime supplying that residue must divide both binomial coefficients. -/
theorem common_of_opposite_residue {n i j p : ℕ} (hp : p.Prime) (hip : i < p)
    (hij : i ≤ j) (hhalf : 2*j ≤ n) (ht : n % p < i)
    (hsize : i + (n-2*j) ≤ p) (hparity : (n % p) % 2 ≠ (n-2*j) % 2) :
    p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hj : j ≤ n := by omega
  have hfirst : p ∣ n.choose i := by
    have hw := (pow_dvd_choose_iff (a := 1) hp hip.le (hij.trans hj) (by decide)).mpr
      (by simpa [Nat.ne_of_gt hip] using ht)
    simpa using hw
  apply Nat.dvd_gcd hfirst
  by_contra hndvd
  have hcarry : j % p + (n-j) % p = n % p := by
    simpa using no_carry_at_power (a := 1) hp hj (by decide) hndvd
  let d := n-2*j
  have hu : j % p < i := (Nat.le_add_right _ _).trans_lt (hcarry ▸ ht)
  have hsplit : n-j = j+d := by dsimp [d]; omega
  have hadd : (n-j) % p = j % p+d := by
    have hsmall : j % p+d < p := by change i+d ≤ p at hsize; omega
    rw [hsplit]
    calc
      (j+d) % p = (j % p+d % p) % p := Nat.add_mod j d p
      _ = (j % p+d) % p := by
        simpa only [Nat.mod_mod] using (Nat.add_mod (j % p) d p).symm
      _ = j % p+d := Nat.mod_eq_of_lt hsmall
  rw [hadd] at hcarry
  apply hparity
  change (n % p) % 2 = d % 2
  have heq : n % p = 2*(j % p)+d := by omega
  rw [heq]
  omega

private def roughFactors (n i : ℕ) : ℕ →₀ ℕ :=
  (n.choose i).factorization.filter (fun p => i ≤ p)

/-- The factor of `n.choose i` supported on primes at least `i`. -/
def roughPart (n i : ℕ) : ℕ := (roughFactors n i).prod (· ^ ·)

private theorem rough_prime_data {n i j p : ℕ} (hi : i ≤ n) (hip : i ≤ p)
    (hz : (n.choose i).factorization p ≠ 0)
    (hbad : ∀ q, q.Prime → i ≤ q → ¬ q ∣ Nat.gcd (n.choose i) (n.choose j)) :
    p.Prime ∧ p^((n.choose i).factorization p) ∣ n.choose i ∧ ¬p ∣ n.choose j := by
  have hmem : p ∈ (n.choose i).primeFactors := Finsupp.mem_support_iff.mpr hz
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hdiv := Nat.dvd_of_mem_primeFactors hmem
  have hpow := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hi)).mpr
    (le_refl ((n.choose i).factorization p))
  exact ⟨hp,hpow,fun h => hbad p hp hip (Nat.dvd_gcd hdiv h)⟩

/-- In a row without a common prime at least `i`, the whole rough part of
`n.choose i` divides both transferred binomial coefficients. -/
theorem rough_part_dvd_both {n i j : ℕ} (hij : i ≤ j) (hic : i ≤ n-j) (hj : j ≤ n)
    (hbad : ∀ p, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    roughPart n i ∣ j.choose i ∧ roughPart n i ∣ (n-j).choose i := by
  have hbound (p : ℕ) : roughFactors n i p ≤ (j.choose i).factorization p ∧
      roughFactors n i p ≤ ((n-j).choose i).factorization p := by
    by_cases hip : i ≤ p
    · by_cases hz : (n.choose i).factorization p = 0
      · simp [roughFactors, hip, hz]
      · obtain ⟨hp,hpow,hndvd⟩ := rough_prime_data (hij.trans hj) hip hz hbad
        obtain ⟨hleft, hright⟩ := transfer_prime_power hp hip hij hic hj
          (Nat.pos_of_ne_zero hz) hpow hndvd
        simpa [roughFactors, Finsupp.filter_apply, hip] using
          And.intro ((hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hij)).mp hleft)
            ((hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hic)).mp hright)
    · simp [roughFactors, hip]
  exact ⟨Nat.prod_pow_dvd_of_le_factorization (fun p => (hbound p).1),
    Nat.prod_pow_dvd_of_le_factorization (fun p => (hbound p).2)⟩

/-- The product of the `2*i-1` successive integers centered on the gap `d`. -/
def gapProduct (d i : ℕ) : ℕ := ∏ r ∈ Finset.range (2*i-1), (d+1-i+r)

/-- For `d = n-2*j ≥ i`, a counterexample forces the full rough part to
divide the product of the integers from `d-i+1` through `d+i-1`. -/
theorem rough_part_dvd_gap {n i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : 2*j ≤ n)
    (hd : i ≤ n-2*j)
    (hbad : ∀ p, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    roughPart n i ∣ gapProduct (n-2*j) i := by
  let d := n-2*j
  let G := gapProduct d i
  change roughPart n i ∣ G
  by_cases hG : G = 0
  · simp [hG]
  have hjn : j ≤ n := by omega
  apply Nat.prod_pow_dvd_of_le_factorization
  intro p
  by_cases hip : i ≤ p
  · by_cases hz : (n.choose i).factorization p = 0
    · simp [roughFactors, hip, hz]
    obtain ⟨hp,hpow,hndvd⟩ := rough_prime_data (hij.trans hjn) hip hz hbad
    let a := (n.choose i).factorization p
    let M := p^(a + if p = i then 1 else 0)
    let r := j % M
    let s := (n-j) % M
    have hloc : r+s < i := localize_at_prime_power hp hip (hij.trans hjn) hjn
      (Nat.pos_of_ne_zero hz) hpow hndvd
    have hdiv (x : ℕ) : M ∣ x - x % M := by
      refine ⟨x/M, ?_⟩
      have h := Nat.div_add_mod x M
      omega
    have hR : r ≤ j := Nat.mod_le _ _
    have hS : s ≤ n-j := Nat.mod_le _ _
    have hdvd := Nat.dvd_sub (hdiv (n-j)) (hdiv j)
    change M ∣ (n-j-s)-(j-r) at hdvd
    let z := i-1+r-s
    have hzrange : z < 2*i-1 := by dsimp [z]; omega
    have hval : (n-j-s)-(j-r) = d+1-i+z := by
      dsimp [z,d] at *
      omega
    rw [hval] at hdvd
    have hprod : M ∣ G := hdvd.trans
      (Finset.dvd_prod_of_mem (fun w => d+1-i+w) (Finset.mem_range.mpr hzrange))
    have hpa : p^a ∣ M := pow_dvd_pow p (by dsimp [a]; omega)
    simpa [roughFactors, hip, a] using (hp.pow_dvd_iff_le_factorization hG).mp
      (hpa.trans hprod)
  · simp [roughFactors, hip]

end Erdos699Localization


namespace Erdos699Localization

/-- The exceptions in Laishram, Nair and Shorey's Theorem 4, given as
`(first term, length)` for a progression of difference two. -/
def progressionExceptions : List (ℕ × ℕ) :=
  [(5,2), (7,2), (25,2), (33,2), (75,2), (243,2), (11,3), (117,3),
    (9,4), (15,4), (19,4), (21,4), (115,4), (13,5), (19,5), (17,6),
    (15,7), (21,8), (37,8), (19,9), (41,9), (87,19), (89,19), (81,23)]

/-- Ten times the prime-factor coefficient taken from Theorem 4. -/
def tenTimesCoefficient (k : ℕ) : ℕ :=
  if k ≤ 38 then 60
  else if (76 ≤ k ∧ k ≤ 149) ∨ (152 ≤ k ∧ k ≤ 155) then 47
  else 50

/-- The needed consequence of Laishram, Nair and Shorey's Theorem 4.
The small-first-term clauses give `m ≤ p`. The other clauses give the
stated coefficient. This theorem from the literature is an explicit input. -/
def OddProgressionPrimeBound : Prop :=
  ∀ m k : ℕ, 2 ≤ k → 2*k < m → m % 2 = 1 → (m,k) ∉ progressionExceptions →
    ∃ p s : ℕ, p.Prime ∧ s < k ∧ p ∣ m+2*s ∧
      (m ≤ p ∨ tenTimesCoefficient k*k < 10*p)

private def middleExceptions : List (ℕ × ℕ × ℕ) := do
  let (m,k) ← progressionExceptions
  let parity ← [0,1]
  let t := 2*(k-1)+parity
  let n := m+t
  let i ← [t+1,t+2]
  let j ← List.range (n/2+1)
  if 4 ≤ i ∧ i < j ∧ 10*(i+(n-2*j)-1) ≤ tenTimesCoefficient k*k then
    [(n,i,j)] else []

private def hasCarry (p n j : ℕ) : Bool :=
  (List.range (Nat.log p n+1)).any (fun a =>
    decide (0 < a ∧ n % p^a < j % p^a))

private theorem dvd_of_hasCarry {p n j : ℕ} (hp : p.Prime) (hj : j ≤ n)
    (hc : hasCarry p n j = true) : p ∣ n.choose j := by
  unfold hasCarry at hc
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hc
  obtain ⟨ha0,halt⟩ := decide_eq_true_eq.mp ha
  by_contra hndvd
  have hrel := no_carry_at_power hp hj ha0 hndvd
  have hle : j % p^a ≤ n % p^a := hrel ▸ Nat.le_add_right _ _
  exact (Nat.not_lt_of_ge hle) halt

private def hasCommon (t : ℕ × ℕ × ℕ) : Bool :=
  let (n,i,j) := t
  (List.range (n+1)).any (fun p =>
    decide (i ≤ p ∧ p.Prime) && (hasCarry p n i && hasCarry p n j))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem checked_middle_exceptions : middleExceptions.all hasCommon = true := by
  decide +kernel

private theorem common_of_middle_exception {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hm : (n,i,j) ∈ middleExceptions) :
    ∃ p, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hc := List.all_eq_true.mp checked_middle_exceptions (n,i,j) hm
  unfold hasCommon at hc
  obtain ⟨p,_,h⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at h
  obtain ⟨hprime,hci,hcj⟩ := h
  obtain ⟨hip,hp⟩ := decide_eq_true_eq.mp hprime
  exact ⟨p,hp,hip, Nat.dvd_gcd (dvd_of_hasCarry hp hi hci) (dvd_of_hasCarry hp hj hcj)⟩

private theorem mem_middleExceptions {m k e t n i j : ℕ}
    (hexc : (m,k) ∈ progressionExceptions) (he : e ≤ 1) (ht : t = 2*(k-1)+e)
    (hn : n = m+t) (hi : t < i ∧ i ≤ t+2) (h4 : 4 ≤ i)
    (hij : i < j) (hj : j ≤ n/2)
    (hband : 10*(i+(n-2*j)-1) ≤ tenTimesCoefficient k*k) :
    (n,i,j) ∈ middleExceptions := by
  simp only [middleExceptions, List.bind_eq_flatMap]
  refine List.mem_flatMap.mpr ⟨(m,k),hexc,?_⟩
  refine List.mem_flatMap.mpr ⟨e,?_,?_⟩
  · have : e = 0 ∨ e = 1 := by omega
    simpa using this
  · rw [← ht, ← hn]
    refine List.mem_flatMap.mpr ⟨i,?_,?_⟩
    · have : i = t+1 ∨ i = t+2 := by omega
      simpa using this
    · refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
      rw [if_pos ⟨h4,hij,hband⟩]
      simp

/-- The near-middle band of Erdős 699, conditional on the named odd-progression
prime-factor theorem. All of its finite exceptions are checked by the kernel. -/
theorem common_prime_middle_band (progression : OddProgressionPrimeBound)
    {n i j : ℕ} (h4 : 4 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hband : let d := n-2*j
      let e := 1-d % 2
      let k := (i+1-e)/2
      10*(i+d-1) ≤ tenTimesCoefficient k*k) :
    ∃ p, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  let d := n-2*j
  let e := 1-d % 2
  let k := (i+1-e)/2
  let t := 2*(k-1)+e
  let m := n-t
  have he : e ≤ 1 := by dsimp [e]; omega
  have hk : 2 ≤ k := by dsimp [k]; omega
  have ht : t < i ∧ i ≤ t+2 := by dsimp [t,k]; omega
  have hlen : 2*k ≤ i+1 := by dsimp [k]; omega
  have hn : n = m+t := by dsimp [m]; omega
  have hmSize : i+d+3 ≤ m := by dsimp [m,d]; omega
  have hmLarge : 2*k < m := by omega
  have hmOdd : m % 2 = 1 := by dsimp [m,t,e,d]; omega
  have hhalf : 2*j ≤ n := by omega
  change 10*(i+d-1) ≤ tenTimesCoefficient k*k at hband
  by_cases hExc : (m,k) ∈ progressionExceptions
  · exact common_of_middle_exception (by omega) (by omega)
      (mem_middleExceptions hExc he rfl hn ht h4 hij hj hband)
  obtain ⟨p,s,hp,hs,hdvd,hpBound⟩ := progression m k hk hmLarge hmOdd hExc
  have hcoeff : 47 ≤ tenTimesCoefficient k := by
    unfold tenTimesCoefficient
    split <;> norm_num
    split <;> norm_num
  have hlower : i < p ∧ i+d ≤ p := by
    rcases hpBound with hl | hl
    · omega
    · have hscale : 47*k ≤ tenTimesCoefficient k*k := Nat.mul_le_mul_right k hcoeff
      omega
  let r := t-2*s
  have hrs : 2*s ≤ t := by dsimp [t]; omega
  have hterm : m+2*s = n-r := by dsimp [r]; omega
  have hr : r < i := by dsimp [r]; omega
  have hrParity : r % 2 ≠ d % 2 := by dsimp [r,t,e]; omega
  have hrem : n % p = r := by
    have hd : (n-r) % p = 0 := Nat.mod_eq_zero_of_dvd (hterm ▸ hdvd)
    have hrp : r < p := hr.trans hlower.1
    nth_rw 1 [← Nat.sub_add_cancel (by omega : r ≤ n)]
    rw [Nat.add_mod, hd, Nat.mod_eq_of_lt hrp, zero_add, Nat.mod_eq_of_lt hrp]
  refine ⟨p,hp,hlower.1.le,common_of_opposite_residue hp hlower.1 hij.le hhalf ?_ hlower.2 ?_⟩
  · rwa [hrem]
  · rwa [hrem]

/-- A uniform near-middle conclusion with a bound depending only on `i`. -/
theorem common_prime_middle_uniform (progression : OddProgressionPrimeBound)
    {n i j : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hd : n-2*j ≤ 27*(i-1)/20) :
    ∃ p, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  apply common_prime_middle_band progression hi hij hj
  let d := n-2*j
  let e := 1-d % 2
  let k := (i+1-e)/2
  change 10*(i+d-1) ≤ tenTimesCoefficient k*k
  change d ≤ 27*(i-1)/20 at hd
  have he : e ≤ 1 := by dsimp [e]; omega
  have hk : i-1 ≤ 2*k := by dsimp [k]; omega
  have hcoef : 47 ≤ tenTimesCoefficient k := by
    unfold tenTimesCoefficient
    split <;> norm_num
    split <;> norm_num
  have hscale : 47*k ≤ tenTimesCoefficient k*k := Nat.mul_le_mul_right k hcoef
  omega

/-- The stronger near-middle band for `4 ≤ i ≤ 76`. -/
theorem common_prime_middle_small_index (progression : OddProgressionPrimeBound)
    {n i j : ℕ} (hi : 4 ≤ i) (hsmall : i ≤ 76) (hij : i < j) (hj : j ≤ n/2)
    (hd : n-2*j ≤ 2*(i-1)) :
    ∃ p, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  apply common_prime_middle_band progression hi hij hj
  let d := n-2*j
  let e := 1-d % 2
  let k := (i+1-e)/2
  change 10*(i+d-1) ≤ tenTimesCoefficient k*k
  change d ≤ 2*(i-1) at hd
  have he : e ≤ 1 := by dsimp [e]; omega
  have hklo : i-1 ≤ 2*k := by dsimp [k]; omega
  have hkhi : k ≤ 38 := by dsimp [k]; omega
  simp only [tenTimesCoefficient, if_pos hkhi]
  omega

end Erdos699Localization
