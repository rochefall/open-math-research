import FormalConjectures.Mathoverflow.«434111»
import FormalConjectures.ErdosProblems.«427»
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Composite runs in the sums of an even number of primes

The implication from Shiu's published theorem on consecutive primes in a
residue class to arbitrarily late runs of composite even-indexed prime sums.
-/

namespace PrimeSumCompositeRuns

open Finset Nat
open scoped BigOperators

open MathOverflow434111 (S)

private theorem nth_prime_is_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem index_le_sum (n : ℕ) : n ≤ S n := by
  unfold MathOverflow434111.S
  calc
    n = ∑ i ∈ Finset.range n, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
      Finset.sum_le_sum fun i _ => (nth_prime_is_prime i).pos

/-- For every length and every lower bound on the start there is a run of that
length in which none of the even-indexed partial sums is prime. -/
theorem composite_runs_of_shiu (hShiu : Erdos427.ShiuTheorem) (len start : ℕ) :
    ∃ n : ℕ, start < n ∧ ∀ j < len, ¬ (S (2*(n+j))).Prime := by
  let q (j : ℕ) := Nat.nth Nat.Prime (j+1)
  have hq (j : ℕ) : (q j).Prime := nth_prime_is_prime _
  have hqOdd (j : ℕ) : Odd (q j) := by
    apply (hq j).odd_of_ne_two
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime)
      (show 0 < j+1 by omega : 0 < j+1)
    simpa [q] using ne_of_gt h
  let M := ∏ j ∈ Finset.range len, q j
  have hM0 : M ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (hq j).ne_zero
  have hMOdd : Odd M := by
    unfold M
    exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) (by simp)
      (fun j _ => hqOdd j)
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hprod (j : ℕ) (hj : j < len) : q j ∣ M :=
    Finset.dvd_prod_of_mem q (Finset.mem_range.mpr hj)
  let a (j : ℕ) := q j - (2*j) % q j
  have hCo : Set.Pairwise (↑(Finset.range len) : Set ℕ) (fun i j => (q i).Coprime (q j)) := by
    intro i _ j _ hij
    apply (Nat.coprime_primes (hq i) (hq j)).mpr
    intro heq
    have hindices := (Nat.nth_injective Nat.infinite_setOfPred_prime) heq
    exact hij (by omega)
  let x := Nat.chineseRemainderOfFinset a q (Finset.range len)
    (fun j _ => (hq j).ne_zero) hCo
  have hx : (x : ℕ) < M :=
    Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  have hxj (j : ℕ) (hj : j < len) : (x : ℕ) + 2*j ≡ 0 [MOD q j] := by
    have ha' : a j + (2*j) % q j = q j := by
      have hlt := Nat.mod_lt (2*j) (hq j).pos
      unfold a
      omega
    calc
      (x : ℕ) + 2*j ≡ a j + 2*j [MOD q j] :=
        (x.property j (Finset.mem_range.mpr hj)).add_right _
      _ ≡ a j + (2*j) % q j [MOD q j] := (Nat.mod_modEq _ _).symm.add_left _
      _ ≡ 0 [MOD q j] := by
        rw [ha']
        exact (dvd_refl (q j)).modEq_zero_nat
  let width := 3*M + 2*len + 1
  obtain ⟨b, hb, hbig⟩ :=
    (hShiu width 1 M (by unfold width; omega) (by omega) (by simp)).exists_gt
      (max (2*start) (Nat.nth Nat.Prime len))
  have hblock (i : ℕ) (hi : i < width) : Nat.nth Nat.Prime (b+i) ≡ 1 [MOD M] :=
    hb _ (Finset.mem_image.mpr ⟨b+i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
  have hcalc (t : ℕ) (ht : t ≤ width) : S (b+t) ≡ S b + t [MOD M] := by
    have hsum : ∑ i ∈ Finset.range t, Nat.nth Nat.Prime (b+i) ≡ t [MOD M] := by
      calc
        ∑ i ∈ Finset.range t, Nat.nth Nat.Prime (b+i)
            ≡ ∑ _i ∈ Finset.range t, 1 [MOD M] :=
          Nat.ModEq.sum fun i hi => hblock i ((Finset.mem_range.mp hi).trans_le ht)
        _ = t := by simp
    unfold MathOverflow434111.S
    rw [Finset.sum_range_add]
    exact hsum.add_left _
  let c := (x : ℕ) + M - S b % M
  have hc : S b + c ≡ (x : ℕ) [MOD M] := by
    have hlt := Nat.mod_lt (S b) hMpos
    have he : S b % M + c = (x : ℕ) + M := by unfold c; omega
    calc
      S b + c ≡ S b % M + c [MOD M] := (Nat.mod_modEq _ _).symm.add_right _
      _ ≡ (x : ℕ) [MOD M] := by
        rw [he]
        exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)).symm
  let t := if (b+c) % 2 = 0 then c else c+M
  have hphase : S b + t ≡ (x : ℕ) [MOD M] := by
    unfold t
    split
    · exact hc
    · rw [← Nat.add_assoc]
      exact Nat.modEq_add_modulus_iff.mpr hc.symm |>.symm
  have heven : (b+t) % 2 = 0 := by
    have hodd := Nat.odd_iff.mp hMOdd
    unfold t
    split
    · assumption
    · omega
  let n := (b+t)/2
  have hn : 2*n = b+t := by unfold n; omega
  have hb_start : 2*start < b := (le_max_left _ _).trans_lt hbig
  refine ⟨n, by omega, ?_⟩
  intro j hj
  have htwidth : t+2*j ≤ width := by
    unfold t c width
    split <;> omega
  have hglobal : S (2*(n+j)) ≡ (x : ℕ)+2*j [MOD M] := by
    have hind : 2*(n+j) = b+(t+2*j) := by omega
    rw [hind]
    exact (hcalc _ htwidth).trans (by rw [← Nat.add_assoc]; exact hphase.add_right _)
  have hlocal : S (2*(n+j)) ≡ 0 [MOD q j] :=
    (hglobal.of_dvd (hprod j hj)).trans (hxj j hj)
  have hqsmall : q j ≤ Nat.nth Nat.Prime len :=
    (Nat.nth_monotone Nat.infinite_setOfPred_prime) (by omega)
  have hq_lt : q j < b := hqsmall.trans_lt ((le_max_right _ _).trans_lt hbig)
  have hsum_gt : q j < S (2*(n+j)) :=
    (show q j < 2*(n+j) by omega).trans_le (index_le_sum _)
  exact Nat.not_prime_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp hlocal) (hq j).two_le hsum_gt

end PrimeSumCompositeRuns
