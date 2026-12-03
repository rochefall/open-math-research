import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Sublattice tilings by Voronoi clusters

The set of cell centers tiles by sublattice translations precisely when it is a
complete set of quotient representatives. The two examples agree with the
registered statement for MathOverflow question 477089.
-/

namespace VoronoiCluster

/-- A cell-center tile is a complete set of representatives for the fibers of its
quotient homomorphism. -/
theorem tiles_ker_iff {A B : Type*} [AddGroup A] [AddGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (S : Set A) :
    (∀ z : A, ∃! q : A × A, q.1 ∈ f.ker ∧ q.2 ∈ S ∧ q.1 + q.2 = z) ↔
      Function.Bijective (fun s : S => f s.val) := by
  constructor
  · intro h
    constructor
    · intro a b hab
      obtain ⟨q, _, hq⟩ := h a.val
      have ha : (0, a.val) = q := hq _ ⟨f.ker.zero_mem, a.property, zero_add _⟩
      have hb : (a.val - b.val, b.val) = q := hq _
        ⟨by simpa only [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] using hab,
          b.property, sub_add_cancel _ _⟩
      exact Subtype.ext (congrArg Prod.snd (ha.trans hb.symm))
    · intro y
      obtain ⟨z, rfl⟩ := hf y
      obtain ⟨q, ⟨hk, hs, hsum⟩, _⟩ := h z
      refine ⟨⟨q.2, hs⟩, ?_⟩
      rw [← hsum, map_add, AddMonoidHom.mem_ker.mp hk, zero_add]
  · rintro ⟨hinj, hsurj⟩ z
    obtain ⟨s, hs⟩ := hsurj (f z)
    refine ⟨(z - s.val, s.val), ⟨?_, s.property, sub_add_cancel _ _⟩, ?_⟩
    · change f s.val = f z at hs
      rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      have hb' : f b = f z := by
        rw [← hab, map_add, AddMonoidHom.mem_ker.mp ha, zero_add]
      have he : (⟨b, hb⟩ : S) = s := hinj (hb'.trans hs.symm)
      have he' : b = s.val := congrArg Subtype.val he
      exact Prod.ext ((eq_sub_of_add_eq hab).trans (congrArg (z - ·) he')) he'

def residue (m : ℕ) (c : ZMod m) : ℤ × ℤ →+ ZMod m where
  toFun p := (p.1 : ZMod m) + c * (p.2 : ZMod m)
  map_zero' := by simp
  map_add' p q := by
    simp [mul_add, add_assoc, add_left_comm]

theorem tiles_subgroup_iff {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (S : Set A) :
    (∀ z : A, ∃! q : A × A, q.1 ∈ K ∧ q.2 ∈ S ∧ q.1 + q.2 = z) ↔
      Function.Bijective (fun s : S => (QuotientAddGroup.mk' K) s.val) := by
  simpa using tiles_ker_iff (QuotientAddGroup.mk' K)
    (QuotientAddGroup.mk'_surjective K) S

theorem finset_bijective_of_image {A B : Type*} [DecidableEq B] [Fintype B]
    (S : Finset A) (f : A → B) (hc : (S.image f).card = S.card)
    (hi : S.image f = Finset.univ) :
    Function.Bijective (fun s : (S : Set A) => f s.val) := by
  have inj : Set.InjOn f (S : Set A) := Finset.card_image_iff.mp hc
  refine ⟨fun a b hab => Subtype.ext (inj a.property b.property hab), ?_⟩
  intro y
  have hy : y ∈ S.image f := hi.symm ▸ Finset.mem_univ y
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨⟨s, hs⟩, rfl⟩

theorem residue_surjective (m : ℕ) (c : ZMod m) : Function.Surjective (residue m c) := by
  intro z
  refine ⟨(ZMod.cast z, 0), ?_⟩
  simp [residue]

end VoronoiCluster

namespace OMA.S_mo_477089


/-- The plus-shaped cluster of the square lattice. -/
def plus : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The seven-hexagon rosette of the Eisenstein lattice, in the basis `1, ω`. -/
def rosette : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}


/-- Both example tiles are complete residue systems, modulo 5 and 7 respectively. -/
theorem main :
    (∃ L' : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ,
      ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ L' ∧ q.2 ∈ plus ∧ q.1 + q.2 = z) ∧
    (∃ L' : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ,
      ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ L' ∧ q.2 ∈ rosette ∧ q.1 + q.2 = z) := by
  open VoronoiCluster in
  constructor
  · refine ⟨(residue 5 2).ker, (tiles_ker_iff _ (residue_surjective 5 2) _).mpr ?_⟩
    exact finset_bijective_of_image plus (residue 5 2) (by decide +kernel)
      (by decide +kernel)
  · refine ⟨(residue 7 2).ker, (tiles_ker_iff _ (residue_surjective 7 2) _).mpr ?_⟩
    exact finset_bijective_of_image rosette (residue 7 2) (by decide +kernel)
      (by decide +kernel)

end OMA.S_mo_477089

#print axioms VoronoiCluster.tiles_subgroup_iff
#print axioms OMA.S_mo_477089.main

namespace VoronoiCluster

abbrev Residue := ZMod 23

/-- The twice-scaled residues of the origin, the three singletons, and the
eight positive subset sums containing the fourth coordinate. -/
def cluster23 (a b c d : Residue) : List Residue :=
  0 :: [a, b, c, d, a+d, b+d, c+d, a+b+d, a+c+d, b+c+d, a+b+c+d].flatMap
    (fun x => [2*x, -(2*x)])

theorem no_cluster23 (a b c d : Residue) : ¬ (cluster23 a b c d).Nodup := by
  intro h
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hset : (cluster23 a b c d).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup h, ZMod.card]
    rfl
  have hp : List.Perm (cluster23 a b c d) (List.finRange 23) := by
    apply (List.perm_ext_iff_of_nodup h (List.nodup_finRange _)).mpr
    intro x
    simp only [← List.mem_toFinset, hset, Finset.mem_univ, true_iff]
    exact List.mem_finRange x
  have hmoment (k : ℕ) :
      ((cluster23 a b c d).map (· ^ k)).sum =
        ((List.finRange 23).map (fun x => (x : Residue) ^ k)).sum :=
    (hp.map _).sum_eq
  have hbase2 : ((List.finRange 23).map (fun x => (x : Residue) ^ 2)).sum = 0 := by
    decide +kernel
  have hbase4 : ((List.finRange 23).map (fun x => (x : Residue) ^ 4)).sum = 0 := by
    decide +kernel
  let s : Residue := a ^ 2 + b ^ 2 + c ^ 2
  let t : Residue := (2*d + a + b + c) ^ 2
  have hform2 : ((cluster23 a b c d).map (· ^ 2)).sum = 24*s + 16*t := by
    simp only [cluster23, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    dsimp [s, t]
    ring
  have hform4 : ((cluster23 a b c d).map (· ^ 4)).sum =
      48*s^2 + 16*t^2 + 96*s*t := by
    simp only [cluster23, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    dsimp [s, t]
    ring
  have hs : s = 7*t := by
    have h2 : 24*s + 16*t = 0 := hform2.symm.trans ((hmoment 2).trans hbase2)
    have h24 : (24 : Residue) = 1 := by decide +kernel
    have h16 : (16 : Residue) = -7 := by decide +kernel
    rwa [h24, h16, one_mul, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h2
  have ht : t = 0 := by
    have h4 : 48*s^2 + 16*t^2 + 96*s*t = 0 := hform4.symm.trans ((hmoment 4).trans hbase4)
    rw [hs] at h4
    have ht2 : t^2 = 0 := by
      have hfactor : 48 * (7*t)^2 + 16*t^2 + 96*(7*t)*t =
          (3040 : Residue) * t^2 := by ring
      have hcoef : (3040 : Residue) = 4 := by decide +kernel
      rw [hfactor, hcoef] at h4
      exact (mul_eq_zero.mp h4).resolve_left (by decide +kernel)
    exact eq_zero_of_pow_eq_zero ht2
  have hcenter : 2*d + a + b + c = 0 := eq_zero_of_pow_eq_zero ht
  have hendpoints : 2*d = -(2*(a+b+c+d)) := by
    linear_combination (2 : Residue) * hcenter
  simp only [cluster23, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.nodup_cons] at h
  have hf : 2*d ∉ [-(2*d), 2*(a+d), -(2*(a+d)), 2*(b+d), -(2*(b+d)),
        2*(c+d), -(2*(c+d)), 2*(a+b+d), -(2*(a+b+d)), 2*(a+c+d),
        -(2*(a+c+d)), 2*(b+c+d), -(2*(b+c+d)), 2*(a+b+c+d), -(2*(a+b+c+d))] :=
    h.2.2.2.2.2.2.2.1
  exact hf (by simp [hendpoints])

#print axioms no_cluster23

end VoronoiCluster
