import OMAStatements.S_mo_477089
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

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

open OMA.S_mo_477089 VoronoiCluster in
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  constructor
  · refine ⟨(residue 5 2).ker, (tiles_ker_iff _ (residue_surjective 5 2) _).mpr ?_⟩
    exact finset_bijective_of_image plus (residue 5 2) (by decide +kernel)
      (by decide +kernel)
  · refine ⟨(residue 7 2).ker, (tiles_ker_iff _ (residue_surjective 7 2) _).mpr ?_⟩
    exact finset_bijective_of_image rosette (residue 7 2) (by decide +kernel)
      (by decide +kernel)
