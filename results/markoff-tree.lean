import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-- Vieta's involution strictly lowers a sorted positive Markoff triple away from the two seeds. -/
theorem markoffVietaDescent {x y m : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m)
    (hy : 1 < y) (heq : x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m) :
    0 < 3 * x * y - m ∧ 3 * x * y - m < y ∧ y < m ∧
      x ^ 2 + y ^ 2 + (3 * x * y - m) ^ 2 = 3 * x * y * (3 * x * y - m) := by
  let w := 3 * x * y - m
  change 0 < w ∧ w < y ∧ y < m ∧ x ^ 2 + y ^ 2 + w ^ 2 = 3 * x * y * w
  have hm : 0 < m := hx.trans_le (hxy.trans hym)
  have hsum : m + w = 3 * x * y := by dsimp [w]; ring
  have hprod : m * w = x ^ 2 + y ^ 2 := by dsimp [w]; nlinarith only [heq]
  have hw : 0 < w := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hm.le h))
      (hprod ▸ add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg y))
  have hySq : 1 < y ^ 2 := by
    have : 0 < (y - 1) * (y + 1) := mul_pos (by omega) (by omega)
    nlinarith only [this]
  have hval : x ^ 2 + 2 * y ^ 2 - 3 * x * y ^ 2 < 0 := by
    by_cases h : x = 1
    · subst x
      nlinarith only [hySq]
    · have hx2 : 2 ≤ x := by omega
      have hbound : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
      have hmul := mul_nonneg (sub_nonneg.mpr hx2) (sq_nonneg y)
      nlinarith only [hbound, hmul, hySq]
  have hfactor : (y - m) * (y - w) = x ^ 2 + 2 * y ^ 2 - 3 * x * y ^ 2 := by
    calc
      _ = y ^ 2 - y * (m + w) + m * w := by ring
      _ = _ := by rw [hsum, hprod]; ring
  have hneg : (y - m) * (y - w) < 0 := hfactor ▸ hval
  have hym' : y < m := by
    by_contra! hm'
    have : y = m := le_antisymm hym hm'
    simp [this] at hneg
  have hwy : w < y := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hym) (sub_nonpos.mpr h))) hneg
  refine ⟨hw, hwy, hym', ?_⟩
  calc
    _ = (m + w) * w := by rw [← hprod]; ring
    _ = _ := by rw [hsum]

/-- Sorted Markoff triples produced by starting at the seed and replacing either smaller entry. -/
inductive MarkoffTree : ℤ → ℤ → ℤ → Prop where
  | seed : MarkoffTree 1 1 1
  | left {x y m : ℤ} : MarkoffTree x y m → MarkoffTree x m (3 * x * m - y)
  | right {x y m : ℤ} : MarkoffTree x y m → MarkoffTree y m (3 * y * m - x)

theorem sortedMarkoff_mem_tree {x y m : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m)
    (heq : x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m) : MarkoffTree x y m := by
  have aux : ∀ bound : ℕ, ∀ a b c : ℤ, c.toNat = bound → 0 < a → a ≤ b → b ≤ c →
      a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → MarkoffTree a b c := by
    intro bound
    induction bound using Nat.strong_induction_on with
    | h bound ih =>
      intro a b c hbound ha hab hbc heq
      by_cases hb : 1 < b
      · obtain ⟨hw, hwb, hbc', heq'⟩ := markoffVietaDescent ha hab hbc hb heq
        let w := 3 * a * b - c
        have hp : b.toNat < bound := by omega
        have hrevert : 3 * a * b - w = c := by dsimp [w]; ring
        by_cases hwa : w ≤ a
        · have hpEq : w ^ 2 + a ^ 2 + b ^ 2 = 3 * w * a * b := by
            change a ^ 2 + b ^ 2 + w ^ 2 = 3 * a * b * w at heq'
            nlinarith only [heq']
          have hparent := ih b.toNat hp w a b rfl hw hwa hab hpEq
          exact hrevert ▸ hparent.right
        · have haw : a ≤ w := by omega
          have hpEq : a ^ 2 + w ^ 2 + b ^ 2 = 3 * a * w * b := by
            change a ^ 2 + b ^ 2 + w ^ 2 = 3 * a * b * w at heq'
            nlinarith only [heq']
          have hparent := ih b.toNat hp a w b rfl ha haw hwb.le hpEq
          exact hrevert ▸ hparent.left
      · have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        subst a
        subst b
        have hfac : (c - 1) * (c - 2) = 0 := by nlinarith only [heq]
        rcases mul_eq_zero.mp hfac with h | h
        · have hc : c = 1 := by omega
          exact hc.symm ▸ MarkoffTree.seed
        · have hc : c = 2 := by omega
          subst c
          exact MarkoffTree.seed.left
  exact aux _ _ _ _ rfl hx hxy hym heq

theorem markoffTree_is_sorted {x y m : ℤ} (h : MarkoffTree x y m) :
    0 < x ∧ x ≤ y ∧ y ≤ m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m := by
  induction h with
  | seed => decide
  | @left x y m _ ih =>
    obtain ⟨hx, hxy, hym, heq⟩ := ih
    have hp : 0 ≤ (x - 1) * m := mul_nonneg (by omega) (by omega)
    refine ⟨hx, hxy.trans hym, by nlinarith only [hp, hym, show 0 ≤ m by omega], ?_⟩
    nlinarith only [heq]
  | @right x y m _ ih =>
    obtain ⟨hx, hxy, hym, heq⟩ := ih
    have hp : 0 ≤ (y - 1) * m := mul_nonneg (by omega) (by omega)
    refine ⟨hx.trans_le hxy, hym, by nlinarith only [hp, hxy, hym, show 0 ≤ m by omega], ?_⟩
    nlinarith only [heq]

theorem markoffTree_iff {x y m : ℤ} : MarkoffTree x y m ↔
    0 < x ∧ x ≤ y ∧ y ≤ m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m :=
  ⟨markoffTree_is_sorted, fun ⟨hx, hxy, hym, heq⟩ => sortedMarkoff_mem_tree hx hxy hym heq⟩

namespace MarkoffPaths

abbrev Triple := ℤ × ℤ × ℤ

def root : Triple := (1, 2, 5)

def step (t : Triple) (right : Bool) : Triple :=
  let (x, y, m) := t
  if right then (y, m, 3 * y * m - x) else (x, m, 3 * x * m - y)

/-- The most recent move is stored first so recursion removes the last move made. -/
def atPath : List Bool → Triple
  | [] => root
  | move :: path => step (atPath path) move

def OrderedPositive (t : Triple) : Prop :=
  0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2

theorem step_ordered {t : Triple} (h : OrderedPositive t) (right : Bool) :
    OrderedPositive (step t right) ∧ t.2.2 < (step t right).2.2 := by
  obtain ⟨x, y, m⟩ := t
  obtain ⟨hx, hxy, hym⟩ := h
  change 0 < x at hx
  change x < y at hxy
  change y < m at hym
  have hm : 0 ≤ m := by omega
  have hleft := mul_nonneg (show 0 ≤ x - 1 by omega) hm
  have hright := mul_nonneg (show 0 ≤ y - 1 by omega) hm
  cases right <;> simp only [step, OrderedPositive, Bool.false_eq_true, if_false, if_true]
  · have hrise : m < 3 * x * m - y := by nlinarith only [hleft, hym, hm]
    exact ⟨⟨hx, hxy.trans hym, hrise⟩, hrise⟩
  · have hrise : m < 3 * y * m - x := by nlinarith only [hright, hxy, hym, hm]
    exact ⟨⟨hx.trans hxy, hym, hrise⟩, hrise⟩

theorem path_ordered (path : List Bool) : OrderedPositive (atPath path) := by
  induction path with
  | nil => norm_num [OrderedPositive, atPath, root]
  | cons right path ih => exact (step_ordered ih right).1

theorem path_max_ge_five (path : List Bool) : 5 ≤ (atPath path).2.2 := by
  induction path with
  | nil => decide
  | cons right path ih => exact ih.trans (step_ordered (path_ordered path) right).2.le

/-- Recover the omitted entry by the Vieta involution, then put the parent in order. -/
def previous (t : Triple) : Triple :=
  let (x, y, m) := t
  let recovered := 3 * x * y - m
  (min x recovered, max x recovered, y)

def wasRight (t : Triple) : Prop := 3 * t.1 * t.2.1 - t.2.2 < t.1

theorem previous_step {t : Triple} (h : OrderedPositive t) (right : Bool) :
    previous (step t right) = t := by
  obtain ⟨x, y, m⟩ := t
  obtain ⟨_, hxy, _⟩ := h
  change x < y at hxy
  cases right <;> simp only [step, previous, Bool.false_eq_true, if_false, if_true]
  · have h : 3 * x * m - (3 * x * m - y) = y := by ring
    simp [h, min_eq_left hxy.le, max_eq_right hxy.le]
  · have h : 3 * y * m - (3 * y * m - x) = x := by ring
    simp [h, min_eq_right hxy.le, max_eq_left hxy.le]

theorem wasRight_step {t : Triple} (h : OrderedPositive t) (right : Bool) :
    wasRight (step t right) ↔ right = true := by
  obtain ⟨x, y, m⟩ := t
  obtain ⟨_, hxy, _⟩ := h
  change x < y at hxy
  cases right
  · have h : 3 * x * m - (3 * x * m - y) = y := by ring
    simp [wasRight, step, h, not_lt_of_ge hxy.le]
  · have h : 3 * y * m - (3 * y * m - x) = x := by ring
    simp [wasRight, step, h, hxy]

theorem atPath_injective : Function.Injective atPath := by
  intro first
  induction first with
  | nil =>
    intro second heq
    cases second with
    | nil => rfl
    | cons dir tail =>
      have hs := (step_ordered (path_ordered tail) dir).2
      have hlow := path_max_ge_five tail
      have hmax := congrArg (fun t : Triple => t.2.2) heq
      change 5 = (step (atPath tail) dir).2.2 at hmax
      omega
  | cons dir tail ih =>
    intro second heq
    cases second with
    | nil =>
      have hs := (step_ordered (path_ordered tail) dir).2
      have hlow := path_max_ge_five tail
      have hmax := congrArg (fun t : Triple => t.2.2) heq
      change (step (atPath tail) dir).2.2 = 5 at hmax
      omega
    | cons dir' tail' =>
      change step (atPath tail) dir = step (atPath tail') dir' at heq
      have hprev := congrArg previous heq
      rw [previous_step (path_ordered tail), previous_step (path_ordered tail')] at hprev
      have turns : (dir = true) ↔ (dir' = true) := by
        rw [← wasRight_step (path_ordered tail) dir, ← wasRight_step (path_ordered tail') dir', heq]
      have hdir : dir = dir' := by cases dir <;> cases dir' <;> simp_all
      rw [hdir, ih hprev]

end MarkoffPaths

namespace MarkoffPaths

def Occurs (t : Triple) : Prop :=
  t = (1, 1, 1) ∨ t = (1, 1, 2) ∨ ∃ path, t = atPath path

def InTree (t : Triple) : Prop := MarkoffTree t.1 t.2.1 t.2.2

theorem occurs_step {t : Triple} (h : Occurs t) (right : Bool) : Occurs (step t right) := by
  rcases h with rfl | rfl | ⟨path, rfl⟩
  · right; left
    cases right <;> decide
  · right; right
    exact ⟨[], by cases right <;> decide⟩
  · exact Or.inr (Or.inr ⟨right :: path, rfl⟩)

theorem inTree_occurs {t : Triple} (h : InTree t) : Occurs t := by
  obtain ⟨x, y, m⟩ := t
  change MarkoffTree x y m at h
  induction h with
  | seed => exact Or.inl rfl
  | left _ ih => exact occurs_step ih false
  | right _ ih => exact occurs_step ih true

theorem inTree_step {t : Triple} (h : InTree t) (right : Bool) : InTree (step t right) := by
  obtain ⟨x, y, m⟩ := t
  cases right
  · exact h.left
  · exact h.right

theorem path_inTree (path : List Bool) : InTree (atPath path) := by
  induction path with
  | nil => exact MarkoffTree.seed.left.left
  | cons right path ih => exact inTree_step ih right

/-- Largest-coordinate uniqueness for sorted Markoff triples. -/
def Uniqueness : Prop :=
  ∀ t u : Triple, InTree t → InTree u → t.2.2 = u.2.2 → t = u

/-- The uniqueness conjecture is equivalent to injectivity of the largest-entry map on paths. -/
theorem path_max_injective_iff_uniqueness :
    Function.Injective (fun path => (atPath path).2.2) ↔ Uniqueness := by
  constructor
  · intro hinj t u ht hu hmax
    rcases inTree_occurs ht with rfl | rfl | ⟨p, rfl⟩ <;>
      rcases inTree_occurs hu with rfl | rfl | ⟨q, rfl⟩
    · rfl
    · norm_num at hmax
    · have hq := path_max_ge_five q
      change 1 = (atPath q).2.2 at hmax
      omega
    · norm_num at hmax
    · rfl
    · have hq := path_max_ge_five q
      change 2 = (atPath q).2.2 at hmax
      omega
    · have hp := path_max_ge_five p
      change (atPath p).2.2 = 1 at hmax
      omega
    · have hp := path_max_ge_five p
      change (atPath p).2.2 = 2 at hmax
      omega
    · exact congrArg atPath (hinj hmax)
  · intro hunique p q hmax
    exact atPath_injective (hunique _ _ (path_inTree p) (path_inTree q) hmax)

end MarkoffPaths

namespace MarkoffPaths

def SortedNat (x y m : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m

theorem inTree_iff_sortedNat (x y m : ℕ) :
    InTree ((x : ℤ), (y : ℤ), (m : ℤ)) ↔ SortedNat x y m := by
  change MarkoffTree (x : ℤ) (y : ℤ) (m : ℤ) ↔ SortedNat x y m
  rw [markoffTree_iff]
  simp only [SortedNat]
  norm_cast

/-- The arithmetic statement in OEIS A305312 is equivalent to injectivity on binary paths. -/
theorem frobenius_iff_path_max_injective :
    (∀ m x₁ y₁ x₂ y₂ : ℕ, SortedNat x₁ y₁ m → SortedNat x₂ y₂ m →
      x₁ = x₂ ∧ y₁ = y₂) ↔ Function.Injective (fun path => (atPath path).2.2) := by
  rw [path_max_injective_iff_uniqueness]
  constructor
  · intro h
    rintro ⟨x₁, y₁, m⟩ ⟨x₂, y₂, m₂⟩ ht₁ ht₂ hm
    change m = m₂ at hm
    subst m₂
    obtain ⟨hx₁, hxy₁, hym, _⟩ := markoffTree_is_sorted ht₁
    obtain ⟨hx₂, hxy₂, _, _⟩ := markoffTree_is_sorted ht₂
    have cx₁ : (x₁.toNat : ℤ) = x₁ := Int.toNat_of_nonneg hx₁.le
    have cy₁ : (y₁.toNat : ℤ) = y₁ := Int.toNat_of_nonneg (hx₁.le.trans hxy₁)
    have cx₂ : (x₂.toNat : ℤ) = x₂ := Int.toNat_of_nonneg hx₂.le
    have cy₂ : (y₂.toNat : ℤ) = y₂ := Int.toNat_of_nonneg (hx₂.le.trans hxy₂)
    have cm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (hx₁.le.trans (hxy₁.trans hym))
    have h₁ : SortedNat x₁.toNat y₁.toNat m.toNat := by
      apply (inTree_iff_sortedNat _ _ _).mp
      rw [cx₁, cy₁, cm]
      exact ht₁
    have h₂ : SortedNat x₂.toNat y₂.toNat m.toNat := by
      apply (inTree_iff_sortedNat _ _ _).mp
      rw [cx₂, cy₂, cm]
      exact ht₂
    obtain ⟨ex, ey⟩ := h _ _ _ _ _ h₁ h₂
    have ex' : x₁ = x₂ := by rw [← cx₁, ← cx₂, ex]
    have ey' : y₁ = y₂ := by rw [← cy₁, ← cy₂, ey]
    rw [ex', ey']
  · intro h m x₁ y₁ x₂ y₂ h₁ h₂
    have h₁' := (inTree_iff_sortedNat _ _ _).mpr h₁
    have h₂' := (inTree_iff_sortedNat _ _ _).mpr h₂
    have heq := h _ _ h₁' h₂' rfl
    have ex := congrArg (fun t : Triple => t.1) heq
    have ey := congrArg (fun t : Triple => t.2.1) heq
    change (x₁ : ℤ) = (x₂ : ℤ) at ex
    change (y₁ : ℤ) = (y₂ : ℤ) at ey
    exact ⟨by exact_mod_cast ex, by exact_mod_cast ey⟩

end MarkoffPaths

namespace MarkoffPaths

/-- Paths of length `n`, in the right-before-left order used by A327345. -/
def pathRow : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (pathRow n).flatMap fun p => [true :: p, false :: p]

def tripleRow : ℕ → List Triple
  | 0 => [root]
  | n + 1 => (tripleRow n).flatMap fun t => [step t true, step t false]

theorem pathRow_map (n : ℕ) : (pathRow n).map atPath = tripleRow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathRow, tripleRow, ← ih, List.map_flatMap, List.flatMap_map]
    rfl

theorem mem_pathRow_iff (p : List Bool) (n : ℕ) : p ∈ pathRow n ↔ p.length = n := by
  induction n generalizing p with
  | zero => cases p <;> simp [pathRow]
  | succ n ih =>
    rw [pathRow, List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [(ih q).mp hq]
    · cases p with
      | nil => simp
      | cons move tail =>
        intro hp
        have htail : tail.length = n := by simpa using congrArg Nat.pred hp
        exact ⟨tail, (ih tail).mpr htail, by cases move <;> simp⟩

theorem pathRow_nodup (n : ℕ) : (pathRow n).Nodup := by
  induction n with
  | zero => simp [pathRow]
  | succ n ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => by simp, ih.imp ?_⟩
    intro p q hpq
    refine List.disjoint_left.mpr ?_
    intro w hp hq
    have hpt : w.tail = p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
    have hqt : w.tail = q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
    exact hpq (hpt.symm.trans hqt)

abbrev Position := Σ n : ℕ, Fin (pathRow n).length

def pathAtPosition (p : Position) : List Bool := (pathRow p.1).get p.2

theorem pathAtPosition_bijective : Function.Bijective pathAtPosition := by
  constructor
  · rintro ⟨n, i⟩ ⟨m, j⟩ heq
    change (pathRow n).get i = (pathRow m).get j at heq
    have hin := (mem_pathRow_iff _ _).mp (List.get_mem (pathRow n) i)
    have hjm := (mem_pathRow_iff _ _).mp (List.get_mem (pathRow m) j)
    have hnm : n = m := hin.symm.trans ((congrArg List.length heq).trans hjm)
    subst m
    have hij : i.val = j.val := (List.getElem_inj (pathRow_nodup n)).mp heq
    exact congrArg (Sigma.mk n) (Fin.ext hij)
  · intro p
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_pathRow_iff p p.length).mpr rfl)
    exact ⟨⟨p.length, i⟩, hi⟩

def indexedMaximum (p : Position) : ℤ := (atPath (pathAtPosition p)).2.2

def maximumWithSeeds : Fin 2 ⊕ Position → ℤ
  | .inl i => (i.val : ℤ) + 1
  | .inr p => indexedMaximum p

theorem indexedMaximum_injective_iff : Function.Injective indexedMaximum ↔
    Function.Injective (fun path => (atPath path).2.2) := by
  constructor
  · intro hinj p q heq
    obtain ⟨i, hi⟩ := pathAtPosition_bijective.surjective p
    obtain ⟨j, hj⟩ := pathAtPosition_bijective.surjective q
    have hij : indexedMaximum i = indexedMaximum j := by simpa [indexedMaximum, hi, hj] using heq
    exact hi.symm.trans ((congrArg pathAtPosition (hinj hij)).trans hj)
  · intro hinj i j hij
    exact pathAtPosition_bijective.injective (hinj hij)

theorem maximumWithSeeds_injective_iff :
    Function.Injective maximumWithSeeds ↔ Function.Injective indexedMaximum := by
  constructor
  · intro hinj i j hij
    have h : maximumWithSeeds (.inr i) = maximumWithSeeds (.inr j) := hij
    exact Sum.inr.inj (hinj h)
  · intro hinj first second heq
    cases first with
    | inl i =>
      cases second with
      | inl j =>
        change (i.val : ℤ) + 1 = (j.val : ℤ) + 1 at heq
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr q =>
        have h := path_max_ge_five (pathAtPosition q)
        have hi := i.isLt
        change (i.val : ℤ) + 1 = (atPath (pathAtPosition q)).2.2 at heq
        omega
    | inr p =>
      cases second with
      | inl j =>
        have h := path_max_ge_five (pathAtPosition p)
        have hj := j.isLt
        change (atPath (pathAtPosition p)).2.2 = (j.val : ℤ) + 1 at heq
        omega
      | inr q => exact congrArg Sum.inr (hinj heq)

/-- The arithmetic uniqueness conjecture and the injectivity of the ordered tree maxima agree. -/
theorem frobenius_iff_ordered_tree_maxima :
    (∀ m x₁ y₁ x₂ y₂ : ℕ, SortedNat x₁ y₁ m → SortedNat x₂ y₂ m →
      x₁ = x₂ ∧ y₁ = y₂) ↔ Function.Injective maximumWithSeeds :=
  frobenius_iff_path_max_injective.trans
    (indexedMaximum_injective_iff.symm.trans maximumWithSeeds_injective_iff.symm)

end MarkoffPaths
