import CascadeMemory.Language.Definability.KleeneDefiningSentences
import CascadeMemory.Language.Preservation.VariablesBySort

/-!
# Computing separating and defining sentences with few variables at some sorts and any at others

`Mixed w u xs` contains the pairs of a variable and a sort at which it may be quantified, if any variable may be at the
sorts `s` with `u s = true`, and at the others only the `x` of the list `xs` with `w x s = true`.

For tables with finite supports, `separationMixed` returns a sentence with these quantifiers that holds in the first
table and fails in the second, whenever there is one (`separationMixed_eq_some`, `separationMixed_eq_none_iff`);
`definingMixed` returns one that holds at the tables of one list and fails at those of another (`definingMixed_eq_some`,
`definingMixed_eq_none_iff`); and `kleeneDefiningMixed` returns one with prescribed strong Kleene truth and falsity sets
(`kleeneDefiningMixed_eq_some`, `kleeneDefiningMixed_eq_none_iff`).  The search uses at the sorts without a limit one
more variable than there are memberships listed in the first table.
-/

set_option autoImplicit false

namespace Cascade.Language.Table

open Definability

variable {σ : Signature}

/-- Any variable at the sorts where `u` is `true`, and at the others the variables of `xs` that `w` allows. -/
def Mixed (w : ℕ → σ.sort → Bool) (u : σ.sort → Bool) (xs : List ℕ) : Set (ℕ × σ.sort) :=
  {p | u p.2 = true ∨ p.1 ∈ xs ∧ w p.1 p.2 = true}

/-- The variables below `N` as `w` allows them, at sorts where `u` is `false`, and the others where it is `true`. -/
def splitAt (w : ℕ → σ.sort → Bool) (u : σ.sort → Bool) (N x : ℕ) (s : σ.sort) : Bool :=
  if x < N then w x s && !u s else u s

variable {T U : Table σ}

/-- A sentence with quantifiers from `Mixed w u xs`, positive in the symbols of `a` and negative in those of `b`, that
holds in `T` and fails in `U`. -/
def separationMixed (S : T.Support) (S' : U.Support) (a b : σ.rel → Bool) (w : ℕ → σ.sort → Bool) (u : σ.sort → Bool)
    (xs : List ℕ) : Option (Formula σ) :=
  separationWithin S S' a b (splitAt w u (xs.sum + 1))
    (xs ++ List.range' (xs.sum + 1) (S.members.length + 1))

variable {S : T.Support} {S' : U.Support} {a b : σ.rel → Bool} {w : ℕ → σ.sort → Bool} {u : σ.sort → Bool}
  {xs : List ℕ}

theorem separationMixed_eq_some {φ : Formula σ} (h : separationMixed S S' a b w u xs = some φ) :
    φ ∈ WithinVars Set.univ (Mixed w u xs) {r | a r = true} {r | b r = true} ∧ sat T.toInterp Assign.empty φ ∧
      ¬ sat U.toInterp Assign.empty φ := by
  refine (separationWithin_eq_some h).imp_left fun h => ⟨h.1, h.2.mono (Set.subset_univ _) fun x hx s hs => ?_⟩
  simp only [Set.mem_setOf_eq, splitAt, List.mem_append, List.mem_range'_1] at hx hs
  split at hs
  · simp only [Bool.and_eq_true] at hs
    exact .inr ⟨hx.resolve_right (by omega), hs.1⟩
  · exact .inl hs

theorem separationMixed_eq_none_iff : separationMixed S S' a b w u xs = none ↔
    Carries (WithinVars Set.univ (Mixed w u xs) {r | a r = true} {r | b r = true}) T.toInterp Assign.empty
      U.toInterp Assign.empty := by
  constructor
  swap
  · intro h
    cases hs : separationMixed S S' a b w u xs with
    | none => rfl
    | some φ =>
      obtain ⟨h1, h2, h3⟩ := separationMixed_eq_some hs
      exact (h3 (h φ h1 h2)).elim
  intro h φ hφ
  have card : ({x | x ∈ List.range' (xs.sum + 1) (S.members.length + 1)} : Set ℕ).encard = S.members.length + 1 := by
    rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup List.nodup_range',
      List.length_range']
    rfl
  have ample : Ample {x | x ∈ xs ++ List.range' (xs.sum + 1) (S.members.length + 1)}
      {p | splitAt w u (xs.sum + 1) p.1 p.2 = true} T.toInterp U.toInterp {s | u s = true}
      fun _ => {x | x ∈ List.range' (xs.sum + 1) (S.members.length + 1)} := by
    refine ⟨fun s hs z hz => ⟨List.mem_append_right _ hz, ?_⟩, fun s hs z hz t ht => ⟨?_, rfl⟩,
      fun _ _ => List.finite_toSet _, fun s hs => .inl ((min_le_left _ _).trans_lt ?_)⟩
    · have := (List.mem_range'_1.1 hz).1
      have hz : ¬ z < xs.sum + 1 := by omega
      simpa only [Set.mem_setOf_eq, splitAt, if_neg hz] using hs
    · have := (List.mem_range'_1.1 hz).1
      have hz : ¬ z < xs.sum + 1 := by omega
      simpa only [Set.mem_setOf_eq, splitAt, if_neg hz] using ht
    · rw [card]
      have sub : pool T.toInterp {s | u s = true}
          (fun _ => {x | x ∈ List.range' (xs.sum + 1) (S.members.length + 1)}) s ⊆
            ⋃ s, T.toInterp.dom s := fun e ⟨t, _, _, h⟩ => Set.mem_iUnion.2 ⟨t, h⟩
      refine ((Set.encard_le_encard sub).trans (encard_dom_le S)).trans_lt ?_
      exact_mod_cast Nat.lt_succ_self _
  refine (carries_pooled_iff (fun s => List.finite_toSet (T.dom s)) (fun s => List.finite_toSet (U.dom s)) ample).2
    (separationWithin_eq_none_iff.1 h) φ ⟨hφ.1, hφ.2.mono subset_rfl fun x _ s hs => ?_⟩
  by_cases hu : u s = true
  · exact .inl hu
  obtain ⟨hx, hw⟩ := hs.resolve_left hu
  have hN : x < xs.sum + 1 := Nat.lt_succ_of_le (List.le_sum_of_mem hx)
  have hw : w x s = true := hw
  exact .inr ⟨List.mem_append_left _ hx, by simp only [Set.mem_setOf_eq, splitAt, if_pos hN]; simp [hw, hu]⟩

/-- A sentence with quantifiers from `Mixed w u xs`, positive in the symbols of `a` and negative in those of `b`, that
holds at the tables of `P` and fails at those of `N`. -/
def definingMixed (a b : σ.rel → Bool) (w : ℕ → σ.sort → Bool) (u : σ.sort → Bool) (xs : List ℕ) :
    (P N : List (Σ T : Table σ, T.Support)) → Option (Formula σ) :=
  between fun p q => separationMixed p.2 q.2 a b w u xs

section Defining

variable {P N : List (Σ T : Table σ, T.Support)}

theorem definingMixed_eq_some {φ : Formula σ} (h : definingMixed a b w u xs P N = some φ) :
    φ ∈ WithinVars Set.univ (Mixed w u xs) {r | a r = true} {r | b r = true} ∧
      (∀ p ∈ P, sat p.1.toInterp Assign.empty φ) ∧ ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty φ :=
  between_eq_some (M := fun p : Σ T : Table σ, T.Support => p.1.toInterp)
    latticeClosed_withinVars (fun _ _ _ => separationMixed_eq_some) h

theorem definingMixed_eq_none_iff : definingMixed a b w u xs P N = none ↔
    ¬ ∃ φ ∈ WithinVars Set.univ (Mixed w u xs) {r | a r = true} {r | b r = true},
      (∀ p ∈ P, sat p.1.toInterp Assign.empty φ) ∧ ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty φ :=
  between_eq_none_iff (M := fun p : Σ T : Table σ, T.Support => p.1.toInterp)
    latticeClosed_withinVars (fun _ _ _ => separationMixed_eq_some) fun _ _ => separationMixed_eq_none_iff.1

end Defining

/-! ## Prescribed truth and falsity -/

section Prescribed

variable {α : Type} {M : α → Σ T : Table σ.signed, T.Support} {t f : α → Bool} {l : List α}

/-- A sentence with quantifiers from `Mixed w u xs` that is true at exactly those members of `l` where `t` is `true`,
and false at exactly those where `f` is. -/
def kleeneDefiningMixed (M : α → Σ T : Table σ.signed, T.Support) (t f : α → Bool) (l : List α)
    (w : ℕ → σ.sort → Bool) (u : σ.sort → Bool) (xs : List ℕ) : Option (Formula σ) :=
  (definingMixed (σ := σ.signed) (fun r => r.2) (fun r => !r.2) w u xs (requiredTables M t f l)
    (excludedTables M t f l)).map Formula.unsigned

theorem kleeneDefiningMixed_eq_some {φ : Formula σ} (h : kleeneDefiningMixed M t f l w u xs = some φ) :
    φ.Within Set.univ (Mixed w u xs) ∧ ∀ k ∈ l, (sat (M k).1.toInterp Assign.empty (φ.signed true) ↔ t k = true) ∧
      (¬ sat (M k).1.toInterp Assign.empty (φ.signed false) ↔ f k = true) := by
  obtain ⟨ψ, h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hψ, h⟩ := definingMixed_eq_some h'
  obtain ⟨hw, e⟩ := signed_unsigned_of_marked (W := Mixed (σ := σ) w u xs) hψ
  exact ⟨hw, required_excluded_iff.1 (by rwa [e])⟩

theorem kleeneDefiningMixed_eq_none_iff : kleeneDefiningMixed M t f l w u xs = none ↔
    ¬ ∃ φ : Formula σ, φ.Within Set.univ (Mixed w u xs) ∧ ∀ k ∈ l,
      (sat (M k).1.toInterp Assign.empty (φ.signed true) ↔ t k = true) ∧
        (¬ sat (M k).1.toInterp Assign.empty (φ.signed false) ↔ f k = true) := by
  simp only [← required_excluded_iff]
  rw [kleeneDefiningMixed, Option.map_eq_none_iff]
  exact definingMixed_eq_none_iff.trans (not_congr (exists_marked_iff (W := Mixed (σ := σ) w u xs)))

end Prescribed

end Cascade.Language.Table
