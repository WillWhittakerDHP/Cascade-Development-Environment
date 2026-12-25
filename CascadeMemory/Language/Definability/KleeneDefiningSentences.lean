import CascadeMemory.Language.Definability.SeparatingFormulas

/-!
# Computing a sentence with prescribed strong Kleene truth and falsity sets

A table over the doubled signature lists the tuples known to hold at `(r, true)` and those that may hold at `(r, false)`
(`signedTable`).  A sentence `φ` is true there in the strong Kleene sense iff `φ.signed true` holds, and it is not false
iff `φ.signed false` holds (`sat_signedTable`); exchanging the two marks of the table exchanges the two readings
(`sat_swap`).

* A sentence that is true at the tables of one list and not true at those of another is computed whenever there is one
  (`defining_signed_eq_some`, `defining_signed_eq_none_iff`), also with given variables at each sort
  (`definingWithin_signed_eq_some`, `definingWithin_signed_eq_none_iff`).
* So whether every sentence in the given variables that is true at one table is true at another is decided
  (`separationWithin_signed_eq_none_iff`).
* For a list of tables and Boolean functions `t` and `f` on it, `kleeneDefining` computes a sentence that is true
  exactly where `t` is `true` and false exactly where `f` is, whenever there is one (`kleeneDefining_eq_some`,
  `kleeneDefining_eq_none_iff`); `kleeneDefiningWithin` does so in the given variables
  (`kleeneDefiningWithin_eq_some`, `kleeneDefiningWithin_eq_none_iff`).
-/

set_option autoImplicit false

namespace Cascade.Language

variable {σ : Signature}

theorem Formula.within_signed {X : Set ℕ} {W : Set (ℕ × σ.sort)} (φ : Formula σ) (b : Bool) :
    Formula.Within (σ := σ.signed) X W (φ.signed b) ↔ φ.Within X W := by
  induction φ generalizing b with
  | tt | ff | rel | eq => rfl
  | not φ ih => exact ih _
  | and φ ψ ih ih' | or φ ψ ih ih' => exact and_congr (ih b) (ih' b)
  | ex x s φ ih | all x s φ ih => exact and_congr_right fun _ => ih b

namespace Table

/-- The formulas in the variables `X` with quantifiers from `W`, positive occurrences of the symbols `(r, true)` only
and negative ones of `(r, false)` only. -/
abbrev Marked (X : Set ℕ) (W : Set (ℕ × σ.sort)) : Set (Formula σ.signed) :=
  WithinVars (σ := σ.signed) X W {r : σ.signed.rel | r.2 = true} {r : σ.signed.rel | (!r.2) = true}

theorem signed_unsigned_of_marked {X : Set ℕ} {W : Set (ℕ × σ.sort)} {ψ : Formula σ.signed} (h : ψ ∈ Marked X W) :
    ψ.unsigned.Within X W ∧ ψ.unsigned.signed true = ψ := by
  have e := signed_unsigned (b := true) (by simpa only [Bool.not_eq_true', Bool.not_true] using h.1)
  exact ⟨(Formula.within_signed _ true).1
    (e.symm ▸ h.2 : Formula.Within (σ := σ.signed) X W (ψ.unsigned.signed true)), e⟩

theorem image_signed_within {X : Set ℕ} {W : Set (ℕ × σ.sort)} :
    Formula.signed true '' {φ : Formula σ | φ.Within X W} = Marked X W := by
  refine Set.Subset.antisymm ?_ fun ψ h => ⟨_, signed_unsigned_of_marked h⟩
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨by simpa only [Bool.not_eq_true', Bool.not_true] using signed_mem_polarized φ true,
    (φ.within_signed true).2 hφ⟩

theorem exists_marked_iff {X : Set ℕ} {W : Set (ℕ × σ.sort)} {p : Formula σ.signed → Prop} :
    (∃ ψ ∈ Marked X W, p ψ) ↔ ∃ φ : Formula σ, φ.Within X W ∧ p (φ.signed true) := by
  rw [← image_signed_within, Set.exists_mem_image]
  rfl

theorem sat_signedTable (T : Table σ) (lo up : σ.rel → List (List ℕ)) (ρ : Assign ℕ) (φ : Formula σ) :
    (sat (T.signedTable lo up).toInterp ρ (φ.signed true) ↔
        splitSat T.toInterp (fun r es => es ∈ lo r) (fun r es => es ∈ up r) ρ φ) ∧
      (sat (T.signedTable lo up).toInterp ρ (φ.signed false) ↔
        splitSat T.toInterp (fun r es => es ∈ up r) (fun r es => es ∈ lo r) ρ φ) := by
  rw [toInterp_signedTable]
  exact sat_signed φ _ _ ρ

/-! ## Two lists -/

variable {w : ℕ → σ.sort → Bool} {xs : List ℕ} {P N : List (Σ T : Table σ.signed, T.Support)}

theorem defining_signed_eq_some {ψ : Formula σ.signed}
    (h : defining (fun r : σ.signed.rel => r.2) (fun r => !r.2) P N = some ψ) :
    (∀ p ∈ P, sat p.1.toInterp Assign.empty (ψ.unsigned.signed true)) ∧
      ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty (ψ.unsigned.signed true) := by
  obtain ⟨hψ, h⟩ := defining_eq_some h
  rw [← withinVars_univ] at hψ
  rwa [(signed_unsigned_of_marked hψ).2]

theorem defining_signed_eq_none_iff :
    defining (fun r : σ.signed.rel => r.2) (fun r => !r.2) P N = none ↔
      ¬ ∃ φ : Formula σ, (∀ p ∈ P, sat p.1.toInterp Assign.empty (φ.signed true)) ∧
        ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty (φ.signed true) := by
  rw [defining_eq_none_iff, ← withinVars_univ]
  exact not_congr ((exists_marked_iff (X := Set.univ) (W := Set.univ)).trans
    (exists_congr fun φ => and_iff_right φ.within_univ))

theorem definingWithin_signed_eq_some {ψ : Formula σ.signed}
    (h : definingWithin (σ := σ.signed) (fun r : σ.signed.rel => r.2) (fun r => !r.2) w xs P N = some ψ) :
    ψ.unsigned.Within {x | x ∈ xs} {p | w p.1 p.2 = true} ∧
      (∀ p ∈ P, sat p.1.toInterp Assign.empty (ψ.unsigned.signed true)) ∧
      ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty (ψ.unsigned.signed true) := by
  obtain ⟨hψ, h⟩ := definingWithin_eq_some h
  obtain ⟨hw, e⟩ := signed_unsigned_of_marked hψ
  exact ⟨hw, by rwa [e]⟩

theorem definingWithin_signed_eq_none_iff :
    definingWithin (σ := σ.signed) (fun r : σ.signed.rel => r.2) (fun r => !r.2) w xs P N = none ↔
      ¬ ∃ φ : Formula σ, φ.Within {x | x ∈ xs} {p | w p.1 p.2 = true} ∧
        (∀ p ∈ P, sat p.1.toInterp Assign.empty (φ.signed true)) ∧
        ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty (φ.signed true) := by
  exact definingWithin_eq_none_iff.trans
    (not_congr (exists_marked_iff (σ := σ) (W := {p | w p.1 p.2 = true})))

theorem separationWithin_signed_eq_none_iff {T U : Table σ} {lo up lo' up' : σ.rel → List (List ℕ)}
    {R : (T.signedTable lo up).Support} {R' : (U.signedTable lo' up').Support} :
    separationWithin (σ := σ.signed) R R' (fun r => r.2) (fun r => !r.2) w xs = none ↔
      ∀ φ : Formula σ, φ.Within {x | x ∈ xs} {p | w p.1 p.2 = true} →
      splitSat T.toInterp (fun r es => es ∈ lo r) (fun r es => es ∈ up r) Assign.empty φ →
        splitSat U.toInterp (fun r es => es ∈ lo' r) (fun r es => es ∈ up' r) Assign.empty φ := by
  refine separationWithin_eq_none_iff.trans ?_
  rw [toInterp_signedTable, toInterp_signedTable]
  exact (image_signed_within (σ := σ) ▸ splitSat_carries_iff).symm

/-! ## Prescribed truth and falsity -/

/-- The table with the two marks exchanged. -/
def swap (T : Table σ.signed) : Table σ.signed := ⟨T.dom, T.const, fun r => T.holds (r.1, !r.2)⟩

/-- The support with the two marks exchanged. -/
def Support.swap {T : Table σ.signed} (S : T.Support) : T.swap.Support where
  sorts := S.sorts
  rels := S.rels.map fun r => (r.1, !r.2)
  names := S.names
  sorts_cover := S.sorts_cover
  rels_cover r es h := List.mem_map.2 ⟨(r.1, !r.2), S.rels_cover _ es h, Prod.ext rfl (Bool.not_not _)⟩
  names_cover := S.names_cover

theorem sat_swap (T : Table σ.signed) (ρ : Assign ℕ) (φ : Formula σ) :
    sat T.swap.toInterp ρ (φ.signed true) ↔ sat T.toInterp ρ (φ.signed false) := by
  let base : Interp σ ℕ := ⟨T.toInterp.dom, T.toInterp.const, fun _ _ => False⟩
  let H (b : Bool) (r : σ.rel) (es : List ℕ) : Prop := es ∈ T.holds (r, b)
  have e : T.toInterp = signedInterp base (H true) (H false) := by
    simp only [toInterp, signedInterp, base, H]
    congr
    funext ⟨r, c⟩ es
    cases c <;> rfl
  have e' : T.swap.toInterp = signedInterp base (H false) (H true) := by
    simp only [toInterp, signedInterp, base, H, swap]
    congr
    funext ⟨r, c⟩ es
    cases c <;> rfl
  rw [e, e', (sat_signed φ _ _ ρ).1, (sat_signed φ _ _ ρ).2]

section Prescribed

variable {α : Type} (M : α → Σ T : Table σ.signed, T.Support) (t f : α → Bool) (l : List α)

/-- The readings that must hold: the strict one where the sentence is to be true, the tolerant one where it is not to be
false. -/
def requiredTables : List (Σ T : Table σ.signed, T.Support) :=
  (l.filter t).map M ++ (l.filter fun k => !f k).map fun k => ⟨(M k).1.swap, (M k).2.swap⟩

/-- The readings that must fail. -/
def excludedTables : List (Σ T : Table σ.signed, T.Support) :=
  (l.filter fun k => !t k).map M ++ (l.filter f).map fun k => ⟨(M k).1.swap, (M k).2.swap⟩

/-- A sentence that is true at exactly those members of `l` where `t` is `true`, and false at exactly those where `f`
is. -/
def kleeneDefining : Option (Formula σ) :=
  (defining (fun r : σ.signed.rel => r.2) (fun r => !r.2) (requiredTables M t f l) (excludedTables M t f l)).map
    Formula.unsigned

/-- Such a sentence in the variables `xs`, with `x` quantified at `s` only if `w x s` is `true`. -/
def kleeneDefiningWithin (w : ℕ → σ.sort → Bool) (xs : List ℕ) : Option (Formula σ) :=
  (definingWithin (σ := σ.signed) (fun r : σ.signed.rel => r.2) (fun r => !r.2) w xs (requiredTables M t f l)
    (excludedTables M t f l)).map Formula.unsigned

variable {M t f l}

theorem required_excluded_iff {φ : Formula σ} :
    ((∀ p ∈ requiredTables M t f l, sat p.1.toInterp Assign.empty (φ.signed true)) ∧
        ∀ q ∈ excludedTables M t f l, ¬ sat q.1.toInterp Assign.empty (φ.signed true)) ↔
      ∀ k ∈ l, (sat (M k).1.toInterp Assign.empty (φ.signed true) ↔ t k = true) ∧
        (¬ sat (M k).1.toInterp Assign.empty (φ.signed false) ↔ f k = true) := by
  simp only [requiredTables, excludedTables, List.mem_append, or_imp, forall_and, List.forall_mem_map,
    List.mem_filter, sat_swap, and_imp, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun k hk => ⟨fun h => by_contra fun ht => h3 k hk (by simpa using ht) h, h1 k hk⟩,
      fun k hk => ⟨fun h => by_contra fun hf => h (h2 k hk (by simpa using hf)), h4 k hk⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun k hk => (h1 k hk).2, fun k hk hf => by_contra fun h => by simp [(h2 k hk).1 h] at hf⟩,
      fun k hk ht h => by simp [(h1 k hk).1 h] at ht, fun k hk => (h2 k hk).2⟩

theorem kleeneDefining_eq_some {φ : Formula σ} (h : kleeneDefining M t f l = some φ) :
    ∀ k ∈ l, (sat (M k).1.toInterp Assign.empty (φ.signed true) ↔ t k = true) ∧
      (¬ sat (M k).1.toInterp Assign.empty (φ.signed false) ↔ f k = true) := by
  obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.1 h
  exact required_excluded_iff.1 (defining_signed_eq_some hψ)

theorem kleeneDefining_eq_none_iff : kleeneDefining M t f l = none ↔
    ¬ ∃ φ : Formula σ, ∀ k ∈ l, (sat (M k).1.toInterp Assign.empty (φ.signed true) ↔ t k = true) ∧
      (¬ sat (M k).1.toInterp Assign.empty (φ.signed false) ↔ f k = true) := by
  simp only [kleeneDefining, Option.map_eq_none_iff, defining_signed_eq_none_iff, required_excluded_iff]

theorem kleeneDefiningWithin_eq_some {φ : Formula σ} (h : kleeneDefiningWithin M t f l w xs = some φ) :
    φ.Within {x | x ∈ xs} {p | w p.1 p.2 = true} ∧
      ∀ k ∈ l, (sat (M k).1.toInterp Assign.empty (φ.signed true) ↔ t k = true) ∧
      (¬ sat (M k).1.toInterp Assign.empty (φ.signed false) ↔ f k = true) := by
  obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (definingWithin_signed_eq_some hψ).imp_right required_excluded_iff.1

theorem kleeneDefiningWithin_eq_none_iff : kleeneDefiningWithin M t f l w xs = none ↔
    ¬ ∃ φ : Formula σ, φ.Within {x | x ∈ xs} {p | w p.1 p.2 = true} ∧ ∀ k ∈ l,
      (sat (M k).1.toInterp Assign.empty (φ.signed true) ↔ t k = true) ∧
        (¬ sat (M k).1.toInterp Assign.empty (φ.signed false) ↔ f k = true) := by
  simp only [kleeneDefiningWithin, Option.map_eq_none_iff, definingWithin_signed_eq_none_iff, required_excluded_iff]

end Prescribed

end Table

end Cascade.Language
