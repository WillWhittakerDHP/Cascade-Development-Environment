import CascadeMemory.Language.Definability.FiniteFamilies
import CascadeMemory.Language.Preservation.ElementBudget

/-!
# Computing a formula that separates two finite tables

`separate` searches the game on two tables with finite supports.  Given a list of variables, a function `w` that says
which of them may be quantified at which sorts, and a number `n` of rounds, it returns a polarized formula that uses
only these, of depth at most `n`, that holds in the first table and fails in the
second, or nothing; it returns nothing exactly when all such formulas pass (`separate_eq_some`, `separate_eq_none_iff`).

With `n + 1` variables and rounds, for `n` the number of memberships listed in the first table, the search is complete
for polarized sentences without any bound (`separation_eq_some`, `separation_eq_none_iff`).  If the variables are only
those of a given list, however few, and are quantified only at the sorts that `w` allows, the number of positions bounds
the rounds needed, and `separationWithin` is complete for these polarized sentences (`separationWithin_eq_some`,
`separationWithin_eq_none_iff`).

From the separations of the pairs, `defining` computes a sentence that holds at the tables of one list and fails at
those of another, whenever there is one (`defining_eq_some`, `defining_eq_none_iff`); `definingWithin` does so with the
listed variables only (`definingWithin_eq_some`, `definingWithin_eq_none_iff`).

Tables of known and of possible tuples are one table over the doubled signature (`toInterp_signedTable`), so the same
search decides the transfer of strong Kleene truth between them and returns a separating sentence
(`separation_signed_eq_none_iff`, `separation_signed_eq_some`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function Definability

variable {σ : Signature}

theorem exists_of_mapM_eq_some {α β : Type} {f : α → Option β} {l : List α} {bs : List β} (h : l.mapM f = some bs) :
    (∀ a ∈ l, ∃ b ∈ bs, f a = some b) ∧ ∀ b ∈ bs, ∃ a ∈ l, f a = some b := by
  rw [List.mapM_eq_some_iff_forall₂] at h
  induction h with
  | nil => simp
  | cons h _ ih => simp [h]; grind

/-- The lists of `n` terms from a list of terms. -/
def termLists (l : List Term) : ℕ → List (List Term)
  | 0 => [[]]
  | n + 1 => l.flatMap fun t => (termLists l n).map (t :: ·)

theorem mem_termLists {l : List Term} : ∀ {n : ℕ} {ts : List Term},
    ts ∈ termLists l n ↔ ts.length = n ∧ ∀ t ∈ ts, t ∈ l
  | 0, ts => by simp +contextual [termLists]
  | n + 1, [] => by simp [termLists]
  | n + 1, t :: ts => by simp [termLists, mem_termLists (n := n)]; tauto

namespace Table

variable {T U : Table σ}

section Search

variable (S : T.Support) (S' : U.Support) (a b : σ.rel → Bool) (w : ℕ → σ.sort → Bool) (xs : List ℕ)

/-- The variables of the list and the names of both supports. -/
def terms : List Term := xs.map .var ++ (S.names ++ S'.names).map .const

/-- Atoms of symbols in `a`, negated atoms of symbols in `b`, equalities and negated equalities, at the listed terms and
at the lengths of the tuples of the two tables. -/
def literals : List (Formula σ) :=
  ((S.rels ++ S'.rels).flatMap fun r => ((T.holds r ++ U.holds r).map List.length).flatMap fun n =>
    (termLists (terms S S' xs) n).flatMap fun ts =>
      (if a r then [.rel r ts] else []) ++ if b r then [.not (.rel r ts)] else []) ++
  (terms S S' xs).flatMap fun t => (terms S S' xs).flatMap fun u => [.eq t u, .not (.eq t u)]

/-- A literal that holds in `T` under `ρ` and fails in `U` under `ρ'`. -/
def separateLiteral (ρ ρ' : Assign ℕ) : Option (Formula σ) :=
  (literals S S' a b xs).find? fun φ => φ.eval T ρ && !φ.eval U ρ'

/-- A formula of depth at most `n`, in the variables `xs`, that holds in `T` under `ρ` and fails in `U` under `ρ'`.  It
quantifies the variable `x` at the sort `s` only if `w x s` is `true`. -/
def separate : ℕ → Assign ℕ → Assign ℕ → Option (Formula σ)
  | 0, ρ, ρ' => separateLiteral S S' a b xs ρ ρ'
  | n + 1, ρ, ρ' => (separateLiteral S S' a b xs ρ ρ').or <|
      xs.findSome? fun x => ((S.sorts ++ S'.sorts).filter (w x)).findSome? fun s =>
        ((T.dom s).findSome? fun e => ((U.dom s).mapM fun e' =>
          separate n (update ρ x (some e)) (update ρ' x (some e'))).map fun l => .ex x s (.conj l)).or <|
        (U.dom s).findSome? fun e' => ((T.dom s).mapM fun e =>
          separate n (update ρ x (some e)) (update ρ' x (some e'))).map fun l => .all x s (.disj l)

variable {S S' a b w xs} {ρ ρ' : Assign ℕ}

theorem within_of_mem_terms {t : Term} (h : t ∈ terms S S' xs) : t.Within {x | x ∈ xs} := by
  cases t with
  | var x =>
    have : x ∈ xs := by simpa [terms] using h
    exact this
  | const c => trivial

theorem mem_terms {t : Term} (ht : t.Within {x | x ∈ xs})
    (h : t.eval T.toInterp ρ ≠ none ∨ t.eval U.toInterp ρ' ≠ none) : t ∈ terms S S' xs := by
  cases t with
  | var x =>
    have : x ∈ xs := ht
    simpa [terms] using this
  | const c =>
    have key {V : Table σ} (R : V.Support) (hc : V.const c ≠ none) : c ∈ R.names :=
      let ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hc
      R.names_cover c e he
    simp only [terms, List.mem_append, List.mem_map, Term.const.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, false_or]
    exact h.imp (key S) (key S')

theorem literals_bounded {φ : Formula σ} (h : φ ∈ literals S S' a b xs) (n : ℕ) :
    φ ∈ Bounded {x | x ∈ xs} {p | w p.1 p.2 = true} n {r | a r = true} {r | b r = true} := by
  have rel {r : σ.rel} {ts : List Term} {m : ℕ} (h : ts ∈ termLists (terms S S' xs) m) :
      ∀ t ∈ ts, t.Within {x | x ∈ xs} := fun t ht => within_of_mem_terms ((mem_termLists.1 h).2 t ht)
  simp only [literals, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨r, -, m, -, ts, hts, h | h⟩ | ⟨t, ht, u, hu, h⟩
  · split at h
    · next ha =>
      obtain rfl := List.mem_singleton.1 h
      exact ⟨⟨⟨by simpa [Formula.occ] using ha, by simp [Formula.occ]⟩, rel (r := r) hts⟩, Nat.zero_le _⟩
    · cases h
  · split at h
    · next hb =>
      obtain rfl := List.mem_singleton.1 h
      exact ⟨⟨⟨by simp [Formula.occ], by simpa [Formula.occ] using hb⟩, rel (r := r) hts⟩, Nat.zero_le _⟩
    · cases h
  · have hw : t.Within {x | x ∈ xs} ∧ u.Within {x | x ∈ xs} := ⟨within_of_mem_terms ht, within_of_mem_terms hu⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      exact ⟨⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, hw⟩, Nat.zero_le _⟩

theorem separateLiteral_eq_some {φ : Formula σ} (h : separateLiteral S S' a b xs ρ ρ' = some φ) (n : ℕ) :
    φ ∈ Bounded {x | x ∈ xs} {p | w p.1 p.2 = true} n {r | a r = true} {r | b r = true} ∧ sat T.toInterp ρ φ ∧
      ¬ sat U.toInterp ρ' φ := by
  refine ⟨literals_bounded (List.mem_of_find?_eq_some h) n, ?_⟩
  have := List.find?_some h
  simpa [← Formula.eval_iff] using this

theorem atomsPass_of_none (h : separateLiteral S S' a b xs ρ ρ' = none) :
    AtomsPass {x | x ∈ xs} {r | a r = true} {r | b r = true} T.toInterp U.toInterp ρ ρ' := by
  have key : ∀ φ ∈ literals S S' a b xs, sat T.toInterp ρ φ → sat U.toInterp ρ' φ := by
    simpa [separateLiteral, List.find?_eq_none, ← Formula.eval_iff] using h
  have lists {V : Table σ} {τ : Assign ℕ} {es : List ℕ} {ts : List Term}
      (hes : Term.evalList V.toInterp τ ts = some es) : ts.length = es.length :=
    (evalList_eq_some_iff.1 hes).length_eq
  refine ⟨fun r hr ts ht hs => ?_, fun r hr ts ht hs => by_contra fun hn => ?_, fun t u ht hu => ?_⟩
  · refine key _ ?_ hs
    obtain ⟨es, hes, hh⟩ := hs
    simp only [literals, List.mem_append, List.mem_flatMap, List.mem_map]
    refine .inl ⟨r, .inl (S.rels_cover r es hh), _, ⟨es, .inl hh, (lists hes).symm⟩, ts,
      mem_termLists.2 ⟨rfl, fun t h => mem_terms (ρ := ρ) (ρ' := ρ') (ht t h) (.inl ?_)⟩,
      .inl (by simp [show a r = true from hr])⟩
    obtain ⟨v, hv⟩ := eval_of_evalList hes h
    simp [hv]
  · refine key (.not (.rel r ts)) ?_ hn hs
    obtain ⟨es, hes, hh⟩ := hs
    simp only [literals, List.mem_append, List.mem_flatMap, List.mem_map]
    refine .inl ⟨r, .inr (S'.rels_cover r es hh), _, ⟨es, .inr hh, (lists hes).symm⟩, ts,
      mem_termLists.2 ⟨rfl, fun t h => mem_terms (ρ := ρ) (ρ' := ρ') (ht t h) (.inr ?_)⟩,
      .inr (by simp [show b r = true from hr])⟩
    obtain ⟨v, hv⟩ := eval_of_evalList hes h
    simp [hv]
  · have mem (h1 : t ∈ terms S S' xs) (h2 : u ∈ terms S S' xs) :
        sat T.toInterp ρ (.eq t u) ↔ sat U.toInterp ρ' (.eq t u) := by
      refine ⟨key _ ?_, fun hs => by_contra fun hn => key (.not (.eq t u)) ?_ hn hs⟩ <;>
      · simp only [literals, List.mem_append, List.mem_flatMap]
        exact .inr ⟨t, h1, u, h2, by simp⟩
    constructor <;> rintro ⟨e, he, he'⟩
    · exact (mem (mem_terms (ρ := ρ) (ρ' := ρ') ht (.inl (by simp [he])))
        (mem_terms (ρ := ρ) (ρ' := ρ') hu (.inl (by simp [he'])))).1 ⟨e, he, he'⟩
    · exact (mem (mem_terms (ρ := ρ) (ρ' := ρ') ht (.inr (by simp [he])))
        (mem_terms (ρ := ρ) (ρ' := ρ') hu (.inr (by simp [he'])))).2 ⟨e, he, he'⟩

theorem conj_mem {C : Set (Formula σ)} (hC : LatticeClosed C) : ∀ l : List (Formula σ), (∀ φ ∈ l, φ ∈ C) →
    Formula.conj l ∈ C
  | [], _ => hC.tt
  | φ :: l, hl => hC.and φ (hl φ (List.mem_cons_self ..)) _
      (conj_mem hC l fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem disj_mem {C : Set (Formula σ)} (hC : LatticeClosed C) : ∀ l : List (Formula σ), (∀ φ ∈ l, φ ∈ C) →
    Formula.disj l ∈ C
  | [], _ => hC.ff
  | φ :: l, hl => hC.or φ (hl φ (List.mem_cons_self ..)) _
      (disj_mem hC l fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem separate_eq_some : ∀ {n : ℕ} {ρ ρ' : Assign ℕ} {φ : Formula σ}, separate S S' a b w xs n ρ ρ' = some φ →
    φ ∈ Bounded {x | x ∈ xs} {p | w p.1 p.2 = true} n {r | a r = true} {r | b r = true} ∧ sat T.toInterp ρ φ ∧
      ¬ sat U.toInterp ρ' φ
  | 0, _, _, _, h => separateLiteral_eq_some h 0
  | n + 1, ρ, ρ', φ, h => by
    simp only [separate, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact separateLiteral_eq_some h _
    obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨s, hw, h⟩ := List.exists_of_findSome?_eq_some h
    replace hw : w x s = true := (List.mem_filter.1 hw).2
    rw [Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩ <;> obtain ⟨e, he, h⟩ := List.exists_of_findSome?_eq_some h <;>
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h <;> obtain ⟨h1, h2⟩ := exists_of_mapM_eq_some hl
    · have hC : Formula.conj l ∈ Bounded {x | x ∈ xs} {p | w p.1 p.2 = true} n {r | a r = true} {r | b r = true} :=
        conj_mem latticeClosed_bounded l fun ψ hψ =>
          let ⟨_, _, h⟩ := h2 ψ hψ
          (separate_eq_some h).1
      refine ⟨⟨⟨hC.1.1, ⟨hx, hw⟩, hC.1.2⟩, Nat.succ_le_succ hC.2⟩, ⟨e, he, (sat_conj l).2 fun ψ hψ => ?_⟩, ?_⟩
      · obtain ⟨_, _, h⟩ := h2 ψ hψ
        exact (separate_eq_some h).2.1
      · rintro ⟨e', he', hs⟩
        obtain ⟨ψ, hψ, h⟩ := h1 e' he'
        exact (separate_eq_some h).2.2 ((sat_conj l).1 hs ψ hψ)
    · have hC : Formula.disj l ∈ Bounded {x | x ∈ xs} {p | w p.1 p.2 = true} n {r | a r = true} {r | b r = true} :=
        disj_mem latticeClosed_bounded l fun ψ hψ =>
          let ⟨_, _, h⟩ := h2 ψ hψ
          (separate_eq_some h).1
      refine ⟨⟨⟨hC.1.1, ⟨hx, hw⟩, hC.1.2⟩, Nat.succ_le_succ hC.2⟩, fun e' he' => ?_, fun hs => ?_⟩
      · obtain ⟨ψ, hψ, h⟩ := h1 e' he'
        exact (sat_disj l).2 ⟨ψ, hψ, (separate_eq_some h).2.1⟩
      · obtain ⟨ψ, hψ, hs⟩ := (sat_disj l).1 (hs e he)
        obtain ⟨_, _, h⟩ := h2 ψ hψ
        exact (separate_eq_some h).2.2 hs

theorem survives_of_separate_eq_none : ∀ {n : ℕ} {ρ ρ' : Assign ℕ}, separate S S' a b w xs n ρ ρ' = none →
    Survives {x | x ∈ xs} {p | w p.1 p.2 = true} {r | a r = true} {r | b r = true} T.toInterp U.toInterp n ρ ρ'
  | 0, _, _, h => survives_zero.2 (atomsPass_of_none h)
  | n + 1, ρ, ρ', h => by
    simp only [separate, Option.or_eq_none_iff, List.findSome?_eq_none_iff, Option.map_eq_none_iff,
      List.mapM_eq_none_iff, List.mem_filter, List.mem_append, and_imp] at h
    refine survives_succ.2 ⟨atomsPass_of_none h.1, fun x hx s hw e he => ?_, fun x hx s hw e he => ?_⟩
    · obtain ⟨e', he', h⟩ := (h.2 x hx s (.inl (S.sorts_cover s e he)) hw).1 e he
      exact ⟨e', he', survives_of_separate_eq_none h⟩
    · obtain ⟨e', he', h⟩ := (h.2 x hx s (.inr (S'.sorts_cover s e he)) hw).2 e he
      exact ⟨e', he', survives_of_separate_eq_none h⟩

theorem separate_eq_none_iff {n : ℕ} : separate S S' a b w xs n ρ ρ' = none ↔
    Carries (Bounded {x | x ∈ xs} {p | w p.1 p.2 = true} n {r | a r = true} {r | b r = true}) T.toInterp ρ
      U.toInterp ρ' := by
  refine ⟨fun h => (survives_of_separate_eq_none h).carries, fun h => ?_⟩
  cases hs : separate S S' a b w xs n ρ ρ' with
  | none => rfl
  | some φ =>
    obtain ⟨h1, h2, h3⟩ := separate_eq_some hs
    exact (h3 (h φ h1 h2)).elim

end Search

/-- A sentence, positive in the symbols of `a` and negative in those of `b`, that holds in `T` and fails in `U`. -/
def separation (S : T.Support) (S' : U.Support) (a b : σ.rel → Bool) : Option (Formula σ) :=
  separate S S' a b (fun _ _ => true) (List.range (S.members.length + 1)) (S.members.length + 1) Assign.empty
    Assign.empty

variable {S : T.Support} {S' : U.Support} {a b : σ.rel → Bool}

theorem encard_dom_le (S : T.Support) : (⋃ s, T.toInterp.dom s).encard ≤ S.members.length := by
  have : (⋃ s, T.toInterp.dom s) ⊆ ((S.members.map Prod.fst).toFinset : Set ℕ) := fun e he => by
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 he
    simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_map]
    exact ⟨(e, s), List.mem_flatMap.2 ⟨s, S.sorts_cover s e hs, List.mem_map.2 ⟨e, hs, rfl⟩⟩, rfl⟩
  refine (Set.encard_le_encard this).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (List.toFinset_card_le _).trans_eq (List.length_map _)

theorem separation_eq_some {φ : Formula σ} (h : separation S S' a b = some φ) :
    φ ∈ Polarized {r | a r = true} {r | b r = true} ∧ sat T.toInterp Assign.empty φ ∧
      ¬ sat U.toInterp Assign.empty φ :=
  (separate_eq_some h).imp_left fun h => h.1.1

theorem separation_eq_none_iff : separation S S' a b = none ↔
    Carries (Polarized {r | a r = true} {r | b r = true}) T.toInterp Assign.empty U.toInterp Assign.empty := by
  have e : {x | x ∈ List.range (S.members.length + 1)} = {x | x ≤ S.members.length} := by
    ext x; simp
  rw [separation, separate_eq_none_iff, e, show {p : ℕ × σ.sort | true = true} = Set.univ by simp,
    carries_polarized_iff_bounded (encard_dom_le S)]
  exact fun s => List.finite_toSet (U.dom s)

/-! ## Given variables at each sort -/

/-- A sentence in the variables `xs`, positive in the symbols of `a` and negative in those of `b`, that holds in `T` and
fails in `U`.  It quantifies the variable `x` at the sort `s` only if `w x s` is `true`. -/
def separationWithin (S : T.Support) (S' : U.Support) (a b : σ.rel → Bool) (w : ℕ → σ.sort → Bool) (xs : List ℕ) :
    Option (Formula σ) :=
  separate S S' a b w xs (((S.members.length + 1) * (S'.members.length + 1)) ^ xs.length) Assign.empty Assign.empty

variable {w : ℕ → σ.sort → Bool} {xs : List ℕ}

theorem separationWithin_eq_some {φ : Formula σ} (h : separationWithin S S' a b w xs = some φ) :
    φ ∈ WithinVars {x | x ∈ xs} {p | w p.1 p.2 = true} {r | a r = true} {r | b r = true} ∧
      sat T.toInterp Assign.empty φ ∧ ¬ sat U.toInterp Assign.empty φ :=
  (separate_eq_some h).imp_left And.left

theorem separate_eq_none_iff_carries_within {n : ℕ}
    (hn : ((S.members.length + 1) * (S'.members.length + 1)) ^ xs.length ≤ n) :
    separate S S' a b w xs n Assign.empty Assign.empty = none ↔
      Carries (WithinVars {x | x ∈ xs} {p | w p.1 p.2 = true} {r | a r = true} {r | b r = true}) T.toInterp Assign.empty
        U.toInterp Assign.empty := by
  have dom {V : Table σ} (R : V.Support) : (⋃ s, V.toInterp.dom s).Finite ∧
      (⋃ s, V.toInterp.dom s).ncard ≤ R.members.length := by
    have h := encard_dom_le R
    have hf := Set.finite_of_encard_le_coe h
    exact ⟨hf, by rw [← hf.cast_ncard_eq] at h; exact_mod_cast h⟩
  have hx : ({x | x ∈ xs} : Set ℕ).ncard ≤ xs.length := by
    rw [← List.coe_toFinset, Set.ncard_coe_finset]
    exact List.toFinset_card_le _
  rw [separate_eq_none_iff]
  refine ⟨carries_within_of_bounded (dom S).1 (dom S').1 (Set.subset_iUnion _) (Set.subset_iUnion _)
    (List.finite_toSet xs) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (le_trans ?_ hn),
    fun h => carries_withinVars_iff_forall.1 h n⟩
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.succ_le_succ (dom S).2) (Nat.succ_le_succ (dom S').2)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hx)

theorem separationWithin_eq_none_iff : separationWithin S S' a b w xs = none ↔
    Carries (WithinVars {x | x ∈ xs} {p | w p.1 p.2 = true} {r | a r = true} {r | b r = true}) T.toInterp Assign.empty
      U.toInterp Assign.empty :=
  separate_eq_none_iff_carries_within le_rfl

/-! ## A sentence between two lists of tables -/

/-- The disjunction over `P` of the conjunctions over `N` of the formulas `sep p q`, if there are all of these. -/
def between {α : Type} (sep : α → α → Option (Formula σ)) (P N : List α) : Option (Formula σ) :=
  (P.mapM fun p => (N.mapM (sep p)).map .conj).map .disj

section Between

variable {α : Type} {M : α → Interp σ ℕ} {C : Set (Formula σ)} {sep : α → α → Option (Formula σ)} {P N : List α}

theorem between_eq_some (hC : LatticeClosed C)
    (hs : ∀ p q φ, sep p q = some φ → φ ∈ C ∧ sat (M p) Assign.empty φ ∧ ¬ sat (M q) Assign.empty φ) {φ : Formula σ}
    (h : between sep P N = some φ) :
    φ ∈ C ∧ (∀ p ∈ P, sat (M p) Assign.empty φ) ∧ ∀ q ∈ N, ¬ sat (M q) Assign.empty φ := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := exists_of_mapM_eq_some hl
  have key : ∀ p ψ, (N.mapM (sep p)).map .conj = some ψ →
      ψ ∈ C ∧ sat (M p) Assign.empty ψ ∧ ∀ q ∈ N, ¬ sat (M q) Assign.empty ψ := by
    intro p ψ h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h3, h4⟩ := exists_of_mapM_eq_some hm
    refine ⟨conj_mem hC m fun χ hχ => ?_, (sat_conj m).2 fun χ hχ => ?_, fun q hq hs' => ?_⟩
    · obtain ⟨_, _, h⟩ := h4 χ hχ
      exact (hs _ _ _ h).1
    · obtain ⟨_, _, h⟩ := h4 χ hχ
      exact (hs _ _ _ h).2.1
    · obtain ⟨χ, hχ, h⟩ := h3 q hq
      exact (hs _ _ _ h).2.2 ((sat_conj m).1 hs' χ hχ)
  refine ⟨disj_mem hC l fun ψ hψ => ?_, fun p hp => ?_, fun q hq hs' => ?_⟩
  · obtain ⟨p, -, h⟩ := h2 ψ hψ
    exact (key p ψ h).1
  · obtain ⟨ψ, hψ, h⟩ := h1 p hp
    exact (sat_disj l).2 ⟨ψ, hψ, (key p ψ h).2.1⟩
  · obtain ⟨ψ, hψ, hs'⟩ := (sat_disj l).1 hs'
    obtain ⟨p, -, h⟩ := h2 ψ hψ
    exact (key p ψ h).2.2 q hq hs'

theorem between_eq_none_iff (hC : LatticeClosed C)
    (hs : ∀ p q φ, sep p q = some φ → φ ∈ C ∧ sat (M p) Assign.empty φ ∧ ¬ sat (M q) Assign.empty φ)
    (hn : ∀ p q, sep p q = none → Carries C (M p) Assign.empty (M q) Assign.empty) :
    between sep P N = none ↔
      ¬ ∃ φ ∈ C, (∀ p ∈ P, sat (M p) Assign.empty φ) ∧ ∀ q ∈ N, ¬ sat (M q) Assign.empty φ := by
  constructor
  · rintro h ⟨φ, hφ, h1, h2⟩
    simp only [between, Option.map_eq_none_iff, List.mapM_eq_none_iff] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    exact h2 q hq (hn p q h φ hφ (h1 p hp))
  · intro h
    cases hd : between sep P N with
    | none => rfl
    | some φ => exact (h ⟨φ, between_eq_some hC hs hd⟩).elim

end Between

/-- A sentence that holds at the tables of `P` and fails at those of `N`, positive in the symbols of `a` and negative in
those of `b`. -/
def defining (a b : σ.rel → Bool) : (P N : List (Σ T : Table σ, T.Support)) → Option (Formula σ) :=
  between fun p q => separation p.2 q.2 a b

/-- Such a sentence in the variables `xs`, with `x` quantified at `s` only if `w x s` is `true`. -/
def definingWithin (a b : σ.rel → Bool) (w : ℕ → σ.sort → Bool) (xs : List ℕ) :
    (P N : List (Σ T : Table σ, T.Support)) → Option (Formula σ) :=
  between fun p q => separationWithin p.2 q.2 a b w xs

variable {P N : List (Σ T : Table σ, T.Support)}

theorem defining_eq_some {φ : Formula σ} (h : defining a b P N = some φ) :
    φ ∈ Polarized {r | a r = true} {r | b r = true} ∧ (∀ p ∈ P, sat p.1.toInterp Assign.empty φ) ∧
      ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty φ :=
  between_eq_some (M := fun p : Σ T : Table σ, T.Support => p.1.toInterp)
    latticeClosed_polarized (fun _ _ _ => separation_eq_some) h

theorem defining_eq_none_iff : defining a b P N = none ↔
    ¬ ∃ φ ∈ Polarized {r | a r = true} {r | b r = true}, (∀ p ∈ P, sat p.1.toInterp Assign.empty φ) ∧
      ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty φ :=
  between_eq_none_iff (M := fun p : Σ T : Table σ, T.Support => p.1.toInterp)
    latticeClosed_polarized (fun _ _ _ => separation_eq_some)
    fun _ _ => separation_eq_none_iff.1

theorem definingWithin_eq_some {φ : Formula σ} (h : definingWithin a b w xs P N = some φ) :
    φ ∈ WithinVars {x | x ∈ xs} {p | w p.1 p.2 = true} {r | a r = true} {r | b r = true} ∧
      (∀ p ∈ P, sat p.1.toInterp Assign.empty φ) ∧ ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty φ :=
  between_eq_some (M := fun p : Σ T : Table σ, T.Support => p.1.toInterp)
    latticeClosed_withinVars (fun _ _ _ => separationWithin_eq_some) h

theorem definingWithin_eq_none_iff : definingWithin a b w xs P N = none ↔
    ¬ ∃ φ ∈ WithinVars {x | x ∈ xs} {p | w p.1 p.2 = true} {r | a r = true} {r | b r = true},
      (∀ p ∈ P, sat p.1.toInterp Assign.empty φ) ∧ ∀ q ∈ N, ¬ sat q.1.toInterp Assign.empty φ :=
  between_eq_none_iff (M := fun p : Σ T : Table σ, T.Support => p.1.toInterp)
    latticeClosed_withinVars
    (fun _ _ _ => separationWithin_eq_some) fun _ _ => separationWithin_eq_none_iff.1

/-! ## Known and possible tuples -/

/-- The table over the doubled signature with `P r` at `(r, true)` and `N r` at `(r, false)`. -/
def signedTable (T : Table σ) (P N : σ.rel → List (List ℕ)) : Table σ.signed :=
  ⟨T.dom, T.const, fun r => if r.2 then P r.1 else N r.1⟩

theorem toInterp_signedTable (T : Table σ) (P N : σ.rel → List (List ℕ)) :
    (T.signedTable P N).toInterp = signedInterp T.toInterp (fun r es => es ∈ P r) fun r es => es ∈ N r := by
  simp only [signedTable, toInterp, signedInterp]
  congr
  funext ⟨r, c⟩ es
  cases c <;> rfl

section Signed

variable {P N P' N' : σ.rel → List (List ℕ)} {R : (T.signedTable P N).Support} {R' : (U.signedTable P' N').Support}

theorem separation_signed_eq_none_iff : separation R R' (fun r => r.2) (fun r => !r.2) = none ↔
    ∀ φ, splitSat T.toInterp (fun r es => es ∈ P r) (fun r es => es ∈ N r) Assign.empty φ →
      splitSat U.toInterp (fun r es => es ∈ P' r) (fun r es => es ∈ N' r) Assign.empty φ := by
  rw [separation_eq_none_iff, toInterp_signedTable, toInterp_signedTable]
  simp only [Bool.not_eq_true']
  rw [← range_signed, ← Set.image_univ, ← splitSat_carries_iff]
  simp only [Set.mem_univ, true_imp_iff]

theorem separation_signed_eq_some {ψ : Formula σ.signed}
    (h : separation R R' (fun r => r.2) (fun r => !r.2) = some ψ) :
    splitSat T.toInterp (fun r es => es ∈ P r) (fun r es => es ∈ N r) Assign.empty ψ.unsigned ∧
      ¬ splitSat U.toInterp (fun r es => es ∈ P' r) (fun r es => es ∈ N' r) Assign.empty ψ.unsigned := by
  obtain ⟨hψ, h1, h2⟩ := separation_eq_some h
  have e := signed_unsigned (b := true) (by simpa only [Bool.not_eq_true', Bool.not_true] using hψ)
  rw [toInterp_signedTable, ← e, (sat_signed _ _ _ _).1] at h1 h2
  exact ⟨h1, h2⟩

end Signed

end Table

end Cascade.Language
