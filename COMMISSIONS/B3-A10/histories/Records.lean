import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Tactic

/-!
# B3-A10 · Records about histories: shared witnesses, alignments, silence and coverage

Nothing here is adopted.  This module imports locked N-r2 and Mathlib.

A record is not a view of a history.  Following the preparation's `Records/Constraint.lean`, a clause
is read on a history *together with an assignment of the record's names to occurrences*.  This module
proves the general laws behind that reading on N-r2, and extends it to records made by different
sources whose names must be aligned.

* **Shared witnesses.**  A record is satisfied when one assignment serves every clause (`Sat`).
  Satisfying the clauses separately is weaker (`sat_imp_sepSat`) and strictly so when clauses share a
  name (`Twice.shared_name_separates`).  Clauses reading disjoint names combine by intersection
  (`sat_append_of_disjoint`): this is the exact condition under which "project then join" is safe.
* **Alignments between sources.**  Two records keep their own names; a supplied alignment `ρ` says
  which names denote one occurrence (`SatAligned`).  Global identifiers are one representation of an
  alignment: an alignment is induced by global identifiers exactly when it is *difunctional*
  (`globalIds_iff_difunctional`), and satisfaction never distinguishes an alignment from the equality
  it generates, so a non-difunctional "not identified" can never be expressed by alignment alone
  (`satAligned_closed`).  Distinctness is a separate clause.
* **Same, different or unsupplied.**  For one pair of names, leaving the alignment unsupplied admits
  exactly the union of "same occurrence" and "different occurrences" (`unknown_eq_union`).  With a
  coverage clause, corroboration of one occurrence and two occurrences give different counts
  (`Corroboration.count_fields`); unsupplied alignment gives both.  Unsupplied alignment is not a
  third answer, and a copy is not an independent witness unless distinctness is supplied.
* **Silence and coverage.**  Silence of a detector that sees exactly what occurs within its coverage
  settles "nothing occurred in `S`" exactly when `S` is covered (`silence_settles_iff`); a detector
  that may miss what it covers settles nothing by silence (`silence_with_misses`).  This is the
  detection premise A05's review asks to keep explicit.
-/

set_option autoImplicit false

namespace CascadeResearch.Records

open Cascade.Answer

/-! ## Clauses with shared witnesses -/

variable {H N O : Type}

/-- A clause reads a history together with an assignment of the record's names to occurrences. -/
abbrev Clause (H N O : Type) := H → (N → O) → Prop

/-- A record is satisfied when one assignment serves every clause. -/
def Sat (cs : List (Clause H N O)) (h : H) : Prop := ∃ w, ∀ c ∈ cs, c h w

/-- Each clause is satisfied by an assignment of its own. -/
def SepSat (cs : List (Clause H N O)) (h : H) : Prop := ∀ c ∈ cs, ∃ w, c h w

theorem sat_imp_sepSat {cs : List (Clause H N O)} {h : H} (hs : Sat cs h) : SepSat cs h :=
  fun c hc => let ⟨w, hw⟩ := hs; ⟨w, hw c hc⟩

/-- The clause depends on the assignment only through the names in `Ns`. -/
def ReadsOnly (c : Clause H N O) (Ns : Set N) : Prop :=
  ∀ h w w', (∀ n ∈ Ns, w n = w' n) → (c h w ↔ c h w')

/-- **Clauses about disjoint names combine by intersection.** -/
theorem sat_append_of_disjoint {cs₁ cs₂ : List (Clause H N O)} {N₁ N₂ : Set N}
    (h₁ : ∀ c ∈ cs₁, ReadsOnly c N₁) (h₂ : ∀ c ∈ cs₂, ReadsOnly c N₂) (hd : Disjoint N₁ N₂) (h : H) :
    Sat (cs₁ ++ cs₂) h ↔ Sat cs₁ h ∧ Sat cs₂ h := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨⟨w, fun c hc => hw c (List.mem_append_left _ hc)⟩,
      ⟨w, fun c hc => hw c (List.mem_append_right _ hc)⟩⟩
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨fun n => if n ∈ N₁ then w₁ n else w₂ n, fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact (h₁ c hc h _ _ fun n hn => by simp [hn]).2 (hw₁ c hc)
    · refine (h₂ c hc h _ _ fun n hn => ?_).2 (hw₂ c hc)
      have : n ∉ N₁ := fun h' => Set.disjoint_left.1 hd h' hn
      simp [this]

namespace Twice

/-- A history: the times of the occurrences of one operation, by position. -/
abbrev Hist := List ℕ

/-- "The occurrence I call `n` was at a time in `[a, b]`." -/
def at_ (n : Fin 2) (a b : ℕ) : Clause Hist (Fin 2) ℕ :=
  fun h w => ∃ t, h[w n]? = some t ∧ a ≤ t ∧ t ≤ b

/-- **A shared name separates joint from separate satisfaction.**  "`0` was at or after `4`" and "`0`
was at or before `2`" are each satisfied by the history with occurrences at `1` and `5`; no single
occurrence does both.  Under two names the record is satisfied. -/
theorem shared_name_separates :
    SepSat [at_ 0 4 100, at_ 0 0 2] [1, 5] ∧ ¬ Sat [at_ 0 4 100, at_ 0 0 2] [1, 5] ∧
      Sat [at_ 0 4 100, at_ 1 0 2] [1, 5] := by
  refine ⟨?_, ?_, ⟨fun n => if n = 0 then 1 else 0, ?_⟩⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨fun _ => 1, 5, rfl, by norm_num, by norm_num⟩
    · exact ⟨fun _ => 0, 1, rfl, by norm_num, by norm_num⟩
  · rintro ⟨w, hw⟩
    obtain ⟨t, ht, h1, -⟩ := hw _ (List.mem_cons_self)
    obtain ⟨t', ht', -, h2⟩ := hw _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    rw [ht] at ht'
    cases ht'
    omega
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨5, rfl, by norm_num, by norm_num⟩
    · exact ⟨1, rfl, by norm_num, by norm_num⟩

end Twice

/-! ## Aligning the names of two sources -/

variable {N₁ N₂ : Type}

/-- Two records with their own names, satisfied together under the alignment `ρ`: names related by `ρ`
denote one occurrence. -/
def SatAligned (ρ : N₁ → N₂ → Prop) (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O)) (h : H) :
    Prop :=
  ∃ w₁ w₂, (∀ c ∈ R₁, c h w₁) ∧ (∀ c ∈ R₂, c h w₂) ∧ ∀ n m, ρ n m → w₁ n = w₂ m

/-- An alignment is difunctional: if `n ~ m`, `n' ~ m` and `n' ~ m'`, then `n ~ m'`. -/
def Difunctional (ρ : N₁ → N₂ → Prop) : Prop := ∀ n n' m m', ρ n m → ρ n' m → ρ n' m' → ρ n m'

/-- **Global identifiers represent exactly the difunctional alignments.** -/
theorem globalIds_iff_difunctional (ρ : N₁ → N₂ → Prop) :
    (∃ (G : Type) (ι₁ : N₁ → G) (ι₂ : N₂ → G), ∀ n m, ρ n m ↔ ι₁ n = ι₂ m) ↔ Difunctional ρ := by
  classical
  constructor
  · rintro ⟨G, ι₁, ι₂, hι⟩ n n' m m' h1 h2 h3
    rw [hι] at h1 h2 h3 ⊢
    rw [h1, ← h2, h3]
  · intro hd
    refine ⟨Set N₂ ⊕ (N₁ ⊕ N₂),
      fun n => if ∃ m, ρ n m then Sum.inl {m | ρ n m} else Sum.inr (Sum.inl n),
      fun m => if ∃ n, ρ n m then Sum.inl {m' | ∃ n, ρ n m ∧ ρ n m'} else Sum.inr (Sum.inr m), ?_⟩
    intro n m
    dsimp only
    constructor
    · intro h
      rw [if_pos ⟨m, h⟩, if_pos ⟨n, h⟩]
      congr 1
      ext m'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h'; exact ⟨n, h, h'⟩
      · rintro ⟨n', h1, h2⟩; exact hd n n' m m' h h1 h2
    · intro h
      by_cases hn : ∃ m, ρ n m <;> by_cases hm : ∃ n, ρ n m <;> simp only [hn, hm, if_true,
        if_false, reduceCtorEq, Sum.inr.injEq] at h
      · have : m ∈ {m' | ∃ n, ρ n m ∧ ρ n m'} := let ⟨n', h'⟩ := hm; ⟨n', h', h'⟩
        rw [← Sum.inl.inj h] at this
        exact this

/-- The equality an alignment generates, read on assignments, is difunctional. -/
theorem satAligned_closed (ρ : N₁ → N₂ → Prop) (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O))
    (h : H) :
    SatAligned ρ R₁ R₂ h ↔
      ∃ w₁ w₂, (∀ c ∈ R₁, c h w₁) ∧ (∀ c ∈ R₂, c h w₂) ∧
        Difunctional (fun n m => w₁ n = w₂ m) ∧ ∀ n m, ρ n m → w₁ n = w₂ m := by
  constructor
  · rintro ⟨w₁, w₂, h1, h2, h3⟩
    exact ⟨w₁, w₂, h1, h2, fun n n' m m' a b c => by simp only at a b c ⊢; rw [a, ← b, c], h3⟩
  · rintro ⟨w₁, w₂, h1, h2, -, h3⟩; exact ⟨w₁, w₂, h1, h2, h3⟩

/-- **Unsupplied alignment of one pair is the union of the two definite alignments.** -/
theorem unknown_eq_union (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O)) (n : N₁) (m : N₂) (h : H) :
    SatAligned (fun _ _ => False) R₁ R₂ h ↔
      SatAligned (fun a b => a = n ∧ b = m) R₁ R₂ h ∨
        (∃ w₁ w₂, (∀ c ∈ R₁, c h w₁) ∧ (∀ c ∈ R₂, c h w₂) ∧ w₁ n ≠ w₂ m) := by
  constructor
  · rintro ⟨w₁, w₂, h1, h2, -⟩
    by_cases he : w₁ n = w₂ m
    · exact Or.inl ⟨w₁, w₂, h1, h2, by rintro a b ⟨rfl, rfl⟩; exact he⟩
    · exact Or.inr ⟨w₁, w₂, h1, h2, he⟩
  · rintro (⟨w₁, w₂, h1, h2, -⟩ | ⟨w₁, w₂, h1, h2, -⟩) <;> exact ⟨w₁, w₂, h1, h2, fun _ _ h => h.elim⟩

namespace Corroboration

/-- A history: the set of times at which a leak occurred (one occurrence per time). -/
abbrev Hist := Finset ℕ

/-- Source 1 reports a leak `a` during `[0, 2]`; source 2 reports a leak `b` during `[1, 3]` and covers
`[0, 3]`: every leak there is `a` or `b`.  **The coverage clause is phrased in both sources' names**, so
it is itself a supplied attribution of coverage across sources.  If coverage is attributed to source 2 in
its own names only, the content forces the alignment (the critic's
`RecordsProbe.own_coverage_forces_alignment`). -/
def cases (rel : ℕ → ℕ → Prop) : Set Hist :=
  {h | ∃ a b, a ∈ h ∧ a ≤ 2 ∧ b ∈ h ∧ 1 ≤ b ∧ b ≤ 3 ∧ rel a b ∧ ∀ t ∈ h, t ≤ 3 → t = a ∨ t = b}

/-- How many leaks during `[0, 3]`. -/
def count (h : Hist) : ℕ := (h.filter (· ≤ 3)).card

theorem count_pair {h : Hist} {a b : ℕ} (ha : a ∈ h) (ha3 : a ≤ 3) (hb : b ∈ h) (hb3 : b ≤ 3)
    (hcov : ∀ t ∈ h, t ≤ 3 → t = a ∨ t = b) : h.filter (· ≤ 3) = {a, b} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, ht3⟩; exact hcov t ht ht3
  · rintro (rfl | rfl)
    · exact ⟨ha, ha3⟩
    · exact ⟨hb, hb3⟩

/-- **Corroboration, two occurrences, or unsupplied alignment.**  If the two reports name one leak,
there was one leak in `[0, 3]`; if two different leaks, two; if the alignment is not supplied, both
answers survive. -/
theorem count_fields :
    Field (cases (· = ·)) count = {1} ∧ Field (cases (· ≠ ·)) count = {2} ∧
      Field (cases (fun _ _ => True)) count = {1, 2} := by
  refine ⟨?_, ?_, ?_⟩
  · ext k; simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, ⟨a, b, ha, ha2, hb, -, hb3, rfl, hcov⟩, rfl⟩
      rw [count, count_pair ha (by omega) hb hb3 hcov]; simp
    · rintro rfl
      refine ⟨{1}, ⟨1, 1, by simp, by norm_num, by simp, le_rfl, by norm_num, rfl, ?_⟩, rfl⟩
      intro t ht _; simp at ht; exact Or.inl ht
  · ext k; simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, ⟨a, b, ha, ha2, hb, -, hb3, hne, hcov⟩, rfl⟩
      rw [count, count_pair ha (by omega) hb hb3 hcov, Finset.card_pair hne]
    · rintro rfl
      refine ⟨{0, 3}, ⟨0, 3, by simp, by norm_num, by simp, by norm_num, le_rfl, by norm_num, ?_⟩, rfl⟩
      intro t ht _; simp at ht; exact ht
  · ext k; simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, ⟨a, b, ha, ha2, hb, -, hb3, -, hcov⟩, rfl⟩
      rw [count, count_pair ha (by omega) hb hb3 hcov]
      by_cases hab : a = b
      · subst hab; simp
      · rw [Finset.card_pair hab]; simp
    · rintro (rfl | rfl)
      · refine ⟨{1}, ⟨1, 1, by simp, by norm_num, by simp, le_rfl, by norm_num, trivial, ?_⟩, rfl⟩
        intro t ht _; simp at ht; exact Or.inl ht
      · refine ⟨{0, 3}, ⟨0, 3, by simp, by norm_num, by simp, by norm_num, le_rfl, trivial, ?_⟩, rfl⟩
        intro t ht _; simp at ht; exact ht

end Corroboration

/-! ## Silence and coverage -/

section Silence
variable {T : Type}

/-- A detector that reports exactly the occurrences inside its coverage. -/
def exactReport (Cov : Set T) (h : Set T) : Set T := h ∩ Cov

/-- The histories compatible with silence from the exact detector. -/
def silentExact (Cov : Set T) : Set (Set T) := {h | exactReport Cov h = ∅}

/-- **Silence settles "nothing occurred in `S`" exactly when `S` is covered.** -/
theorem silence_settles_iff (Cov S : Set T) :
    (∀ h ∈ silentExact Cov, ∀ t ∈ S, t ∉ h) ↔ S ⊆ Cov := by
  constructor
  · intro hs t ht
    by_contra hc
    have : ({t} : Set T) ∈ silentExact Cov := by
      ext u; simp only [exactReport, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl; exact hc
    exact hs {t} this t ht rfl
  · intro hS h hh t ht hth
    have : t ∈ exactReport Cov h := ⟨hth, hS ht⟩
    rw [hh] at this; exact this

/-- A detector that may miss what it covers: any subset of the covered occurrences may be reported. -/
def silentLossy (Cov : Set T) : Set (Set T) := {h | ∃ r, r ⊆ h ∩ Cov ∧ r = ∅}

/-- **With possible misses, silence excludes nothing.** -/
theorem silence_with_misses (Cov : Set T) (h : Set T) : h ∈ silentLossy Cov :=
  ⟨∅, Set.empty_subset _, rfl⟩

end Silence

end CascadeResearch.Records
