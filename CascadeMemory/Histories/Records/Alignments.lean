import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Tactic
import Cascade.Assembly
import CascadeMemory.Histories.Edits.MissingInformation

/-!
# Records about histories: shared names and alignments

A clause of a record is read on a history *together with an assignment of the record's names to occurrences* (`Clause`).

* **Shared names.**  A record is satisfied when one assignment serves every clause (`Sat`).  Satisfying the clauses
  separately is weaker (`sat_imp_sepSat`), and strictly so when clauses share a name
  (`Examples.TwiceOccurring.shared_name_separates`).  `sat_append_iff_agree` says when two lists of clauses
  are satisfied together.
* **Alignments between sources.**  Two records keep their own names; an alignment `ρ` says which names denote one
  occurrence (`SatAligned`).  Satisfaction is the same for an alignment and for the equality it generates
  (`satAligned_closure`, in `Records/SuppliedSameness`).  That two names denote different occurrences is a separate
  clause.
* **One pair of names.**  Leaving its alignment open admits exactly the union of "same occurrence" and "different
  occurrences" (`unknown_eq_union`).  With a clause that the names cover all occurrences, the three give different
  counts (`Examples.Corroboration.count_fields`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Cascade.Answer

/-! ## Clauses with shared names -/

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

theorem sat_append_iff_agree {cs ds : List (Clause H N O)}
    {U V : Set N} (hc : ∀ c ∈ cs, ReadsOnly c U) (hd : ∀ d ∈ ds, ReadsOnly d V) (h : H) :
    Sat (cs ++ ds) h ↔ ∃ u v : N → O,
      (∀ c ∈ cs, c h u) ∧ (∀ d ∈ ds, d h v) ∧ ∀ n ∈ U, n ∈ V → u n = v n := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, w, fun c c_mem => hw c (List.mem_append_left _ c_mem),
      fun d d_mem => hw d (List.mem_append_right _ d_mem), fun _ _ _ => rfl⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨fun n => if n ∈ U then u n else v n, fun c hmem => ?_⟩
    rcases List.mem_append.1 hmem with hm | hm
    · exact (hc c hm h _ _ fun n hn => by simp [hn]).2 (hu c hm)
    · apply (hd c hm h _ v ?_).2 (hv c hm)
      intro n hn
      by_cases hnU : n ∈ U
      · simpa [hnU] using huv n hnU hn
      · simp [hnU]

namespace Examples.TwiceOccurring

/-- A history: the times of the occurrences of one operation, by position. -/
abbrev Hist := List ℕ

/-- "The occurrence I call `n` was at a time in `[a, b]`." -/
def at_ (n : Fin 2) (a b : ℕ) : Clause Hist (Fin 2) ℕ :=
  fun h w => ∃ t, h[w n]? = some t ∧ a ≤ t ∧ t ≤ b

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

end Examples.TwiceOccurring

/-! ## Aligning the names of two sources -/

variable {N₁ N₂ : Type}

/-- Two records with their own names, satisfied together under the alignment `ρ`: names related by `ρ`
denote one occurrence. -/
def SatAligned (ρ : N₁ → N₂ → Prop) (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O)) (h : H) :
    Prop :=
  ∃ w₁ w₂, (∀ c ∈ R₁, c h w₁) ∧ (∀ c ∈ R₂, c h w₂) ∧ ∀ n m, ρ n m → w₁ n = w₂ m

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

namespace Examples.Corroboration

/-- A history: the set of times of the occurrences (one occurrence per time). -/
abbrev Hist := Finset ℕ

/-- Source 1 reports an occurrence `a` during `[0, 2]`, source 2 an occurrence `b` during `[1, 3]`, and every
occurrence during `[0, 3]` is `a` or `b`.  The coverage clause is in the names of both sources; for coverage in the
names of source 2 alone see `Counterexamples.own_coverage_forces_alignment`. -/
def cases (rel : ℕ → ℕ → Prop) : Set Hist :=
  {h | ∃ a b, a ∈ h ∧ a ≤ 2 ∧ b ∈ h ∧ 1 ≤ b ∧ b ≤ 3 ∧ rel a b ∧ ∀ t ∈ h, t ≤ 3 → t = a ∨ t = b}

/-- The number of occurrences during `[0, 3]`. -/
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

end Examples.Corroboration

end Cascade.Histories.Records
