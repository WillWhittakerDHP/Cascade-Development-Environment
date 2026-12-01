import Cascade.PriorArt.Incomplete
import Cascade.Relations
import Cascade.Family

/-!
# Cascade.Correspondence.Incomplete — certain answers against Cascade's verdicts

`Cascade.PriorArt.Incomplete` states Libkin's definitions.  This module compares them with
Cascade's answer fields and verdicts.

**The family and the answers.**  For a core input `I`, `rep I` — written `⟦I⟧` — is its set of
admissible interpretations.  This transfers Libkin's notation, not his framework: Cascade's
interpretations are not inputs, and `⟦I⟧` may be empty, which Cascade reports as *no admissible
situation*.  Given the family, Cascade's exact answer field `Cascade.Answer.Field Γ q = q '' Γ` *is* the set
of answers `Q(⟦x⟧)` (`field_eq_image`); the core's possible answers are the members of the field
(`possibleAns_iff_mem_field`), and its verdict is a function of the field
(`semanticAnswer_eq_ofField`).

**Certain answers against determined verdicts.**  For a single-valued question read as
`m ↦ {q m}` (`certVal`), over any answer type with two distinct values: `cert∩ = {a}` iff the
verdict is determined `a` (`determined_iff_certVal`); `cert∩ = univ` iff the family is empty
(`PriorArt.Incomplete.certVal_eq_univ_iff`); `cert∩ = ∅` iff the question is underdetermined
(`under_iff_certVal_empty`).  The core's verdicts satisfy the same three equivalences
(`semanticAnswer_determined_iff_certVal`, `semanticAnswer_noAdmissible_iff_certVal`,
`semanticAnswer_under_iff_certVal`).  `cert∩` forgets which answers occur (`certVal_forgets`);
the field does not.

**Boolean queries.**  Determined *true* iff `p` is certain and `¬p` is not; determined *false*
iff `¬p` is certain and `p` is not; underdetermined iff neither is certain; empty family iff both
are (`definite_true_iff`, `definite_false_iff`, `under_iff_neither_certain`,
`empty_iff_both_certain`).  So the verdict of a presupposition-free polar question **is** the pair
of classical certain answers to the body and to its negation (`semanticAnswer_tt_iff`,
`semanticAnswer_tt_under_iff`).  Two consequential differences: certainty is vacuous on an empty
family while a determined answer is not (`not_definite_of_empty`, `semanticAnswer_inconsistent`),
and "the certain answer is false" means only *not certain*, not "determined no"
(`not_certain_not_definite`).  A determined verdict over a listed family is the set-level
determined verdict (`listed_determined_iff`), and on the empty list it fails where the classical
certain answer is everything (`listed_nil_vs_certInter`).

**Information order.**  Restricting the family moves up Libkin's `⊑`: the field can only shrink
(`field_mono`), classical certain answers can only grow (`PriorArt.Incomplete.certInter_antitone`),
and a determined answer survives unless the family becomes empty
(`determined_persists_or_empty`; the core instance is `Inquiry.determined_persists`).

**Not claimed.**  That a core input is a representation system in the sense of Imieliński and
Lipski (no closure of inputs under queries is stated); that Cascade's verdict is Libkin's `cert_O`
or `cert_K` for an ordering on answers (no information order on `Ans` is defined); any complexity
correspondence.
-/

namespace Cascade.Correspondence.Incomplete
open Cascade Cascade.PriorArt.Incomplete

/-! ## The answer field is the set of answers over the admissible family -/

/-- The set `⟦I⟧` of admissible interpretations of a core input (Libkin's notation for the
semantics of an incomplete object; here a notation transfer, not his framework). -/
def rep (I : Input) : Set World := {W | Admissible I W}

/-- Libkin's `Q(⟦x⟧) = {Q(y) | y ∈ ⟦x⟧}` is, definitionally, Cascade's exact answer field. -/
theorem field_eq_image {M A : Type} (Γ : Set M) (q : M → A) : Cascade.Answer.Field Γ q = q '' Γ := rfl

theorem possibleAns_iff_mem_field (I : Input) (q : Question) (a : Ans) :
    PossibleAns I q a ↔ a ∈ Cascade.Answer.Field (rep I) (answerOf I q) := by
  rw [Cascade.Answer.Field.mem_iff]; rfl

open Classical in
/-- The verdict read off an answer field. -/
noncomputable def ofField (F : Set Ans) : Verdict :=
  Verdict.ofPoss ⟨decide (Ans.yes ∈ F), decide (Ans.no ∈ F), decide (Ans.inapplicable ∈ F)⟩

/-- The core's semantic answer is a function of its answer field. -/
theorem semanticAnswer_eq_ofField (I : Input) (q : Question) :
    semanticAnswer I q = ofField (Cascade.Answer.Field (rep I) (answerOf I q)) := by
  -- the two Poss records agree definitionally: `PossibleAns I q a` unfolds to membership in the field
  unfold semanticAnswer ofField
  congr 1

/-! ## Classical certain answers against determined verdicts -/

section Generic
variable {M α A : Type}

/-- **Determined `a` ⟺ the classical certain answer is exactly `{a}`.** -/
theorem determined_iff_certVal [Nontrivial A] (Γ : Set M) (q : M → A) (a : A) :
    Cascade.Answer.Field.Determined Γ q a ↔ certVal Γ q = {a} := by
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    ext b
    rw [mem_certVal, Set.mem_singleton_iff]
    constructor
    · intro hb; rw [hb m hm, h m hm]
    · rintro rfl m' hm'; rw [h m' hm']
  · intro h
    have ha : a ∈ certVal Γ q := by rw [h]; exact Set.mem_singleton a
    refine ⟨?_, fun m hm => ((mem_certVal Γ q a).mp ha m hm).symm⟩
    by_contra hne
    have he : Γ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hu : certVal Γ q = Set.univ := (certVal_eq_univ_iff Γ q).mpr he
    obtain ⟨b, hb⟩ := exists_ne a
    have : b ∈ certVal Γ q := by rw [hu]; exact Set.mem_univ b
    rw [h] at this
    exact hb this

/-- **Underdetermined ⟺ the classical certain answer is empty.** -/
theorem under_iff_certVal_empty [Nontrivial A] (Γ : Set M) (q : M → A) :
    Cascade.Answer.Field.Underdetermined Γ q ↔ certVal Γ q = ∅ := by
  constructor
  · rintro ⟨m₁, h₁, m₂, h₂, hne⟩
    ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    exact hne (((mem_certVal Γ q b).mp hb m₁ h₁).symm.trans ((mem_certVal Γ q b).mp hb m₂ h₂))
  · intro h
    rcases Cascade.Answer.Field.trichotomy Γ q with he | ⟨a, hd⟩ | hu
    · have := (certVal_eq_univ_iff Γ q).mpr he
      rw [h] at this
      exact absurd this Set.empty_ne_univ
    · rw [(determined_iff_certVal Γ q a).mp hd] at h
      exact absurd h (Set.singleton_ne_empty a)
    · exact hu

/-- **Classical certain answers forget what the answer field keeps:** two families with different
fields, hence different verdicts, have the same certain answer `∅`. -/
theorem certVal_forgets :
    ∃ Γ₁ Γ₂ : Set Ans, Cascade.Answer.Field Γ₁ id ≠ Cascade.Answer.Field Γ₂ id ∧
      certVal Γ₁ id = ∅ ∧ certVal Γ₂ id = ∅ := by
  refine ⟨{.yes, .no}, Set.univ, ?_, ?_, ?_⟩
  · intro h
    have : Ans.inapplicable ∈ Cascade.Answer.Field ({Ans.yes, Ans.no} : Set Ans) id := by
      rw [h]; exact ⟨.inapplicable, Set.mem_univ _, rfl⟩
    obtain ⟨m, hm, e⟩ := this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl <;> simp at e
  · ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    have h1 := (mem_certVal _ _ b).mp hb .yes (by simp)
    have h2 := (mem_certVal _ _ b).mp hb .no (by simp)
    exact absurd (h1.symm.trans h2) (by decide)
  · ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    have h1 := (mem_certVal _ _ b).mp hb .yes (Set.mem_univ _)
    have h2 := (mem_certVal _ _ b).mp hb .no (Set.mem_univ _)
    exact absurd (h1.symm.trans h2) (by decide)

/-! ## Boolean queries: the verdict is the pair of certain answers to `p` and `¬p` -/

theorem definite_true_iff (Γ : Set M) (p : M → Bool) :
    Cascade.Answer.Field.Determined Γ p true ↔
      CertainB Γ (fun m => p m = true) ∧ ¬ CertainB Γ (fun m => p m = false) := by
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    refine ⟨h, fun h' => ?_⟩
    have := (h m hm).symm.trans (h' m hm); cases this
  · rintro ⟨h, h'⟩
    refine ⟨?_, h⟩
    by_contra hne
    exact h' (fun m hm => (hne ⟨m, hm⟩).elim)

theorem definite_false_iff (Γ : Set M) (p : M → Bool) :
    Cascade.Answer.Field.Determined Γ p false ↔
      CertainB Γ (fun m => p m = false) ∧ ¬ CertainB Γ (fun m => p m = true) := by
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    refine ⟨h, fun h' => ?_⟩
    have := (h m hm).symm.trans (h' m hm); cases this
  · rintro ⟨h, h'⟩
    refine ⟨?_, h⟩
    by_contra hne
    exact h' (fun m hm => (hne ⟨m, hm⟩).elim)

theorem empty_iff_both_certain (Γ : Set M) (p : M → Bool) :
    Γ = ∅ ↔ CertainB Γ (fun m => p m = true) ∧ CertainB Γ (fun m => p m = false) := by
  constructor
  · rintro rfl; exact ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩
  · rintro ⟨h, h'⟩
    ext m
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hm
    have := (h m hm).symm.trans (h' m hm); cases this

theorem under_iff_neither_certain (Γ : Set M) (p : M → Bool) :
    Cascade.Answer.Field.Underdetermined Γ p ↔ ¬ CertainB Γ (fun m => p m = true) ∧ ¬ CertainB Γ (fun m => p m = false) := by
  constructor
  · rintro ⟨m₁, h₁, m₂, h₂, hne⟩
    constructor
    · intro h; exact hne ((h m₁ h₁).trans (h m₂ h₂).symm)
    · intro h; exact hne ((h m₁ h₁).trans (h m₂ h₂).symm)
  · rintro ⟨h, h'⟩
    simp only [CertainB, not_forall] at h h'
    obtain ⟨m₁, h₁, e₁⟩ := h
    obtain ⟨m₂, h₂, e₂⟩ := h'
    refine ⟨m₁, h₁, m₂, h₂, fun e => ?_⟩
    cases hp : p m₁ <;> cases hq : p m₂ <;> simp_all

/-- Certainty is vacuous on an empty family (`PriorArt.Incomplete.certain_of_empty`), while a
determined answer is not. -/
theorem not_definite_of_empty (q : M → A) (a : A) : ¬ Cascade.Answer.Field.Determined (∅ : Set M) q a :=
  fun ⟨⟨_, h⟩, _⟩ => absurd h (Set.notMem_empty _)

/-- "The certain answer is false" means *not certain*, not "determined no": over both Boolean
values, `id` is neither certainly true nor determined false (it is underdetermined). -/
theorem not_certain_not_definite :
    ¬ CertainB (Set.univ : Set Bool) (fun b => id b = true) ∧
      ¬ Cascade.Answer.Field.Determined (Set.univ : Set Bool) id false ∧ Cascade.Answer.Field.Underdetermined (Set.univ : Set Bool) id := by
  refine ⟨fun h => absurd (h false (Set.mem_univ _)) (by decide), fun ⟨_, h⟩ => absurd (h true (Set.mem_univ _)) (by decide),
    true, Set.mem_univ _, false, Set.mem_univ _, by decide⟩

/-! ## Information order -/

theorem field_mono {Γ Γ' : Set M} (q : M → A) (h : InfoLE Γ Γ') :
    Cascade.Answer.Field Γ' q ⊆ Cascade.Answer.Field Γ q := Cascade.Answer.Field.mono h q

theorem determined_persists_or_empty {Γ Γ' : Set M} {q : M → A} {a : A}
    (hd : Cascade.Answer.Field.Determined Γ q a) (h : InfoLE Γ Γ') : Cascade.Answer.Field.Determined Γ' q a ∨ Γ' = ∅ := by
  by_cases he : Γ' = ∅
  · exact Or.inr he
  · exact Or.inl ⟨Set.nonempty_iff_ne_empty.mpr he, fun m hm => hd.2 m (h hm)⟩

end Generic

/-- On a listed family, the determined verdict is the set-level determined verdict. -/
theorem listed_determined_iff {W A : Type} (ws : List W) (q : W → A) (a : A) :
    Listed.Determined ws q a ↔ Cascade.Answer.Field.Determined {w | w ∈ ws} q a := by
  unfold Listed.Determined Cascade.Answer.Field.Determined
  constructor
  · rintro ⟨hne, h⟩
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws hne
    exact ⟨⟨w, hw⟩, h⟩
  · rintro ⟨⟨w, hw⟩, h⟩
    exact ⟨List.ne_nil_of_mem hw, h⟩

/-- On the empty list nothing is determined, while the classical certain answer is everything. -/
theorem listed_nil_vs_certInter {W A : Type} [Nontrivial A] (q : W → A) (a : A) :
    ¬ Listed.Determined ([] : List W) q a ∧ certVal {w | w ∈ ([] : List W)} q = Set.univ := by
  refine ⟨fun h => h.1 rfl, (certVal_eq_univ_iff _ q).mpr ?_⟩
  ext w; simp


/-! ## The core's verdicts -/

theorem ans_nontrivial : Nontrivial Ans := ⟨⟨.yes, .no, by decide⟩⟩

theorem semanticAnswer_determined_iff_certVal (I : Input) (q : Question) (a : Ans) :
    semanticAnswer I q = .determined a ↔ certVal (rep I) (answerOf I q) = {a} := by
  have := ans_nontrivial
  rw [semanticAnswer_determined_iff, ← determined_iff_certVal]
  rfl

theorem semanticAnswer_noAdmissible_iff_certVal (I : Input) (q : Question) :
    semanticAnswer I q = .noAdmissible ↔ certVal (rep I) (answerOf I q) = Set.univ := by
  have := ans_nontrivial
  rw [semanticAnswer_noAdmissible_iff, certVal_eq_univ_iff, Set.eq_empty_iff_forall_notMem]
  simp only [rep, Set.mem_ofPred_eq, not_exists]

theorem semanticAnswer_under_iff_certVal (I : Input) (q : Question) :
    (∃ p, semanticAnswer I q = .underdetermined p) ↔ certVal (rep I) (answerOf I q) = ∅ := by
  have := ans_nontrivial
  rw [← under_iff_certVal_empty]
  constructor
  · rintro ⟨p, hp⟩
    rcases Cascade.Answer.Field.trichotomy (rep I) (answerOf I q) with he | ⟨a, hd⟩ | hu
    · have : semanticAnswer I q = .noAdmissible := by
        rw [semanticAnswer_noAdmissible_iff]
        rintro ⟨W, hW⟩
        exact absurd (show W ∈ rep I from hW) (by rw [he]; exact Set.notMem_empty W)
      rw [hp] at this; cases this
    · have : semanticAnswer I q = .determined a := (semanticAnswer_determined_iff I q a).mpr hd
      rw [hp] at this; cases this
    · exact hu
  · intro hu
    cases h : semanticAnswer I q with
    | noAdmissible =>
      obtain ⟨W, hW, -⟩ := hu
      exact (((semanticAnswer_noAdmissible_iff I q).mp h) ⟨W, hW⟩).elim
    | determined a =>
      exact absurd hu (Cascade.Answer.Field.determined_not_underdetermined ((semanticAnswer_determined_iff I q a).mp h))
    | underdetermined p => exact ⟨p, rfl⟩

open Classical in
/-- For a presupposition-free polar question the answer is yes/no by the body. -/
theorem answerOf_tt (I : Input) (b : Fml) (W : World) :
    answerOf I ⟨.tt, b⟩ W = if fsem I W I.laws [] b then .yes else .no := by
  simp only [answerOf, fsem, ite_true]

/-- **The core's verdict on a presupposition-free polar question is the pair of classical
certain answers to the body and to its negation.** -/
theorem semanticAnswer_tt_iff (I : Input) (b : Fml) :
    (semanticAnswer I ⟨.tt, b⟩ = .determined .yes ↔
        CertainB (rep I) (fun W => fsem I W I.laws [] b) ∧
          ¬ CertainB (rep I) (fun W => ¬ fsem I W I.laws [] b)) ∧
    (semanticAnswer I ⟨.tt, b⟩ = .determined .no ↔
        CertainB (rep I) (fun W => ¬ fsem I W I.laws [] b) ∧
          ¬ CertainB (rep I) (fun W => fsem I W I.laws [] b)) ∧
    (semanticAnswer I ⟨.tt, b⟩ = .noAdmissible ↔
        CertainB (rep I) (fun W => fsem I W I.laws [] b) ∧
          CertainB (rep I) (fun W => ¬ fsem I W I.laws [] b)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [semanticAnswer_determined_iff]
    simp only [answerOf_tt, CertainB, rep, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨W, hW⟩, h⟩
      refine ⟨fun W' hW' => ?_, fun h' => ?_⟩
      · have hy := h W' hW'
        by_cases hb : fsem I W' I.laws [] b
        · exact hb
        · simp [hb] at hy
      · have hy := h W hW
        by_cases hb : fsem I W I.laws [] b
        · exact h' W hW hb
        · simp [hb] at hy
    · rintro ⟨h, h'⟩
      simp only [not_forall, not_not] at h'
      obtain ⟨W, hW, -⟩ := h'
      exact ⟨⟨W, hW⟩, fun W' hW' => by simp [h W' hW']⟩
  · rw [semanticAnswer_determined_iff]
    simp only [answerOf_tt, CertainB, rep, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨W, hW⟩, h⟩
      refine ⟨fun W' hW' => ?_, fun h' => ?_⟩
      · have hy := h W' hW'
        by_cases hb : fsem I W' I.laws [] b
        · simp [hb] at hy
        · exact hb
      · have hy := h W hW
        by_cases hb : fsem I W I.laws [] b
        · simp [hb] at hy
        · exact hb (h' W hW)
    · rintro ⟨h, h'⟩
      simp only [not_forall] at h'
      obtain ⟨W, hW, -⟩ := h'
      exact ⟨⟨W, hW⟩, fun W' hW' => by simp [h W' hW']⟩
  · rw [semanticAnswer_noAdmissible_iff]
    simp only [CertainB, rep, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun W hW => (h ⟨W, hW⟩).elim, fun W hW => (h ⟨W, hW⟩).elim⟩
    · rintro ⟨h, h'⟩ ⟨W, hW⟩
      exact h' W hW (h W hW)

/-- **The fourth clause** (with `semanticAnswer_tt_iff`, the whole four-way correspondence): a
presupposition-free polar question is underdetermined exactly when neither the body nor its
negation is classically certain. -/
theorem semanticAnswer_tt_under_iff (I : Input) (b : Fml) :
    (∃ p, semanticAnswer I ⟨.tt, b⟩ = .underdetermined p) ↔
      ¬ CertainB (rep I) (fun W => fsem I W I.laws [] b) ∧
        ¬ CertainB (rep I) (fun W => ¬ fsem I W I.laws [] b) := by
  obtain ⟨hy, hn, he⟩ := semanticAnswer_tt_iff I b
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · by_cases h2 : CertainB (rep I) (fun W => ¬ fsem I W I.laws [] b)
      · have := he.mpr ⟨h1, h2⟩; rw [hp] at this; cases this
      · have := hy.mpr ⟨h1, h2⟩; rw [hp] at this; cases this
    · by_cases h1 : CertainB (rep I) (fun W => fsem I W I.laws [] b)
      · have := he.mpr ⟨h1, h2⟩; rw [hp] at this; cases this
      · have := hn.mpr ⟨h2, h1⟩; rw [hp] at this; cases this
  · rintro ⟨h1, h2⟩
    cases h : semanticAnswer I ⟨.tt, b⟩ with
    | noAdmissible => exact absurd ((he.mp h).1) h1
    | underdetermined p => exact ⟨p, rfl⟩
    | determined a =>
      cases a with
      | yes => exact absurd (hy.mp h).1 h1
      | no => exact absurd (hn.mp h).1 h2
      | inapplicable =>
        exfalso
        obtain ⟨⟨W, hW⟩, hall⟩ := (semanticAnswer_determined_iff I _ _).mp h
        have := hall W hW
        rw [answerOf_tt] at this
        split at this <;> cases this

/-- An inconsistent input: the single constraint `ff`. -/
def Iinc : Input := { Cascade.I0 with constraints := [.ff] }

/-- **Consequential difference on an empty family.**  The inconsistent input makes *every* body and
its negation classically certain, while the core reports no admissible situation, never a
determined answer. -/
theorem semanticAnswer_inconsistent (b : Fml) :
    CertainB (rep Iinc) (fun W => fsem Iinc W Iinc.laws [] b) ∧
      CertainB (rep Iinc) (fun W => ¬ fsem Iinc W Iinc.laws [] b) ∧
      semanticAnswer Iinc ⟨.tt, b⟩ = .noAdmissible := by
  have hno : ¬ ∃ W, Admissible Iinc W := by
    rintro ⟨W, hW⟩
    have := hW.cons .ff (by simp [Iinc])
    simp [fsem] at this
  refine ⟨fun W hW => (hno ⟨W, hW⟩).elim, fun W hW => (hno ⟨W, hW⟩).elim, ?_⟩
  exact (semanticAnswer_noAdmissible_iff _ _).mpr hno

end Cascade.Correspondence.Incomplete
