import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Grain
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Revision

/-!
# Book I · Patterns over a family of accounts (2March02 placement; 2March04 pattern/matching interface)

STATUS: 2March02 Steward construction, integrated on accepted 1March06 by 2March03, renamed by the
2March04 interface migration (old module `CascadeGen9.Books.I.Laws`; exact old→new map in the 2March04
return, `INTERFACE_MAP.md`); proposed, **not seated**. The statements, hypotheses and proofs are those of
2March03-I1 `Laws` under that map. Natural home Book I (Formulation routine step 3): the rules use only
Book I concepts — family, qualification, per-account predicate, the four verdicts.

## Vocabulary (kept apart)

* An **abstract pattern** is a per-account predicate `L : σ → Prop` (for instance a per-account
  implication `P s → Q s`). It is a condition on accounts, nothing more.
* **Matching**: an account matches `L` when `L s`; a family matches it when every account does
  (`MatchesOn F L`). Matching is a property of accounts in the model, not evidence that an actual house
  satisfies anything.
* An **externally warranted premise** is a pattern that a use asserts of the family because something
  outside the mathematics (an established physical rule, an installation practice, a record) warrants
  it. The warrant is stated where the premise is used; the name `…Pattern` never supplies it.
* A **record's reading** (`Reading`) turns an observed value into a qualification; a **query** is a
  per-account predicate whose **verdict** on a family (`Entailed`, `Excluded`, `MixedAnswers`,
  `Inconsistent`) is concluded, never assumed.

## Question

What does a family matching a pattern let a verdict on `P` say about `Q`, and what does it not?

## Account (each item a premise or a theorem; nothing is a hidden field)

* **Pattern and entailed query differ in role, not type.** `MatchesOn F L` on an inhabited family is the
  same proposition as `Entailed F L` (`matchesOn_iff_entailed`). A matched pattern is *assumed* with an
  outside warrant; a query is *concluded*. Only the warrant and the role separate them, so every use must
  say where the premise comes from, and every control must show that the pattern is not its own
  conclusion.
* **Forward use** (`entailed_of_pattern`, `possible_of_pattern`): with `P → Q` in every account, an
  entailed `P` gives an entailed `Q`, and an account realizing `P` realizes `Q`. These are the general
  forms of Book I `Grain.across_forward` / `Grain.across_joint_witness` (I16). The contrapositive use is the
  existing r6 `Records.law_excludes_antecedent` (r6 name kept; not renamed while Book I release is held);
  it is called where needed (Book II `Relations`), not re-proved here.
* **The antecedent must be joint.** Separately possible antecedents give nothing: Book I
  `Grain.Examples.across_separate_not_joint` (with `Records.labels_not_compositional_and`).
* **A pattern matched throughout changes no family** (`qualify_matchesOn`, by
  `Records.qualify_of_not_discriminates`). Adopting a pattern that already holds is not information;
  adopting one that fails somewhere is a restriction whose warrant must be stated. (Kept although no
  current declaration calls it: it is a stated fact of the interface.)
* **A pattern whose truth varies across accounts** supports only the conditional (`conditional_entailed`):
  `L → Q` is entailed while `Q` itself can be mixed. Restricting the family to the matching accounts would
  report `Q` entailed; that restriction is not supplied by the varying pattern (`varying_pattern_mixed`).
* **No compatible account versus exclusion** (`pattern_record_inconsistent`, `record_excluded_inhabited`):
  a record contradicting what the pattern forces from an entailed antecedent leaves no account; a record
  that removes only some accounts and is incompatible with a query excludes it in an inhabited family
  (this second lemma uses no pattern). The two outcomes are distinct verdicts.
* **Readings** (`Reading`, `reinterpret`): a reading turns an observed value into a qualification (Book I
  `Records`: the qualification is a premise warranted by an interpretive premise outside the
  mathematics). Reinterpreting the same observed value under another reading replaces the qualification;
  it is neither a restriction nor a withdrawal in general (Book II control
  `Relations.Examples.reinterpretation_control`).
* **Integration with `Revision` (2March03).** The type `Reading V σ` is exactly the 1March06 `Revision`
  type of interpretations of record tokens (`V → Qualification σ`), and `reinterpret F read read' c` is
  the pair of meanings of the one-token presentation `⟨F, {c}⟩` under the two interpretations
  (`reinterpret_eq_sem`). The bridge **transports one result**: `reinterpret_preserves_of_le` is proved by
  rewriting with `reinterpret_eq_sem` and calling `Revision.reinterpret_preserves_of_le`. Other 1March06
  facts about changing an interpretation (for instance the non-monotonicity
  `Revision.reinterpret_nonmonotone`) are **cited**, not transported: they are stated for presentations
  and apply to a single observed value through `reinterpret_eq_sem` when a use needs them. A named
  reading premise in a case (for example a statement that an observation is read in a certain way) is a
  separate, externally warranted premise; being of type `Reading` does not make it warranted.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookI.Patterns

open Cascade.QuestionStatus

universe u v

variable {σ : Type u}

/-- **A family matches a pattern**: every account of `F` satisfies `L`. -/
def MatchesOn (F L : σ → Prop) : Prop := ∀ s, F s → L s

/-- **Role, not type.** On an inhabited family a matched pattern is an entailed predicate. -/
theorem matchesOn_iff_entailed {F L : σ → Prop} (hne : ∃ s, F s) : MatchesOn F L ↔ Entailed F L :=
  ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

/-- **Forward use of a pattern.** With `P → Q` in every account of `F`, an entailed `P` gives an entailed
`Q`. -/
theorem entailed_of_pattern {F P Q : σ → Prop} (hpat : ∀ s, F s → P s → Q s) (h : Entailed F P) :
    Entailed F Q :=
  ⟨h.1, fun s hs => hpat s hs (h.2 s hs)⟩

/-- **Forward use for possibility.** An account of `F` realizing `P` realizes `Q`. -/
theorem possible_of_pattern {F P Q : σ → Prop} (hpat : ∀ s, F s → P s → Q s)
    (h : Grain.Possible F P) : Grain.Possible F Q :=
  let ⟨s, hs, hp⟩ := h; ⟨s, hs, hpat s hs hp⟩

/-- **A pattern matched throughout changes no family.** -/
theorem qualify_matchesOn {F L : σ → Prop} (h : MatchesOn F L) : Records.qualify F L = F :=
  Records.qualify_of_not_discriminates (fun ⟨s, hs, hn⟩ => hn (h s hs))

/-- **A varying pattern gives only the conditional.** If the pattern `L` licenses `P → Q` in the accounts
where it holds, an entailed `P` entails `L → Q`. -/
theorem conditional_entailed {F L P Q : σ → Prop} (hpat : ∀ s, F s → L s → P s → Q s)
    (h : Entailed F P) : Entailed F (fun s => L s → Q s) :=
  ⟨h.1, fun s hs hl => hpat s hs hl (h.2 s hs)⟩

/-- On the accounts that match the pattern, the forward use applies. -/
theorem entailed_on_matching {F L P Q : σ → Prop} (hpat : ∀ s, F s → L s → P s → Q s)
    (h : Entailed F P) (hne : ∃ s, Records.qualify F L s) : Entailed (Records.qualify F L) Q :=
  ⟨hne, fun s hs => hpat s hs.1 hs.2 (h.2 s hs.1)⟩

/-- **No compatible account.** If the pattern forces `Q` from an entailed `P`, a record whose
qualification is incompatible with `Q` leaves an inconsistent family. -/
theorem pattern_record_inconsistent {F P Q : σ → Prop} {q : Records.Qualification σ}
    (hpat : ∀ s, F s → P s → Q s) (h : Entailed F P) (hq : ∀ s, q s → ¬ Q s) :
    Inconsistent (Records.qualify F q) :=
  fun ⟨s, hs, hqs⟩ => hq s hqs (hpat s hs (h.2 s hs))

/-- **Exclusion in an inhabited family is a different verdict.** If the qualified family is inhabited
and the qualification is incompatible with `Q`, then `Q` is excluded (not inconsistent). No pattern is
used. -/
theorem record_excluded_inhabited {F Q : σ → Prop} {q : Records.Qualification σ}
    (hq : ∀ s, q s → ¬ Q s) (hne : ∃ s, Records.qualify F q s) :
    Excluded (Records.qualify F q) Q ∧ ¬ Inconsistent (Records.qualify F q) :=
  ⟨⟨hne, fun s hs => hq s hs.2⟩, fun h => h hne⟩

/-! ## Readings -/

/-- **A reading** turns an observed value into a record qualification (an interpretive premise; its
warrant is external). -/
def Reading (V : Type v) (σ : Type u) := V → Records.Qualification σ

/-- **Reinterpreting** the same observed value `c`: the families under `read c` and under `read' c`. -/
def reinterpret (F : σ → Prop) {V : Type v} (read read' : Reading V σ) (c : V) :
    (σ → Prop) × (σ → Prop) :=
  (Records.qualify F (read c), Records.qualify F (read' c))

/-- **Bridge to `Revision` (2March03 integration).** Reinterpreting one observed value `c` is changing
the interpretation of the one-token presentation `⟨F, {c}⟩` (1March06 `Revision.Pres.sem`). -/
theorem reinterpret_eq_sem (F : σ → Prop) {V : Type v} (read read' : Reading V σ) (c : V) :
    reinterpret F read read' c =
      (Revision.Pres.sem read ⟨F, {c}⟩, Revision.Pres.sem read' ⟨F, {c}⟩) := by
  refine Prod.ext (funext fun s => propext ?_) (funext fun s => propext ?_) <;>
    · show (_ ∧ _) ↔ (_ ∧ ∀ r ∈ ({c} : Set V), _)
      simp only [Set.mem_singleton_iff, forall_eq]

/-- **A reinterpretation preserves an entailed answer when the new family lies inside the old one
and is inhabited** — the 1March06 `Revision.reinterpret_preserves_of_le`, called through the bridge.
-/
theorem reinterpret_preserves_of_le {F : σ → Prop} {V : Type v} {read read' : Reading V σ} {c : V}
    {φ : σ → Prop} (hle : (reinterpret F read read' c).2 ≤ (reinterpret F read read' c).1)
    (hne : ∃ s, (reinterpret F read read' c).2 s)
    (h : Entailed (reinterpret F read read' c).1 φ) : Entailed (reinterpret F read read' c).2 φ := by
  rw [reinterpret_eq_sem] at hle hne h ⊢
  exact Revision.reinterpret_preserves_of_le (P := ⟨F, {c}⟩) hle hne h

/-! ## Control -/

/-- **A varying pattern leaves the consequent mixed.** Accounts `Bool × Bool × Bool`, read as (does the
pattern hold, does `P` hold, does `Q` hold). The family has `(true,true,true)`, `(false,true,false)` and
`(false,true,true)`. The pattern `L → P → Q` holds in every account of the family; `P` and `L → Q` are
entailed; `L` and `Q` are mixed and differ (the third account has `Q` without `L`); restricting to the
matching accounts would report `Q` entailed. -/
theorem varying_pattern_mixed :
    let F : Bool × Bool × Bool → Prop :=
      fun s => s = (true, true, true) ∨ s = (false, true, false) ∨ s = (false, true, true)
    let L : Bool × Bool × Bool → Prop := fun s => s.1 = true
    let P : Bool × Bool × Bool → Prop := fun s => s.2.1 = true
    let Q : Bool × Bool × Bool → Prop := fun s => s.2.2 = true
    (∀ s, F s → L s → P s → Q s) ∧ Entailed F P ∧ Entailed F (fun s => L s → Q s) ∧
      MixedAnswers F L ∧ MixedAnswers F Q ∧ (∃ s, F s ∧ Q s ∧ ¬ L s) ∧
      Entailed (Records.qualify F L) Q := by
  intro F L P Q
  have hP : Entailed F P := ⟨⟨_, Or.inl rfl⟩, by rintro s (rfl | rfl | rfl) <;> rfl⟩
  have hpat : ∀ s, F s → L s → P s → Q s := by
    rintro s (rfl | rfl | rfl) hl _ <;> simp_all [L, Q]
  refine ⟨hpat, hP, conditional_entailed hpat hP,
    ⟨⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr (Or.inl rfl), by simp [L]⟩⟩,
    ⟨⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr (Or.inl rfl), by simp [Q]⟩⟩,
    ⟨_, Or.inr (Or.inr rfl), rfl, by simp [L]⟩,
    entailed_on_matching hpat hP ⟨_, Or.inl rfl, rfl⟩⟩

end CascadeGen9.BookI.Patterns
