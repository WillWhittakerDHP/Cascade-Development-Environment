import Cascade.Supply
import Cascade.Observation
import Inquiry.Resolution
import CascadeMemory.Inquiry.DisturbingTests.DestructiveSettling
import Mathlib.Tactic

/-!
# Four kinds of missing information, and dependence on the occasion

**Missing information.**  A test reads situations by `out : M → O`.
* (i) A test not performed and (iii) one performed whose outcome was withdrawn leave the same family of situations (both
  are `Cascade.Supply.Conservative`), hence the same field for every question about situations
  (`Examples.MissingA1.same_fields`, `Examples.MissingA1.same_determined`).  The history question "what did the test
  say?" separates them (`Examples.MissingA1.history_separates`) when the family is nonempty, and not otherwise
  (`Examples.MissingA1.history_needs_nonempty`).  Re-admission is a function of the record in (iii)
  (`Examples.MissingA1.readmit_withdrawn`, `Examples.MissingA1.readmit_uniform`).  From the record in (i), as from any
  fixed object, an act that reaches the performed family of the actual outcome in every situation exists iff `out` is
  constant on the family (`Examples.MissingA1.fixed_input_uniform_iff`).
* (ii) With every history admitted, a silent exact detector of coverage `Cov` agrees with (i) on the region `S` iff
  `S ∩ Cov = ∅` (`Examples.MissingA2.silent_eq_unperformed_on_iff`, `Examples.MissingA2.silent_fields_on_iff`), and
  settles "nothing in `S`" iff `S ⊆ Cov` (`Examples.MissingA2.silence_settles_iff`,
  `Examples.MissingA2.silence_determines_iff`).  Several silent detectors say what one of their joint coverage says
  (`Examples.MissingA2.iInter_silentExact`).  Under a prior these equivalences can fail
  (`Histories/Edits/Limits/MissingInformation.lean`).
* (iv) When the result is present and its reading law is missing, the pooled family over the candidate laws has the
  union of the supplied fields (`Examples.MissingA3.pooled_field`).  When every law determines an answer, the pooled
  family leaves the question open exactly when two laws' answers differ
  (`Examples.MissingA3.pooled_underdetermined_iff`); `Cascade.Supply.missing_not_union` is an instance
  (`Examples.MissingA3.missing_not_union_as_pooled`).  On the joint carrier, supplying a law is a restriction
  (`Examples.MissingA3.supply_is_restriction`, `Examples.MissingA3.supply_trace_restricting`), while *correcting* a
  supplied law can reopen (`Examples.MissingA3.law_correction_reopens`).
* Demands.  On the same silent family, with every history admitted, a mention-some demand is resolved iff `Cov` is
  nonempty, while the mention-all and polar demands are resolved iff `Cov` is everything
  (`Examples.MissingA4.silent_mentionSome_iff`, `Examples.MissingA4.silent_mentionAll_iff`,
  `Examples.MissingA4.silent_polar_iff`).  On a nonempty family where mention-all is settled, mention-some is open
  exactly when the settled complete answer is empty (`Examples.MissingA4.mentionSome_of_mentionAll`,
  `Examples.MissingA4.reverse_witness`).  Under a known selection rule, learning which report was given restricts at
  least as much as learning that a report is compatible.  The two agree for every report iff on the family the selection
  is the whole compatibility relation (`Examples.MissingA4.selected_eq_compatible_iff`), and they can differ
  (`Examples.MissingA4.selection_strict`).

**Dependence on the occasion.**  A reply selects which test is run.
* Correcting or withdrawing the reply leaves the outcome's restriction untouched
  (`Examples.MissingB1.correct_outcome_invariant`), and the corrected occasion need not be the occasion the corrected
  reply would have produced (`Examples.MissingB1.correction_not_replanning`).  If the reply supplied the reading law, a
  correction can reach the result (`Examples.MissingB1.interpretive_correction_reaches`).  With a reply-independent law
  the outcome's restriction stays the same, so a correction can change the family only through the reply's content
  (`Examples.MissingB1.famOccI_of_const`, `Examples.MissingB1.correct_outcome_invariant`).
* In `DestructiveSettling` test `B` reads `b` and destroys `c`, and test `C` reads `c` and destroys `b`.  After `B`, `C`
  reads `false` whatever `c` was (`Examples.MissingB2.alt_after_constant`,
  `Examples.MissingB2.alt_after_not_original`), and no strategy run afterwards settles the target on the corrected
  cell (`Examples.MissingB2.no_repair_after_selected`), which `C`
  settles when run first (`Examples.MissingB2.alt_before_resolves`).  With non-destructive tests readings commute and
  re-running repairs (`Examples.MissingB2.rerun_repairs_of_commute`, `Examples.MissingB2.nd_repair`,
  `Examples.MissingB2.nd_order_irrelevant`, against `Examples.MissingB2.destructive_order_matters`).
-/

set_option autoImplicit false

/-! ## Not performed, and performed then withdrawn -/

namespace Cascade.Histories.Edits.Examples.MissingA1
open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

variable {M O : Type}

/-- What the history records about the test.  A negative result is a standing outcome. -/
inductive Status (O : Type) where
  | notPerformed : MissingA1.Status O
  | standing : O → MissingA1.Status O
  | withdrawn : O → MissingA1.Status O

/-- The history question "what did the test say?" (`none`: it said nothing, it was not run). -/
def Status.said : MissingA1.Status O → Option O
  | .notPerformed => none
  | .standing o => some o
  | .withdrawn o => some o

/-- (i) Not performed: the family unchanged, the history records no performance. -/
def famNotPerformed (Γ : Set M) : Set (M × MissingA1.Status O) := Γ ×ˢ {Status.notPerformed}

/-- Performed with standing outcome `o`: the situations reading `o`. -/
def famStanding (Γ : Set M) (out : M → O) (o : O) : Set (M × MissingA1.Status O) :=
  restrict Γ (fun m => out m = o) ×ˢ {Status.standing o}

/-- (iii) Performed, outcome `o` recorded, standing withdrawn: occurrence kept, restriction removed. -/
def famWithdrawn (Γ : Set M) (o : O) : Set (M × MissingA1.Status O) := Γ ×ˢ {Status.withdrawn o}

theorem fst_image_singleton (Γ : Set M) (s : MissingA1.Status O) :
    Prod.fst '' (Γ ×ˢ ({s} : Set (MissingA1.Status O))) = Γ :=
  Set.fst_image_prod Γ (Set.singleton_nonempty s)

theorem notPerformed_conservative (Γ : Set M) :
    Conservative Γ (famNotPerformed (O := O) Γ) Prod.fst := fst_image_singleton Γ _

theorem withdrawn_conservative (Γ : Set M) (o : O) :
    Conservative Γ (famWithdrawn Γ o) Prod.fst := fst_image_singleton Γ _

theorem same_fields (Γ : Set M) (o : O) (B : Type) (q : M → B) :
    Field (famNotPerformed (O := O) Γ) (q ∘ Prod.fst) = Field (famWithdrawn Γ o) (q ∘ Prod.fst) := by
  rw [conservative_iff.1 (notPerformed_conservative Γ) B q,
    conservative_iff.1 (withdrawn_conservative Γ o) B q]

theorem same_determined (Γ : Set M) (o : O) {B : Type} (q : M → B) (b : B) :
    Field.Determined (famNotPerformed (O := O) Γ) (q ∘ Prod.fst) b ↔
      Field.Determined (famWithdrawn Γ o) (q ∘ Prod.fst) b := by
  rw [Field.determined_iff, Field.determined_iff, same_fields Γ o B q]

theorem said_notPerformed {Γ : Set M} (hΓ : Γ.Nonempty) :
    Field (famNotPerformed (O := O) Γ) (Status.said ∘ Prod.snd) = {none} := by
  rw [← Field.determined_iff]
  obtain ⟨m, hm⟩ := hΓ
  refine ⟨⟨(m, .notPerformed), hm, rfl⟩, ?_⟩
  rintro ⟨m', s⟩ ⟨-, hs⟩
  rw [Set.mem_singleton_iff] at hs
  subst hs; rfl

theorem said_withdrawn {Γ : Set M} (hΓ : Γ.Nonempty) (o : O) :
    Field (famWithdrawn Γ o) (Status.said ∘ Prod.snd) = {some o} := by
  rw [← Field.determined_iff]
  obtain ⟨m, hm⟩ := hΓ
  refine ⟨⟨(m, .withdrawn o), hm, rfl⟩, ?_⟩
  rintro ⟨m', s⟩ ⟨-, hs⟩
  rw [Set.mem_singleton_iff] at hs
  subst hs; rfl

theorem history_separates {Γ : Set M} (hΓ : Γ.Nonempty) (o : O) :
    Field (famNotPerformed (O := O) Γ) (Status.said ∘ Prod.snd) ≠
      Field (famWithdrawn Γ o) (Status.said ∘ Prod.snd) := by
  rw [said_notPerformed hΓ, said_withdrawn hΓ o]
  intro h
  have : (none : Option O) ∈ ({some o} : Set (Option O)) := h ▸ rfl
  simp at this

theorem history_needs_nonempty (o : O) :
    Field (famNotPerformed (O := O) (∅ : Set M)) (Status.said ∘ Prod.snd) =
      Field (famWithdrawn (∅ : Set M) o) (Status.said ∘ Prod.snd) := by
  simp [Cascade.Answer.Field, famNotPerformed, famWithdrawn]

/-- Re-admission of a withdrawn outcome: the status becomes standing again. -/
def Status.readmit : MissingA1.Status O → MissingA1.Status O
  | .withdrawn o => .standing o
  | s => s

/-- The condition re-admission imposes, read off the record alone. -/
def admits (out : M → O) : MissingA1.Status O → M → Prop
  | .withdrawn o => fun m => out m = o
  | _ => fun _ => True

/-- The re-admission act on a joint family: it reads the recorded outcome by `out`, and uses no new observation. -/
def readmitAct (out : M → O) (F : Set (M × MissingA1.Status O)) : Set (M × MissingA1.Status O) :=
  (fun p => (p.1, p.2.readmit)) '' {p | p ∈ F ∧ admits out p.2 p.1}

theorem readmit_withdrawn (Γ : Set M) (out : M → O) (o : O) :
    readmitAct out (famWithdrawn Γ o) = famStanding Γ out o := by
  ext ⟨m, s⟩
  constructor
  · rintro ⟨⟨m', s'⟩, ⟨⟨hm', hs'⟩, h⟩, he⟩
    rw [Set.mem_singleton_iff] at hs'
    subst hs'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨⟨hm', h⟩, rfl⟩
  · rintro ⟨⟨hm, h⟩, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨(m, .withdrawn o), ⟨⟨hm, rfl⟩, h⟩, rfl⟩

theorem readmit_uniform (Γ : Set M) (out : M → O) :
    ∃ act : Set (M × MissingA1.Status O) → Set M,
      ∀ o, act (famWithdrawn Γ o) = restrict Γ (fun m => out m = o) :=
  ⟨fun F => Prod.fst '' readmitAct out F, fun o => by
    show Prod.fst '' readmitAct out (famWithdrawn Γ o) = _
    rw [readmit_withdrawn]; exact fst_image_singleton _ _⟩

theorem fixed_input_uniform_iff {X : Type*} (Γ : Set M) (out : M → O) (x : X) :
    (∃ act : X → Set M, ∀ m ∈ Γ, act x = restrict Γ (fun m' => out m' = out m)) ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, out m = out m' := by
  constructor
  · rintro ⟨act, h⟩ m hm m' hm'
    have hx : m ∈ restrict Γ (fun x => out x = out m) := ⟨hm, rfl⟩
    rw [← h m hm, h m' hm'] at hx
    exact hx.2
  · intro h
    refine ⟨fun _ => Γ, fun m hm => ?_⟩
    ext x
    exact ⟨fun hx => ⟨hx, h x hx m hm⟩, fun hx => hx.1⟩

theorem notPerformed_needs_performance :
    ¬ ∃ act : Set (Bool × MissingA1.Status Bool) → Set Bool,
        ∀ m ∈ (Set.univ : Set Bool),
          act (famNotPerformed Set.univ) = restrict Set.univ (fun m' => id m' = id m) := by
  rw [fixed_input_uniform_iff]
  intro h
  exact absurd (h true trivial false trivial) (by decide)

end Cascade.Histories.Edits.Examples.MissingA1

/-! ## A silent detector -/

namespace Cascade.Histories.Edits.Examples.MissingA2
open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

variable {T : Type}

/-- Histories (event sets) compatible with silence of an exact detector of coverage `Cov`:  the detector reports
`h ∩ Cov`, and silence means that report is empty. -/
def silentExact (Cov : Set T) : Set (Set T) := {h | h ∩ Cov = ∅}

theorem silence_settles_iff (Cov S : Set T) :
    (∀ h ∈ silentExact Cov, ∀ t ∈ S, t ∉ h) ↔ S ⊆ Cov := by
  constructor
  · intro hs t ht
    by_contra hc
    have hmem : ({t} : Set T) ∈ silentExact Cov := by
      show {t} ∩ Cov = ∅
      ext u
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro rfl; exact hc
    exact hs {t} hmem t ht rfl
  · intro hS h hh t ht hth
    have hx : t ∈ h ∩ Cov := ⟨hth, hS ht⟩
    rw [show h ∩ Cov = ∅ from hh] at hx
    exact hx

theorem iInter_silentExact {ι : Sort*} (Cov : ι → Set T) : ⋂ i, silentExact (Cov i) = silentExact (⋃ i, Cov i) := by
  ext h
  simp [silentExact, Set.inter_iUnion]

theorem silence_determines_iff (Cov S : Set T) :
    Field.Determined (silentExact Cov) (fun h => h ∩ S = ∅) True ↔ S ⊆ Cov := by
  rw [← silence_settles_iff]
  constructor
  · rintro ⟨-, h⟩ k hk t ht htk
    have hk' : k ∩ S = ∅ := of_eq_true (h k hk)
    have hx : t ∈ k ∩ S := ⟨htk, ht⟩
    rw [hk'] at hx
    exact hx
  · intro h
    refine ⟨⟨∅, Set.empty_inter Cov⟩, fun k hk => eq_true ?_⟩
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro htk hts
    exact h k hk t hts htk

theorem silent_eq_unperformed_on_iff (Cov S : Set T) :
    (· ∩ S) '' silentExact Cov = (· ∩ S) '' (Set.univ : Set (Set T)) ↔ S ∩ Cov = ∅ := by
  constructor
  · intro h
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro htS htC
    have hmem : ({t} : Set T) ∈ (· ∩ S) '' (Set.univ : Set (Set T)) := by
      refine ⟨{t}, trivial, ?_⟩
      ext u
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl; exact htS
    rw [← h] at hmem
    obtain ⟨k, hk, hkt⟩ := hmem
    have h1 : t ∈ k ∩ S := by rw [show k ∩ S = {t} from hkt]; rfl
    have h2 : t ∈ k ∩ Cov := ⟨h1.1, htC⟩
    rw [show k ∩ Cov = ∅ from hk] at h2
    exact h2
  · intro hSC
    apply le_antisymm (Set.image_mono (Set.subset_univ _))
    rintro _ ⟨k, -, rfl⟩
    refine ⟨k ∩ S, ?_, by simp⟩
    show k ∩ S ∩ Cov = ∅
    rw [Set.inter_assoc, hSC, Set.inter_empty]

theorem silent_fields_on_iff (Cov S : Set T) :
    (∀ (B : Type) (q : Set T → B),
        Field (silentExact Cov) (q ∘ (· ∩ S)) = Field Set.univ (q ∘ (· ∩ S))) ↔ S ∩ Cov = ∅ := by
  rw [← silent_eq_unperformed_on_iff]
  simp only [Field.comp]
  exact Field.eq_iff_forall

/-- A detector that may miss what it covers: silence is compatible with every history. -/
def silentLossy (Cov : Set T) : Set (Set T) := {h | ∃ r, r ⊆ h ∩ Cov ∧ r = ∅}

theorem silentLossy_eq_univ (Cov : Set T) : silentLossy Cov = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨∅, Set.empty_subset _, rfl⟩

end Cascade.Histories.Edits.Examples.MissingA2

/-! ## Result present, reading law missing -/

namespace Cascade.Histories.Edits.Examples.MissingA3
open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

variable {Λ M R A : Type}

/-- The pooled family: a candidate law together with a situation that, under that law, produces the
recorded raw result `r`. -/
def pooled (Γ : Set M) (law : Λ → M → R) (r : R) : Set (Λ × M) := {p | p.2 ∈ Γ ∧ law p.1 p.2 = r}

/-- The family once law `l` is supplied. -/
def supplied (Γ : Set M) (law : Λ → M → R) (r : R) (l : Λ) : Set M :=
  restrict Γ (fun m => law l m = r)

theorem pooled_field (Γ : Set M) (law : Λ → M → R) (r : R) (Q : Λ × M → A) :
    Field (pooled Γ law r) Q = ⋃ l, Field (supplied Γ law r l) (fun m => Q (l, m)) := by
  ext a
  simp only [Field.mem_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨l, m⟩, ⟨hm, hl⟩, rfl⟩; exact ⟨l, m, ⟨hm, hl⟩, rfl⟩
  · rintro ⟨l, m, ⟨hm, hl⟩, rfl⟩; exact ⟨(l, m), ⟨hm, hl⟩, rfl⟩

theorem pooled_field_of_determined {Γ : Set M} {law : Λ → M → R} {r : R} {Q : Λ × M → A}
    {a : Λ → A} (h : ∀ l, Field.Determined (supplied Γ law r l) (fun m => Q (l, m)) (a l)) :
    Field (pooled Γ law r) Q = Set.range a := by
  rw [pooled_field, Set.iUnion_congr (fun l => Field.determined_iff.1 (h l))]
  exact Set.iUnion_singleton_eq_range a

theorem pooled_underdetermined_iff {Γ : Set M} {law : Λ → M → R} {r : R} {Q : Λ × M → A}
    {a : Λ → A} (h : ∀ l, Field.Determined (supplied Γ law r l) (fun m => Q (l, m)) (a l)) :
    Field.Underdetermined (pooled Γ law r) Q ↔ ∃ l l', a l ≠ a l' := by
  rw [Field.underdetermined_iff, pooled_field_of_determined h]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, hne⟩; exact ⟨l, l', hne⟩
  · rintro ⟨l, l', hne⟩; exact ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, hne⟩

theorem missing_not_union_as_pooled :
    (∀ σ : Bool, ∃ a, Field.Determined
        (supplied (Set.univ : Set Unit) (fun (_ : Bool) (_ : Unit) => ()) () σ) (fun _ => σ) a) ∧
      Field.Underdetermined
        (pooled (Set.univ : Set Unit) (fun (_ : Bool) (_ : Unit) => ()) ()) (fun p => p.1) := by
  have hp : pooled (Set.univ : Set Unit) (fun (_ : Bool) (_ : Unit) => ()) () = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨trivial, rfl⟩
  have hs : ∀ σ : Bool,
      supplied (Set.univ : Set Unit) (fun (_ : Bool) (_ : Unit) => ()) () σ = Set.univ :=
    fun _ => Set.eq_univ_of_forall fun _ => ⟨trivial, rfl⟩
  have hr := Cascade.Supply.missing_not_union
  dsimp only at hr
  exact ⟨fun σ => by rw [hs]; exact hr.1 σ, by rw [hp]; exact hr.2⟩

theorem supply_is_restriction (Γ : Set M) (law : Λ → M → R) (r : R) (l₀ : Λ) :
    restrict (pooled Γ law r) (fun p => p.1 = l₀) = ({l₀} : Set Λ) ×ˢ supplied Γ law r l₀ := by
  ext ⟨l, m⟩
  constructor
  · rintro ⟨⟨hm, hl⟩, rfl⟩; exact ⟨rfl, hm, hl⟩
  · rintro ⟨hl, hm, hlaw⟩
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact ⟨⟨hm, hlaw⟩, rfl⟩

theorem supply_trace_restricting (Γ : Set M) (law : Λ → M → R) (r : R) (l₀ : Λ) :
    Restricting (Prod.snd '' pooled Γ law r) (supplied Γ law r l₀) id := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨(l₀, m), hm, rfl⟩

theorem law_correction_reopens :
    Field.Determined (supplied (Set.univ : Set Bool) (fun l m => xor l m) true false) id true ∧
      Field.Determined (supplied (Set.univ : Set Bool) (fun l m => xor l m) true true) id false ∧
      Reopening (supplied (Set.univ : Set Bool) (fun l m => xor l m) true false)
        (supplied (Set.univ : Set Bool) (fun l m => xor l m) true true) id ∧
      Field.Underdetermined (pooled (Set.univ : Set Bool) (fun l m => xor l m) true) Prod.snd := by
  refine ⟨⟨⟨true, trivial, rfl⟩, fun m hm => ?_⟩, ⟨⟨false, trivial, rfl⟩, fun m hm => ?_⟩, ?_,
    ⟨(false, true), ⟨trivial, rfl⟩, (true, false), ⟨trivial, rfl⟩, by decide⟩⟩
  · obtain ⟨-, h⟩ := hm; cases m <;> simp_all
  · obtain ⟨-, h⟩ := hm; cases m <;> simp_all
  · intro h
    have hx := h ⟨false, ⟨trivial, rfl⟩, rfl⟩
    obtain ⟨-, h'⟩ := hx
    simp at h'

end Cascade.Histories.Edits.Examples.MissingA3

/-! ## Demands: mention-some, mention-all, polar; selected reports -/

namespace Cascade.Histories.Edits.Examples.MissingA4
open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

open _root_.Inquiry.Resolution MissingA2

variable {T : Type}

theorem silent_mentionSome_iff (Cov : Set T) :
    silentExact Cov ∈ mentionSome (fun (h : Set T) (t : T) => t ∉ h) ↔ Cov.Nonempty := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hc : Covᶜ ∈ silentExact Cov := by
      show Covᶜ ∩ Cov = ∅
      exact Set.compl_inter_self Cov
    by_contra hn
    exact ht Covᶜ hc hn
  · rintro ⟨t, htC⟩
    refine ⟨t, fun h hh hth => ?_⟩
    have hx : t ∈ h ∩ Cov := ⟨hth, htC⟩
    rw [show h ∩ Cov = ∅ from hh] at hx
    exact hx

theorem silent_mentionAll_iff (Cov : Set T) :
    silentExact Cov ∈ partIssue (fun h : Set T => hᶜ) ↔ Cov = Set.univ := by
  constructor
  · rintro ⟨a, ha⟩
    have h1 : (∅ : Set T)ᶜ = a := ha ∅ (Set.empty_inter Cov)
    have h2 : Covᶜᶜ = a := ha Covᶜ (Set.compl_inter_self Cov)
    rw [compl_compl] at h2
    rw [h2, ← h1, Set.compl_empty]
  · rintro rfl
    refine ⟨Set.univ, fun h hh => ?_⟩
    have he : h = ∅ := (Set.inter_univ h).symm.trans hh
    show hᶜ = Set.univ
    rw [he, Set.compl_empty]

theorem silent_polar_iff (Cov : Set T) :
    silentExact Cov ∈ polar {h : Set T | h = ∅} ↔ Cov = Set.univ := by
  constructor
  · rintro (h | h)
    · have hc : Covᶜ = ∅ := h (Set.compl_inter_self Cov)
      exact Set.compl_empty_iff.1 hc
    · exact absurd rfl (h (Set.empty_inter Cov))
  · rintro rfl
    left
    intro h hh
    exact (Set.inter_univ h).symm.trans hh

theorem mentionSome_before_mentionAll :
    silentExact ({true} : Set Bool) ∈ mentionSome (fun (h : Set Bool) t => t ∉ h) ∧
      silentExact ({true} : Set Bool) ∉ partIssue (fun h : Set Bool => hᶜ) ∧
      silentExact ({true} : Set Bool) ∉ polar {h : Set Bool | h = ∅} := by
  have hne : ({true} : Set Bool) ≠ Set.univ := fun h => by
    have hf : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at hf
  exact ⟨(silent_mentionSome_iff _).2 ⟨true, rfl⟩, fun h => hne ((silent_mentionAll_iff _).1 h),
    fun h => hne ((silent_polar_iff _).1 h)⟩

theorem mentionSome_of_mentionAll {W B : Type} {P : W → B → Prop} {Γ : Set W} (hΓ : Γ.Nonempty)
    (hall : Γ ∈ partIssue (fun w => {b | P w b})) :
    ∃ S₀ : Set B, (∀ w ∈ Γ, {b | P w b} = S₀) ∧ (Γ ∈ mentionSome P ↔ S₀.Nonempty) := by
  obtain ⟨S₀, hS⟩ := hall
  refine ⟨S₀, hS, ?_⟩
  obtain ⟨w₀, hw₀⟩ := hΓ
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [← hS w₀ hw₀]
    exact hb w₀ hw₀
  · rintro ⟨b, hb⟩
    refine ⟨b, fun w hw => ?_⟩
    have hx : b ∈ {b | P w b} := by rw [show {b | P w b} = S₀ from hS w hw]; exact hb
    exact hx

theorem reverse_witness :
    silentExact (Set.univ : Set Bool) ∈ partIssue (fun h : Set Bool => {t | t ∈ h}) ∧
      silentExact (Set.univ : Set Bool) ∉ mentionSome (fun (h : Set Bool) t => t ∈ h) := by
  refine ⟨⟨∅, fun h hh => ?_⟩, ?_⟩
  · have he : h = ∅ := (Set.inter_univ h).symm.trans hh
    subst he
    ext t; simp
  · rintro ⟨t, ht⟩
    exact ht ∅ (Set.empty_inter _)

/-! ### Selected versus compatible reports -/

variable {X Rp : Type}

theorem selected_sub_compatible (K : Rp → X → Prop) (o : X → Rp) (legal : ∀ x, K (o x) x)
    (Γ : Set X) (r : Rp) : restrict Γ (fun x => o x = r) ⊆ restrict Γ (K r) := by
  rintro x ⟨hx, rfl⟩
  exact ⟨hx, legal x⟩

theorem selected_eq_compatible_iff (K : Rp → X → Prop) (o : X → Rp) (legal : ∀ x, K (o x) x)
    (Γ : Set X) :
    (∀ r, restrict Γ (fun x => o x = r) = restrict Γ (K r)) ↔ ∀ x ∈ Γ, ∀ r, K r x ↔ o x = r := by
  constructor
  · intro h x hx r
    constructor
    · intro hk
      have hm : x ∈ restrict Γ (K r) := ⟨hx, hk⟩
      rw [← h r] at hm
      exact hm.2
    · rintro rfl; exact legal x
  · intro H r
    ext x
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, (H x hx r).2 he⟩, fun ⟨hx, hk⟩ => ⟨hx, (H x hx r).1 hk⟩⟩

/-- The weak report `false` is compatible with every case; `true` only with `true`. -/
def weakK (r x : Bool) : Prop := r = false ∨ x = true

theorem selection_strict :
    (∀ x, weakK (id x) x) ∧
      Field.Determined (restrict (Set.univ : Set Bool) (fun x => id x = false)) id false ∧
      Field.Underdetermined (restrict (Set.univ : Set Bool) (weakK false)) id := by
  refine ⟨fun x => by cases x <;> simp [weakK], ⟨⟨false, trivial, rfl⟩, fun m hm => hm.2⟩,
    ⟨true, ⟨trivial, Or.inl rfl⟩, false, ⟨trivial, Or.inl rfl⟩, by decide⟩⟩

end Cascade.Histories.Edits.Examples.MissingA4

/-! ## An answer selects which test is run -/

namespace Cascade.Histories.Edits.Examples.MissingB1
open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

variable {M Rep Test O : Type}

/-- An occasion: the prompting reply, the test actually performed, its recorded outcome. -/
structure Occasion (Rep Test O : Type) where
  reply : Rep
  test : Test
  outcome : O

/-- The plan: reply `a` selects test `τ a`. -/
def planned (τ : Rep → Test) (a : Rep) (o : O) : Occasion Rep Test O := ⟨a, τ a, o⟩

/-- Correct the prompting reply; the performed test and its record stay what they were. -/
def Occasion.correct (E : Occasion Rep Test O) (a' : Rep) : Occasion Rep Test O :=
  { E with reply := a' }

/-- The restriction contributed by a recorded outcome. -/
def outcomeCond (obs : Test → M → O) (t : Test) (o : O) : M → Prop := fun m => obs t m = o

/-- The family on an occasion: the reply's content `c` admitted, and the outcome's restriction. -/
def famOcc (Γ : Set M) (c : Rep → M → Prop) (obs : Test → M → O) (E : Occasion Rep Test O) : Set M :=
  restrict (restrict Γ (c E.reply)) (outcomeCond obs E.test E.outcome)

/-- The reply withdrawn entirely: only the outcome's restriction remains. -/
def famWithdrawReply (Γ : Set M) (obs : Test → M → O) (E : Occasion Rep Test O) : Set M :=
  restrict Γ (outcomeCond obs E.test E.outcome)

theorem famOcc_eq_inter (Γ : Set M) (c : Rep → M → Prop) (obs : Test → M → O)
    (E : Occasion Rep Test O) : famOcc Γ c obs E = restrict Γ (c E.reply) ∩ famWithdrawReply Γ obs E := by
  ext m
  exact ⟨fun ⟨⟨hm, hc⟩, ho⟩ => ⟨⟨hm, hc⟩, hm, ho⟩, fun ⟨⟨hm, hc⟩, _, ho⟩ => ⟨⟨hm, hc⟩, ho⟩⟩

theorem correct_outcome_invariant (Γ : Set M) (c : Rep → M → Prop) (obs : Test → M → O)
    (E : Occasion Rep Test O) (a' : Rep) :
    famOcc Γ c obs (E.correct a') = restrict Γ (c a') ∩ famWithdrawReply Γ obs E :=
  famOcc_eq_inter Γ c obs (E.correct a')

/-- Two tests each reading one coordinate. -/
def coordObs (t : Bool) (m : Bool × Bool) : Bool := if t then m.1 else m.2

theorem correction_not_replanning :
    Field.Underdetermined
        (famOcc Set.univ (fun _ _ => True) coordObs ((planned id true true).correct false)) Prod.snd ∧
      ∀ o : Bool, Field.Determined
        (famOcc Set.univ (fun _ _ => True) coordObs (planned (id : Bool → Bool) false o)) Prod.snd o := by
  refine ⟨⟨(true, true), ⟨⟨trivial, trivial⟩, rfl⟩, (true, false), ⟨⟨trivial, trivial⟩, rfl⟩,
    by decide⟩, fun o => ⟨⟨(false, o), ⟨trivial, trivial⟩, rfl⟩, fun m hm => hm.2⟩⟩

/-- **Interpretive dependence**: the reply supplies the reading law of the outcome. -/
def famOccI (Γ : Set M) (c : Rep → M → Prop) (obsI : Rep → Test → M → O)
    (E : Occasion Rep Test O) : Set M :=
  restrict (restrict Γ (c E.reply)) (fun m => obsI E.reply E.test m = E.outcome)

theorem famOccI_of_const (Γ : Set M) (c : Rep → M → Prop) (obsI : Rep → Test → M → O)
    (obs : Test → M → O) (h : ∀ a, obsI a = obs) (E : Occasion Rep Test O) :
    famOccI Γ c obsI E = famOcc Γ c obs E := by
  simp only [famOccI, famOcc, h]
  rfl

theorem interpretive_correction_reaches :
    Field.Determined (famOccI (Set.univ : Set Bool) (fun _ _ => True)
        (fun (a : Bool) (_ : Unit) m => xor a m) ⟨false, (), true⟩) id true ∧
      Field.Determined (famOccI (Set.univ : Set Bool) (fun _ _ => True)
        (fun (a : Bool) (_ : Unit) m => xor a m) ((⟨false, (), true⟩ : Occasion Bool Unit Bool).correct true))
        id false ∧
      Reopening (famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) m => xor a m) ⟨false, (), true⟩)
        (famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) m => xor a m)
          ((⟨false, (), true⟩ : Occasion Bool Unit Bool).correct true)) id := by
  refine ⟨⟨⟨true, ⟨trivial, trivial⟩, rfl⟩, fun m hm => ?_⟩,
    ⟨⟨false, ⟨trivial, trivial⟩, rfl⟩, fun m hm => ?_⟩, ?_⟩
  · obtain ⟨-, h⟩ := hm; cases m <;> simp_all
  · obtain ⟨-, h⟩ := hm; cases m <;> simp_all [Occasion.correct]
  · intro h
    have hx := h ⟨false, ⟨⟨trivial, trivial⟩, rfl⟩, rfl⟩
    obtain ⟨-, h'⟩ := hx
    simp at h'

end Cascade.Histories.Edits.Examples.MissingB1

/-! ## Destructive and non-destructive tests -/

namespace Cascade.Histories.Edits.Examples.MissingB2
open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

open Cascade.Inquiry.DisturbingTests.DestructiveSettling (Test w)

/-- Non-destructive tests: no test changes the unit. -/
def ndStep : Test → Bool × Bool × Bool → Bool × Bool × Bool := fun _ m => m

/-- The model with readings `Test.read` and effects `step`.  Its adaptive strategies are
`Cascade.Inquiry.DisturbingTests.AdaptivePlans.Tree`, and `Model.run` gives the transcript of a strategy on a unit that
each test may change. -/
abbrev tests (step : Test → Bool × Bool × Bool → Bool × Bool × Bool) :
    Inquiry.DisturbingTests.AdaptivePlans.Model (Bool × Bool × Bool) Test Bool := ⟨Test.read, step⟩

theorem alt_before_resolves : Resolves {m | m.1 = false} (Test.read .C) w := by
  rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ ha' h
  simp only [Set.mem_ofPred_eq] at ha ha'
  subst ha ha'
  simpa [w, Test.read] using h

theorem alt_after_constant (m : Bool × Bool × Bool) : Test.read .C (Test.eff .B m) = «false» := rfl

theorem alt_after_not_original : ¬ Resolves Set.univ (fun m => Test.read .C (Test.eff .B m)) (Test.read .C) := by
  intro h
  have := h (false, false, true) trivial (false, false, false) trivial rfl
  simp [Test.read] at this

theorem no_repair_after_selected (σ : Inquiry.DisturbingTests.AdaptivePlans.Tree Test Bool) :
    ¬ Resolves {m | m.1 = false}
      (fun m => (Test.read .B m, (tests Test.eff).run σ (Test.eff .B m))) w := by
  intro h
  have := h (false, false, true) rfl (false, false, false) rfl rfl
  simp [w] at this

theorem destructive_order_matters :
    (tests Test.eff).run (.ask .B fun _ => .ask .C fun _ => .done ()) (false, true, true) ≠
      ((tests Test.eff).run (.ask .C fun _ => .ask .B fun _ => .done ()) (false, true, true)).reverse := by
  decide

theorem rerun_repairs_of_commute {M E O A : Type} (Γ : Set M) (step : E → M → M) (obs : E → M → O)
    (e e' : E) (q : M → A) (hc : ∀ m, obs e' (step e m) = obs e' m) (h : Resolves Γ (obs e') q) :
    Resolves Γ (fun m => obs e' (step e m)) q := by
  intro m hm m' hm' he
  simp only [hc] at he
  exact h m hm m' hm' he

theorem nd_order_irrelevant (e e' : Test) (m : Bool × Bool × Bool) :
    (tests ndStep).run (.ask e fun _ => .ask e' fun _ => .done ()) m =
      ((tests ndStep).run (.ask e' fun _ => .ask e fun _ => .done ()) m).reverse := rfl

theorem nd_repair :
    Resolves {m | m.1 = false}
      (fun m => (Test.read .B m, (tests ndStep).run (.ask .C fun _ => .done ()) (ndStep .B m))) w := by
  rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ ha' h
  simp only [Set.mem_ofPred_eq] at ha ha'
  subst ha ha'
  simp only [Inquiry.DisturbingTests.AdaptivePlans.Model.run, ndStep, Test.read, Prod.mk.injEq, List.cons.injEq,
    and_true] at h
  simp [w, h.2]

end Cascade.Histories.Edits.Examples.MissingB2
