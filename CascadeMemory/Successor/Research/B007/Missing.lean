import Cascade.Supply
import Cascade.Observation
import Inquiry.Resolution
import Mathlib.Tactic

/-!
# B007 · Four kinds of missing information, and occasion dependence

Nothing here is adopted.  This module imports release 1.0.1 (`Cascade.Supply`,
`Cascade.Observation`, `Inquiry.Resolution`) and restates, on the current build, the pieces of
B3-A10 (`silentExact`, `silence_settles_iff`), B3-A09 (the destructive Boolean triple) and the
preparation's report selection that it needs.

**Part A.**  A test with readout `out : M → O` on situations.
* (i) not performed and (iii) performed-then-withdrawn have the same situation trace (both
  `Cascade.Supply.Conservative`), hence the same field for every question about situations
  (`A1.same_fields`, `A1.same_determined`); the history question "what did the test say?"
  separates them (`A1.history_separates`, needs a nonempty family: `A1.history_needs_nonempty`).
  Re-admission is a function of the (iii) record (`A1.readmit_withdrawn`, `A1.readmit_uniform`);
  from the (i) record such an act exists iff the test is uninformative on the family
  (`A1.notPerformed_uniform_iff`).
* (ii) a silent exact detector of coverage `Cov` agrees with (i) on the region `S` iff
  `S ∩ Cov = ∅` (`A2.silent_eq_unperformed_on_iff`, `A2.silent_fields_on_iff`) and settles
  "nothing in `S`" iff `S ⊆ Cov` (`A2.silence_settles_iff`, `A2.silence_determines_iff`).
* (iv) the pooled family over candidate reading laws has the union of the supplied fields
  (`A3.pooled_field`); when every law determines an answer, the pooled family is open exactly when
  two laws' answers differ (`A3.pooled_underdetermined_iff`); the release's
  `Cascade.Supply.missing_not_union` is an instance (`A3.missing_not_union_as_pooled`).
  **On the joint carrier, supplying a law IS a restriction** (`A3.supply_is_restriction`,
  `A3.supply_trace_restricting`); what is not a restriction is *correcting* a supplied law
  (`A3.law_correction_reopens`).
* Demands: on the same silent family a mention-some demand is resolved iff `Cov` is nonempty, while
  the mention-all and polar demands are resolved iff `Cov` is everything (`A4.*`).  The reverse
  (mention-all settled, mention-some open) happens exactly when the settled complete answer is
  empty (`A4.mentionSome_of_mentionAll`, `A4.reverse_witness`).  Under a known selection rule,
  learning which report was given restricts at least as much as learning that a report is compatible,
  with equality iff the selection is the whole compatibility relation (`A4.selected_eq_compatible_iff`),
  strict on a witness (`A4.selection_strict`).

**Part B.**  A reply selects which test is run.
* Correcting or withdrawing the reply leaves the outcome's restriction untouched
  (`B1.withdrawReply_correct`, `B1.correct_outcome_invariant`, `B1.correct_restricting`); the
  corrected occasion is not the occasion the corrected reply would have produced
  (`B1.correction_not_replanning`).  If the reply supplied the reading law, a correction reaches the
  result (`B1.interpretive_correction_reaches`); with a reply-independent law it does not
  (`B1.famOccI_of_const`).
* In A09's destructive triple, after test 1 the alternative test 2 reads `false` whatever `c` was
  (`B2.alt_after_constant`, `B2.alt_after_not_original`), and **no** strategy run afterwards settles
  the target on the corrected cell (`B2.no_repair_after_selected`); with non-destructive tests
  readings commute and re-running repairs (`B2.rerun_repairs_of_commute`, `B2.nd_repair`,
  `B2.nd_order_irrelevant`, versus `B2.destructive_order_matters`).
-/

set_option autoImplicit false

namespace B007.Missing

open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

/-! ## A1 · Not performed versus performed-then-withdrawn -/

namespace A1

variable {M O : Type}

/-- What the inquiry's history records about the test. -/
inductive Status (O : Type) where
  | notPerformed : Status O
  | standing : O → Status O
  | withdrawn : O → Status O

/-- The history question "what did the test say?" (`none`: it said nothing, it was not run). -/
def Status.said : Status O → Option O
  | .notPerformed => none
  | .standing o => some o
  | .withdrawn o => some o

/-- (i) Not performed: the family unchanged, the history records no performance. -/
def famNotPerformed (Γ : Set M) : Set (M × Status O) := Γ ×ˢ {Status.notPerformed}

/-- Performed with standing outcome `o`: the situations reading `o`. -/
def famStanding (Γ : Set M) (out : M → O) (o : O) : Set (M × Status O) :=
  restrict Γ (fun m => out m = o) ×ˢ {Status.standing o}

/-- (iii) Performed, outcome `o` recorded, standing withdrawn: occurrence kept, restriction removed. -/
def famWithdrawn (Γ : Set M) (o : O) : Set (M × Status O) := Γ ×ˢ {Status.withdrawn o}

theorem fst_image_singleton (Γ : Set M) (s : Status O) :
    Prod.fst '' (Γ ×ˢ ({s} : Set (Status O))) = Γ :=
  Set.fst_image_prod Γ (Set.singleton_nonempty s)

theorem notPerformed_conservative (Γ : Set M) :
    Conservative Γ (famNotPerformed (O := O) Γ) Prod.fst := fst_image_singleton Γ _

theorem withdrawn_conservative (Γ : Set M) (o : O) :
    Conservative Γ (famWithdrawn Γ o) Prod.fst := fst_image_singleton Γ _

/-- **Same warranted answers about situations**: every question about situations has the same field
under (i) and (iii) (both are conservative traces of `Γ`; `Cascade.Supply.conservative_iff`). -/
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

/-- **The history question separates (i) from (iii).** -/
theorem history_separates {Γ : Set M} (hΓ : Γ.Nonempty) (o : O) :
    Field (famNotPerformed (O := O) Γ) (Status.said ∘ Prod.snd) ≠
      Field (famWithdrawn Γ o) (Status.said ∘ Prod.snd) := by
  rw [said_notPerformed hΓ, said_withdrawn hΓ o]
  intro h
  have : (none : Option O) ∈ ({some o} : Set (Option O)) := h ▸ rfl
  simp at this

/-- Necessity of nonemptiness: over the empty family the two history fields coincide (both empty). -/
theorem history_needs_nonempty (o : O) :
    Field (famNotPerformed (O := O) (∅ : Set M)) (Status.said ∘ Prod.snd) =
      Field (famWithdrawn (∅ : Set M) o) (Status.said ∘ Prod.snd) := by
  simp [Cascade.Answer.Field, famNotPerformed, famWithdrawn]

/-- Re-admission of a withdrawn outcome: the status becomes standing again. -/
def Status.readmit : Status O → Status O
  | .withdrawn o => .standing o
  | s => s

/-- The condition re-admission imposes, read off the record alone. -/
def admits (out : M → O) : Status O → M → Prop
  | .withdrawn o => fun m => out m = o
  | _ => fun _ => True

/-- The re-admission act on a joint family: it consults the record, never a new observation. -/
def readmitAct (out : M → O) (F : Set (M × Status O)) : Set (M × Status O) :=
  (fun p => (p.1, p.2.readmit)) '' {p | p ∈ F ∧ admits out p.2 p.1}

/-- **Re-admission moves (iii) to the performed case.** -/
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

/-- **One record-only act re-admits every withdrawn outcome** (on the situation trace). -/
theorem readmit_uniform (Γ : Set M) (out : M → O) :
    ∃ act : Set (M × Status O) → Set M,
      ∀ o, act (famWithdrawn Γ o) = restrict Γ (fun m => out m = o) :=
  ⟨fun F => Prod.fst '' readmitAct out F, fun o => by
    show Prod.fst '' readmitAct out (famWithdrawn Γ o) = _
    rw [readmit_withdrawn]; exact fst_image_singleton _ _⟩

/-- **From (i) no record-only act reaches the performed family** unless the test is uninformative
on `Γ`: an act sending the (i) record to the performed family of the actual outcome, for every
situation, exists iff `out` is constant on `Γ`.  Reaching it otherwise needs performance. -/
theorem notPerformed_uniform_iff (Γ : Set M) (out : M → O) :
    (∃ act : Set (M × Status O) → Set M,
        ∀ m ∈ Γ, act (famNotPerformed Γ) = restrict Γ (fun m' => out m' = out m)) ↔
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

/-- The withdrawn record, by contrast, reaches the performed family of the actual outcome for every
situation, with no condition on `out`. -/
theorem withdrawn_uniform (Γ : Set M) (out : M → O) :
    ∃ act : Set (M × Status O) → Set M,
      ∀ m ∈ Γ, act (famWithdrawn Γ (out m)) = restrict Γ (fun m' => out m' = out m) :=
  let ⟨act, h⟩ := readmit_uniform Γ out
  ⟨act, fun m _ => h (out m)⟩

/-- Witness that the informativeness hypothesis bites: a two-outcome test on `Bool`. -/
theorem notPerformed_needs_performance :
    ¬ ∃ act : Set (Bool × Status Bool) → Set Bool,
        ∀ m ∈ (Set.univ : Set Bool),
          act (famNotPerformed Set.univ) = restrict Set.univ (fun m' => id m' = id m) := by
  rw [notPerformed_uniform_iff]
  intro h
  exact absurd (h true trivial false trivial) (by decide)

end A1

/-! ## A2 · A silent detector (restating B3-A10 on the current build) -/

namespace A2

variable {T : Type}

/-- Histories (event sets) compatible with silence of an exact detector of coverage `Cov`:
the detector reports `h ∩ Cov`, and silence means that report is empty. -/
def silentExact (Cov : Set T) : Set (Set T) := {h | h ∩ Cov = ∅}

/-- **Silence settles "nothing occurred in `S`" exactly when `S` is covered** (B3-A10). -/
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

/-- The same, as a determined field of the polar question "nothing in `S`?". -/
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

/-- **(ii) equals (i) on the region `S` iff `S` is outside the coverage**: the silent family and the
unrestricted family have the same `S`-part. -/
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

/-- The same as invariance of every field of every question that reads only `S`. -/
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

end A2

/-! ## A3 · Result present, reading law missing -/

namespace A3

variable {Λ M R A : Type}

/-- The pooled family: a candidate law together with a situation that, under that law, produces the
recorded raw result `r`. -/
def pooled (Γ : Set M) (law : Λ → M → R) (r : R) : Set (Λ × M) := {p | p.2 ∈ Γ ∧ law p.1 p.2 = r}

/-- The family once law `l` is supplied. -/
def supplied (Γ : Set M) (law : Λ → M → R) (r : R) (l : Λ) : Set M :=
  restrict Γ (fun m => law l m = r)

/-- **The pooled field is the union of the supplied fields.**  `Q` may read the law as well as the
situation (as in `missing_not_union`, where the answer is the result read under the law). -/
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

/-- **When every supplied law determines an answer, the pooled family leaves the question open
exactly when two laws' answers differ.** -/
theorem pooled_underdetermined_iff {Γ : Set M} {law : Λ → M → R} {r : R} {Q : Λ × M → A}
    {a : Λ → A} (h : ∀ l, Field.Determined (supplied Γ law r l) (fun m => Q (l, m)) (a l)) :
    Field.Underdetermined (pooled Γ law r) Q ↔ ∃ l l', a l ≠ a l' := by
  rw [Field.underdetermined_iff, pooled_field_of_determined h]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, hne⟩; exact ⟨l, l', hne⟩
  · rintro ⟨l, l', hne⟩; exact ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, hne⟩

/-- **The release's `Cascade.Supply.missing_not_union` is the pooled family of a test whose raw
result carries no constraint (`R = Unit`) and whose answer is the reading law itself.** -/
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

/-- **On the joint carrier, supplying a law is a restriction of the pooled family**: the slice of
the supplied law. -/
theorem supply_is_restriction (Γ : Set M) (law : Λ → M → R) (r : R) (l₀ : Λ) :
    restrict (pooled Γ law r) (fun p => p.1 = l₀) = ({l₀} : Set Λ) ×ˢ supplied Γ law r l₀ := by
  ext ⟨l, m⟩
  constructor
  · rintro ⟨⟨hm, hl⟩, rfl⟩; exact ⟨rfl, hm, hl⟩
  · rintro ⟨hl, hm, hlaw⟩
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact ⟨⟨hm, hlaw⟩, rfl⟩

/-- …and on situations its trace is restricting (`Cascade.Supply.Restricting`). -/
theorem supply_trace_restricting (Γ : Set M) (law : Λ → M → R) (r : R) (l₀ : Λ) :
    Restricting (Prod.snd '' pooled Γ law r) (supplied Γ law r l₀) id := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨(l₀, m), hm, rfl⟩

/-- **Correcting a supplied law is not a restriction**: it reopens, and the determined answer moves
outside the earlier field (cf. `Cascade.Supply.meaning_change_not_restriction`). -/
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

end A3

/-! ## A4 · Demands: mention-some, mention-all, polar; selected reports -/

namespace A4

open Inquiry.Resolution A2

variable {T : Type}

/-- **Mention-some** ("name a place where nothing occurred"): silence resolves it iff the detector
covers something. -/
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

/-- **Mention-all** ("which places had nothing?", answer `hᶜ`): resolved iff `Cov` is everything. -/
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

/-- **Polar** ("did nothing occur anywhere?"): resolved iff `Cov` is everything. -/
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

/-- **Witness**: one covered place of two.  Silence already resolves the mention-some demand, while
the mention-all and the polar demands on the same situations stay open. -/
theorem mentionSome_before_mentionAll :
    silentExact ({true} : Set Bool) ∈ mentionSome (fun (h : Set Bool) t => t ∉ h) ∧
      silentExact ({true} : Set Bool) ∉ partIssue (fun h : Set Bool => hᶜ) ∧
      silentExact ({true} : Set Bool) ∉ polar {h : Set Bool | h = ∅} := by
  have hne : ({true} : Set Bool) ≠ Set.univ := fun h => by
    have hf : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at hf
  exact ⟨(silent_mentionSome_iff _).2 ⟨true, rfl⟩, fun h => hne ((silent_mentionAll_iff _).1 h),
    fun h => hne ((silent_polar_iff _).1 h)⟩

/-- **The reverse, in general**: once the mention-all demand is resolved on a nonempty family, with
settled complete answer `S₀`, the mention-some demand is resolved iff `S₀` is nonempty.  So the
reverse order (mention-all settled, mention-some open) happens exactly when the settled complete
answer is "none". -/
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

/-- **Reverse witness**: a detector covering everything is silent.  "Which places had an
occurrence?" is settled (none), while "name a place that had one" has no answer. -/
theorem reverse_witness :
    silentExact (Set.univ : Set Bool) ∈ partIssue (fun h : Set Bool => {t | t ∈ h}) ∧
      silentExact (Set.univ : Set Bool) ∉ mentionSome (fun (h : Set Bool) t => t ∈ h) := by
  refine ⟨⟨∅, fun h hh => ?_⟩, ?_⟩
  · have he : h = ∅ := (Set.inter_univ h).symm.trans hh
    subst he
    ext t; simp
  · rintro ⟨t, ht⟩
    exact ht ∅ (Set.empty_inter _)

/-! ### Selected versus compatible reports (restating the preparation's `K`, `o` on cases) -/

variable {X Rp : Type}

/-- Learning which report the speaker gave, under a known legal selection rule `o`, restricts at
least as much as learning that the report is compatible. -/
theorem selected_sub_compatible (K : Rp → X → Prop) (o : X → Rp) (legal : ∀ x, K (o x) x)
    (Γ : Set X) (r : Rp) : restrict Γ (fun x => o x = r) ⊆ restrict Γ (K r) := by
  rintro x ⟨hx, rfl⟩
  exact ⟨hx, legal x⟩

/-- …with equality for every report iff, on the family, the selection rule is the whole
compatibility relation. -/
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

/-- **Strict witness**: a speaker who gives the strongest true report.  Learning that `false` was
said determines the case; learning only that `false` is compatible leaves it open. -/
theorem selection_strict :
    (∀ x, weakK (id x) x) ∧
      Field.Determined (restrict (Set.univ : Set Bool) (fun x => id x = false)) id false ∧
      Field.Underdetermined (restrict (Set.univ : Set Bool) (weakK false)) id := by
  refine ⟨fun x => by cases x <;> simp [weakK], ⟨⟨false, trivial, rfl⟩, fun m hm => hm.2⟩,
    ⟨true, ⟨trivial, Or.inl rfl⟩, false, ⟨trivial, Or.inl rfl⟩, by decide⟩⟩

end A4

/-! ## B1 · An answer selects which test is run -/

namespace B1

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

/-- **Definitional**: the outcome's restriction is invariant under correcting the reply. -/
theorem withdrawReply_correct (Γ : Set M) (obs : Test → M → O) (E : Occasion Rep Test O) (a' : Rep) :
    famWithdrawReply Γ obs (E.correct a') = famWithdrawReply Γ obs E := rfl

/-- After correcting the reply, the family is the new reply's content met with the *same* outcome
restriction. -/
theorem correct_outcome_invariant (Γ : Set M) (c : Rep → M → Prop) (obs : Test → M → O)
    (E : Occasion Rep Test O) (a' : Rep) :
    famOcc Γ c obs (E.correct a') = restrict Γ (c a') ∩ famWithdrawReply Γ obs E :=
  famOcc_eq_inter Γ c obs (E.correct a')

/-- Whatever the correction, the family stays inside the outcome's restriction (a restricting
trace in the sense of `Cascade.Supply`), and so does every field. -/
theorem correct_restricting (Γ : Set M) (c : Rep → M → Prop) (obs : Test → M → O)
    (E : Occasion Rep Test O) (a' : Rep) :
    Restricting (famWithdrawReply Γ obs E) (famOcc Γ c obs (E.correct a')) id := by
  rintro _ ⟨m, hm, rfl⟩
  rw [correct_outcome_invariant] at hm
  exact hm.2

/-- Two tests each reading one coordinate. -/
def coordObs (t : Bool) (m : Bool × Bool) : Bool := if t then m.1 else m.2

/-- **The corrected occasion is not the occasion the corrected reply would have produced.**  The
reply `true` selected the test of the first coordinate; after correcting it to `false`, the second
coordinate is still open, though the plan for `false` would have settled it, whatever its outcome. -/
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

/-- With a reply-independent law the interpretive model is the plain one, and correction invariance
holds. -/
theorem famOccI_of_const (Γ : Set M) (c : Rep → M → Prop) (obsI : Rep → Test → M → O)
    (obs : Test → M → O) (h : ∀ a, obsI a = obs) (E : Occasion Rep Test O) :
    famOccI Γ c obsI E = famOcc Γ c obs E := by
  simp only [famOccI, famOcc, h]
  rfl

/-- **Witness where the correction reaches the result**: the reply says whether the gauge reads
inverted.  With no reply content (`c` trivial), correcting the reply moves the determined answer
from `true` to `false`; the act reopens. -/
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

end B1

/-! ## B2 · The alternative test's evidence is counterfactual (A09's destructive triple) -/

namespace B2

/-- Test 0 reads `a`; test 1 reads `b`; test 2 reads `c`. -/
def dObs : Fin 3 → Bool × Bool × Bool → Bool
  | 0, m => m.1
  | 1, m => m.2.1
  | 2, m => m.2.2

/-- Test 1 destroys `c`; test 2 destroys `b`. -/
def dStep : Fin 3 → Bool × Bool × Bool → Bool × Bool × Bool
  | 0, m => m
  | 1, m => (m.1, m.2.1, false)
  | 2, m => (m.1, false, m.2.2)

/-- The target: `b` if `a` else `c`. -/
def dQ (m : Bool × Bool × Bool) : Bool := if m.1 then m.2.1 else m.2.2

/-- Non-destructive tests: no test changes the unit. -/
def ndStep : Fin 3 → Bool × Bool × Bool → Bool × Bool × Bool := fun _ m => m

/-- Adaptive strategies (A09). -/
inductive Strategy (E O : Type) where
  | stop : Strategy E O
  | run : E → (O → Strategy E O) → Strategy E O

/-- The transcript of a strategy on a unit that each test may change. -/
def transcript {M E O : Type} (step : E → M → M) (obs : E → M → O) : Strategy E O → M → List O
  | .stop, _ => []
  | .run e k, m => obs e m :: transcript step obs (k (obs e m)) (step e m)

/-- Before anything is run, the alternative test settles the target on the cell `a = false`. -/
theorem alt_before_resolves : Resolves {m | m.1 = false} (dObs 2) dQ := by
  rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ ha' h
  simp only [Set.mem_ofPred_eq] at ha ha'
  subst ha ha'
  simpa [dQ, dObs] using h

/-- After test 1 the alternative reads `false`, whatever it would have read before. -/
theorem alt_after_constant (m : Bool × Bool × Bool) : dObs 2 (dStep 1 m) = false := rfl

/-- **The post-test alternative readout does not determine what the alternative would have read.** -/
theorem alt_after_not_original : ¬ Resolves Set.univ (fun m => dObs 2 (dStep 1 m)) (dObs 2) := by
  intro h
  have := h (false, false, true) trivial (false, false, false) trivial rfl
  simp [dObs] at this

/-- **No repair by re-running**: once test 1 has been performed (prompted by the reply `a = true`),
if the reply is corrected to `a = false`, no strategy whatever, run afterwards, settles the target on
the corrected cell — together with test 1's own reading. -/
theorem no_repair_after_selected (σ : Strategy (Fin 3) Bool) :
    ¬ Resolves {m | m.1 = false}
      (fun m => (dObs 1 m, transcript dStep dObs σ (dStep 1 m))) dQ := by
  intro h
  have := h (false, false, true) rfl (false, false, false) rfl rfl
  simp [dQ] at this

/-- Destructive tests do not commute. -/
theorem destructive_order_matters :
    transcript dStep dObs (.run 1 fun _ => .run 2 fun _ => .stop) (false, true, true) ≠
      (transcript dStep dObs (.run 2 fun _ => .run 1 fun _ => .stop) (false, true, true)).reverse := by
  decide

/-- **When the performed test does not disturb the alternative's reading, re-running repairs**:
the alternative read afterwards settles whatever it settled before. -/
theorem rerun_repairs_of_commute {M E O A : Type} (Γ : Set M) (step : E → M → M) (obs : E → M → O)
    (e e' : E) (q : M → A) (hc : ∀ m, obs e' (step e m) = obs e' m) (h : Resolves Γ (obs e') q) :
    Resolves Γ (fun m => obs e' (step e m)) q := by
  intro m hm m' hm' he
  simp only [hc] at he
  exact h m hm m' hm' he

/-- Non-destructive tests commute: the order of two readings only permutes the transcript. -/
theorem nd_order_irrelevant (e e' : Fin 3) (m : Bool × Bool × Bool) :
    transcript ndStep dObs (.run e fun _ => .run e' fun _ => .stop) m =
      (transcript ndStep dObs (.run e' fun _ => .run e fun _ => .stop) m).reverse := rfl

/-- **Non-destructive repair**: after test 1, re-running test 2 settles the target on the corrected
cell. -/
theorem nd_repair :
    Resolves {m | m.1 = false}
      (fun m => (dObs 1 m, transcript ndStep dObs (.run 2 fun _ => .stop) (ndStep 1 m))) dQ := by
  rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ ha' h
  simp only [Set.mem_ofPred_eq] at ha ha'
  subst ha ha'
  simp only [transcript, ndStep, dObs, Prod.mk.injEq, List.cons.injEq, and_true] at h
  simp [dQ, h.2]

end B2

end B007.Missing
