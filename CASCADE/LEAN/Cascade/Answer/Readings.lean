import Cascade.Answer.Field
import Cascade.Verdict

/-!
# Cascade.Answer.Readings — answer fields under readings of an open parameter

A **reading space** `Space X Sig A` describes a family whose admissibility and answers depend on
how an open parameter — a domain slot whose meaning a contract bounds but does not fix — is read
at each member:

* `base x` — the **stratum**: the members on which a reading is judged (for joint questions, the
  members some reading of the slots admits, `Form.Joint.JInput.Potential`);
* `within x σ` — the reading `σ` lies within the slot's contract at `x`;
* `cons x σ` — the constraints that read the slot hold at `x` under `σ`;
* `ans x σ` — the answer at `x` under `σ`.

Three kinds of reading are kept apart:

* a **completion-relative reading** (`Relative M`) chooses, for every member of the stratum, a
  reading within that member's contract; different members may be read differently;
* a **family-fixed reading** (`Fixed σ`) uses one value at every member;
* a reading **uniform through an observation** `π` (`Factors π M`) depends on a member only through
  what `π` shows of it — the shape of one rule (one formula) evaluated member by member, which can
  take different values at different members.

Faithfulness is judged on the stratum, never on the members a reading itself admits:
`selfFaithful_unsound` shows that the circular test certifies a false field.

## The exact criterion

`invariant_iff`: all completion-relative readings give one answer field iff every answer that some
reading realizes at some member of the stratum (`Possible`) is **forced** at some member — every
reading within the contract there satisfies the constraints and gives that answer (`Forced`).  The
common field is then the set of possible answers (`field_eq_possible`).  An answer that is possible
but not forced is in the field of one relative reading and not in that of another (`contested`).
Both sides are computed member by member — which answers some reading realizes at a member, which
answers are forced at a member — and then pooled over the stratum; the criterion compares the two
pools, so an answer possible at one member may be forced only at another (`invariant_not_pointwise`).

If at some member of the stratum no reading lies within the contract, there is no relative reading
at all: invariance then holds vacuously, and so does every `Forced a`.  An adequacy standard built
on invariance must therefore also ask that some reading — in Cascade, the supplied one — be
relative (`Form.Joint.JInput.SuppliedRelative`).  A verdict shared by every relative reading is
invariance (`invariant_of_verdicts`), since a polar verdict determines its field
(`field_eq_of_verdict_eq`).

## Inclusions and separations

* `pointwise_forced`: the pointwise fragment satisfies the criterion; `invariant_not_pointwise`:
  the converse fails.
* `invariant_fixedInvariant`: completion-relative invariance implies family-fixed invariance;
  `fixedInvariant_not_invariant`: the converse fails; `fixed_may_not_exist`: a contract may admit no
  family-fixed reading at all.
* `invariant_uniformInvariant`: completion-relative invariance implies invariance over the readings
  uniform through any observation; `fixed_factors`: family-fixed readings are uniform;
  `uniform_not_fixed`: a reading uniform through an observation that forgets part of each member,
  taking both values, where no family-fixed reading exists (`Factors id` alone would say nothing:
  every reading factors through the identity);
  `uniformInvariant_not_invariant`: every uniform reading gives one field while a non-uniform
  relative reading does not — refusing under the completion-relative standard is then conservative,
  not a proof that no uniform rule could answer.
* `exEmpty`, `exShift_differ`: an empty family under one faithful reading and a nonempty one under
  another; two nonempty families with different possible answers.

For polar answers, `verdict` classifies a field; under invariance every relative reading has the
verdict of the possible answers (`verdict_of_invariant`), and the three cases — no admissible
member, determined, underdetermined — are the same under every reading
(`verdict_noAdmissible_iff`, `verdict_determined_iff`).
-/

namespace Cascade.Answer.Readings
open Cascade

structure Space (X Sig A : Type) where
  base : X → Prop
  within : X → Sig → Prop
  cons : X → Sig → Prop
  ans : X → Sig → A

namespace Space
variable {X Sig A : Type} (S : Space X Sig A)

/-- The family under a (possibly member-dependent) reading `M`. -/
def family (M : X → Sig) : Set X := {x | S.base x ∧ S.cons x (M x)}

/-- Its answer field. -/
def field (M : X → Sig) : Set A := Cascade.Answer.Field (S.family M) (fun x => S.ans x (M x))

theorem field_mem_iff {M : X → Sig} {a : A} :
    a ∈ S.field M ↔ ∃ x, S.base x ∧ S.cons x (M x) ∧ S.ans x (M x) = a := by
  simp only [field, Cascade.Answer.Field.mem_iff, family]
  constructor
  · rintro ⟨x, ⟨hb, hc⟩, he⟩; exact ⟨x, hb, hc, he⟩
  · rintro ⟨x, hb, hc, he⟩; exact ⟨x, ⟨hb, hc⟩, he⟩

/-- A completion-relative reading: within the contract at every base member. -/
def Relative (M : X → Sig) : Prop := ∀ x, S.base x → S.within x (M x)

/-- A family-fixed reading: one value, within the contract at every base member. -/
def Fixed (σ : Sig) : Prop := ∀ x, S.base x → S.within x σ

/-- All completion-relative readings give one answer field. -/
def Invariant : Prop := ∀ M M', S.Relative M → S.Relative M' → S.field M = S.field M'

/-- All family-fixed readings give one answer field. -/
def FixedInvariant : Prop :=
  ∀ σ σ', S.Fixed σ → S.Fixed σ' → S.field (fun _ => σ) = S.field (fun _ => σ')

/-- `a` is realized by some reading within the contract at some base member. -/
def Possible (a : A) : Prop := ∃ x, S.base x ∧ ∃ σ, S.within x σ ∧ S.cons x σ ∧ S.ans x σ = a

/-- `a` is forced at some base member: every reading within the contract there satisfies the slot
constraints and gives `a`. -/
def Forced (a : A) : Prop := ∃ x, S.base x ∧ ∀ σ, S.within x σ → S.cons x σ ∧ S.ans x σ = a

variable {S}

theorem fixed_relative {σ : Sig} (h : S.Fixed σ) : S.Relative (fun _ => σ) := h

theorem possible_of_mem {M : X → Sig} (hM : S.Relative M) {a : A} (h : a ∈ S.field M) :
    S.Possible a := by
  obtain ⟨x, hb, hc, he⟩ := S.field_mem_iff.mp h
  exact ⟨x, hb, M x, hM x hb, hc, he⟩

theorem mem_of_forced {M : X → Sig} (hM : S.Relative M) {a : A} (h : S.Forced a) :
    a ∈ S.field M := by
  obtain ⟨x, hb, hf⟩ := h
  obtain ⟨hc, he⟩ := hf (M x) (hM x hb)
  exact S.field_mem_iff.mpr ⟨x, hb, hc, he⟩

open Classical in
/-- **A contested answer.**  If `a` is possible but not forced, one relative reading realizes it
and another excludes it. -/
theorem contested {a : A} (hp : S.Possible a) (hf : ¬ S.Forced a) :
    ∃ M M', S.Relative M ∧ S.Relative M' ∧ a ∈ S.field M ∧ a ∉ S.field M' := by
  obtain ⟨x0, hb0, σ0, hw0, hc0, he0⟩ := hp
  have hbad : ∀ x, S.base x → ∃ σ, S.within x σ ∧ ¬ (S.cons x σ ∧ S.ans x σ = a) := by
    intro x hb
    by_contra hn
    push Not at hn
    exact hf ⟨x, hb, hn⟩
  let M' : X → Sig := fun x => if hb : S.base x then Classical.choose (hbad x hb) else σ0
  let M : X → Sig := fun x => if x = x0 then σ0 else M' x
  have hM' : S.Relative M' := by
    intro x hb
    simp only [M', dif_pos hb]
    exact (Classical.choose_spec (hbad x hb)).1
  refine ⟨M, M', ?_, hM', ?_, ?_⟩
  · intro x hb
    by_cases hx : x = x0
    · subst hx; simp only [M, if_pos rfl]; exact hw0
    · simp only [M, if_neg hx]; exact hM' x hb
  · exact S.field_mem_iff.mpr ⟨x0, hb0, by simp only [M, if_pos rfl]; exact hc0,
      by simp only [M, if_pos rfl]; exact he0⟩
  · intro h
    obtain ⟨x, hb, hc, he⟩ := S.field_mem_iff.mp h
    have hs := (Classical.choose_spec (hbad x hb)).2
    simp only [M', dif_pos hb] at hc he
    exact hs ⟨hc, he⟩

/-- **The exact criterion of completion-relative invariance.** -/
theorem invariant_iff : S.Invariant ↔ ∀ a, S.Possible a → S.Forced a := by
  constructor
  · intro hi a hp
    by_contra hf
    obtain ⟨M, M', hM, hM', h1, h2⟩ := contested hp hf
    exact h2 (hi M M' hM hM' ▸ h1)
  · intro h M M' hM hM'
    ext a
    exact ⟨fun ha => mem_of_forced hM' (h a (possible_of_mem hM ha)),
      fun ha => mem_of_forced hM (h a (possible_of_mem hM' ha))⟩

/-- Under invariance the common field is the set of possible answers. -/
theorem field_eq_possible (hi : S.Invariant) {M : X → Sig} (hM : S.Relative M) :
    S.field M = {a | S.Possible a} := by
  ext a
  exact ⟨fun ha => possible_of_mem hM ha, fun ha => mem_of_forced hM (invariant_iff.mp hi a ha)⟩

/-! ## The pointwise fragment -/

/-- Any two contract-compatible readings agree, at every base member, on the slot constraints and,
where they hold, on the answer. -/
def Pointwise (S : Space X Sig A) : Prop :=
  ∀ x, S.base x → ∀ σ σ', S.within x σ → S.within x σ' →
    (S.cons x σ ↔ S.cons x σ') ∧ (S.cons x σ → S.ans x σ = S.ans x σ')

/-- **The pointwise fragment satisfies the exact criterion.** -/
theorem pointwise_forced (hp : S.Pointwise) : ∀ a, S.Possible a → S.Forced a := by
  rintro a ⟨x, hb, σ, hw, hc, he⟩
  refine ⟨x, hb, fun σ' hw' => ?_⟩
  obtain ⟨h1, h2⟩ := hp x hb σ σ' hw hw'
  exact ⟨h1.mp hc, (h2 hc).symm.trans he⟩

theorem pointwise_invariant (hp : S.Pointwise) : S.Invariant :=
  invariant_iff.mpr (pointwise_forced hp)

/-! ## Family-fixed readings -/

theorem invariant_fixedInvariant (h : S.Invariant) : S.FixedInvariant :=
  fun σ σ' hσ hσ' => h _ _ (fixed_relative hσ) (fixed_relative hσ')

/-! ## Uniform readings through an observation -/

/-- `M` depends on a member only through the observation `π`. -/
def Factors {Y : Type} (π : X → Y) (M : X → Sig) : Prop := ∃ g : Y → Sig, ∀ x, M x = g (π x)

/-- All relative readings that are uniform through `π` give one answer field. -/
def UniformInvariant {Y : Type} (S : Space X Sig A) (π : X → Y) : Prop :=
  ∀ M M', S.Relative M → S.Relative M' → Factors π M → Factors π M' → S.field M = S.field M'

/-- Relative invariance implies uniform invariance, for every observation. -/
theorem invariant_uniformInvariant {Y : Type} (π : X → Y) (h : S.Invariant) :
    S.UniformInvariant π :=
  fun M M' hM hM' _ _ => h M M' hM hM'

/-- A family-fixed reading is uniform through every observation. -/
theorem fixed_factors {Y : Type} (π : X → Y) (σ : Sig) : Factors π (fun _ : X => σ) :=
  ⟨fun _ => σ, fun _ => rfl⟩

/-! ## Self-filtering faithfulness -/

/-- Faithful only on the members the reading itself admits (circular). -/
def SelfFaithful (S : Space X Sig A) (M : X → Sig) : Prop := ∀ x ∈ S.family M, S.within x (M x)

/-! ## Polar verdicts of fields -/

open Classical in
/-- The verdict of a field of polar answers. -/
noncomputable def verdict (S : Space X Sig Ans) (M : X → Sig) : Verdict :=
  Verdict.ofPoss ⟨decide (.yes ∈ S.field M), decide (.no ∈ S.field M),
    decide (.inapplicable ∈ S.field M)⟩

open Classical in
/-- The verdict of the possible answers. -/
noncomputable def possibleVerdict (S : Space X Sig Ans) : Verdict :=
  Verdict.ofPoss ⟨decide (S.Possible .yes), decide (S.Possible .no), decide (S.Possible .inapplicable)⟩

theorem verdict_congr {S : Space X Sig Ans} {M M' : X → Sig} (h : S.field M = S.field M') :
    S.verdict M = S.verdict M' := by
  unfold verdict; rw [h]

/-- **A polar verdict determines its field**: `Verdict.ofPoss` forgets nothing. -/
theorem field_eq_of_verdict_eq {S : Space X Sig Ans} {M M' : X → Sig}
    (h : S.verdict M = S.verdict M') : S.field M = S.field M' := by
  have hinj : ∀ p q : Poss, Verdict.ofPoss p = Verdict.ofPoss q → p = q := by
    rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      (revert h; decide)
  unfold verdict at h
  have hp := hinj _ _ h
  simp only [Poss.mk.injEq, decide_eq_decide] at hp
  obtain ⟨hy, hn, hi⟩ := hp
  ext a
  cases a
  · exact hy
  · exact hn
  · exact hi

/-- **A verdict shared by every relative reading is invariance.** -/
theorem invariant_of_verdicts {S : Space X Sig Ans} {v : Verdict}
    (h : ∀ M, S.Relative M → S.verdict M = v) : S.Invariant :=
  fun M M' hM hM' => field_eq_of_verdict_eq ((h M hM).trans (h M' hM').symm)

/-- **Under invariance every relative reading has the verdict of the possible answers.** -/
theorem verdict_of_invariant {S : Space X Sig Ans} (hi : S.Invariant) {M : X → Sig}
    (hM : S.Relative M) : S.verdict M = S.possibleVerdict := by
  unfold verdict possibleVerdict
  rw [field_eq_possible hi hM]
  rfl

/-- No admissible member, in terms of the verdict. -/
theorem verdict_noAdmissible_iff {S : Space X Sig Ans} {M : X → Sig} :
    S.verdict M = .noAdmissible ↔ S.family M = ∅ := by
  unfold verdict
  rw [Verdict.ofPoss_noAdmissible_iff]
  simp only [decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have : S.ans x (M x) ∈ S.field M := S.field_mem_iff.mpr ⟨x, hx.1, hx.2, rfl⟩
    cases e : S.ans x (M x) <;> rw [e] at this
    · exact h1 this
    · exact h2 this
    · exact h3 this
  · intro he
    have hn : ∀ a, a ∉ S.field M := by
      intro a ha
      obtain ⟨x, hb, hc, -⟩ := S.field_mem_iff.mp ha
      have : x ∈ S.family M := ⟨hb, hc⟩
      rw [he] at this; exact this
    exact ⟨hn _, hn _, hn _⟩

/-- Determined, in terms of the verdict. -/
theorem verdict_determined_iff {S : Space X Sig Ans} {M : X → Sig} {a : Ans} :
    S.verdict M = .determined a ↔ S.field M = {a} := by
  unfold verdict
  rw [Verdict.ofPoss_determined_iff, Ans.forall_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext b
    simp only [Set.mem_singleton_iff]
    cases b
    · simpa [Poss.has] using h1
    · simpa [Poss.has] using h2
    · simpa [Poss.has] using h3
  · intro h
    simp [Poss.has, h]

/-! ## Spaces that agree on their stratum -/

/-- Two spaces **agree on their stratum**: the same members, and at every member the same contract
condition, the same constraints and the same answers.  What they do off the stratum is never
consulted. -/
structure AgreeOn (S T : Space X Sig A) : Prop where
  base : ∀ x, S.base x ↔ T.base x
  within : ∀ x, S.base x → ∀ σ, S.within x σ ↔ T.within x σ
  cons : ∀ x, S.base x → ∀ σ, S.cons x σ ↔ T.cons x σ
  ans : ∀ x, S.base x → ∀ σ, S.ans x σ = T.ans x σ

namespace AgreeOn
variable {S T : Space X Sig A}

theorem relative_iff (h : S.AgreeOn T) (M : X → Sig) : S.Relative M ↔ T.Relative M :=
  ⟨fun hM x hx => (h.within x ((h.base x).mpr hx) (M x)).mp (hM x ((h.base x).mpr hx)),
   fun hM x hx => (h.within x hx (M x)).mpr (hM x ((h.base x).mp hx))⟩

theorem field_eq (h : S.AgreeOn T) (M : X → Sig) : S.field M = T.field M := by
  ext a
  rw [field_mem_iff, field_mem_iff]
  constructor
  · rintro ⟨x, hb, hc, he⟩
    exact ⟨x, (h.base x).mp hb, (h.cons x hb _).mp hc, (h.ans x hb _).symm.trans he⟩
  · rintro ⟨x, hb, hc, he⟩
    have hb' := (h.base x).mpr hb
    exact ⟨x, hb', (h.cons x hb' _).mpr hc, (h.ans x hb' _).trans he⟩

theorem invariant_iff (h : S.AgreeOn T) : S.Invariant ↔ T.Invariant :=
  ⟨fun hi M M' hM hM' => by
      rw [← h.field_eq, ← h.field_eq]; exact hi M M' ((h.relative_iff M).mpr hM) ((h.relative_iff M').mpr hM'),
   fun hi M M' hM hM' => by
      rw [h.field_eq, h.field_eq]; exact hi M M' ((h.relative_iff M).mp hM) ((h.relative_iff M').mp hM')⟩

theorem verdict_eq {S T : Space X Sig Ans} (h : S.AgreeOn T) (M : X → Sig) : S.verdict M = T.verdict M := by
  unfold verdict; rw [h.field_eq]

end AgreeOn

end Space

/-! ## Examples and separations -/

open Space

/-- Two members (`true` = the valve is open), one Boolean reading, an open contract; the slot
constraint: the slot holds exactly where the valve is open; every answer is `()`. -/
def exDiffer : Space Bool Bool Unit where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun x σ => (σ = true ↔ x = true)
  ans := fun _ _ => ()

/-- **Family-fixed readings agree where completion-relative readings do not**: every rigid reading
admits one member and answers `()`, while a member-dependent reading empties the family. -/
theorem fixedInvariant_not_invariant : exDiffer.FixedInvariant ∧ ¬ exDiffer.Invariant := by
  refine ⟨fun σ σ' _ _ => ?_, fun h => ?_⟩
  · have hτ : ∀ τ : Bool, exDiffer.field (fun _ => τ) = {()} := by
      intro τ
      ext u
      rw [Set.mem_singleton_iff, field_mem_iff]
      exact ⟨fun _ => Subsingleton.elim _ _,
        fun _ => ⟨τ, trivial, by cases τ <;> simp [exDiffer], Subsingleton.elim _ _⟩⟩
    rw [hτ σ, hτ σ']
  · rw [invariant_iff] at h
    obtain ⟨x, -, hf⟩ := h () ⟨true, trivial, true, trivial, by simp [exDiffer], rfl⟩
    have := (hf (!x) trivial).1
    cases x <;> simp [exDiffer] at this

/-- **An empty family under one faithful reading, a nonempty one under another** (same space). -/
theorem exEmpty :
    exDiffer.Relative (fun x => !x) ∧ exDiffer.family (fun x => !x) = ∅ ∧
      exDiffer.Relative (fun _ => true) ∧ (exDiffer.family (fun _ => true)).Nonempty := by
  refine ⟨fun _ _ => trivial, ?_, fun _ _ => trivial, ⟨true, trivial, by simp [exDiffer]⟩⟩
  ext x; cases x <;> simp [family, exDiffer]

/-- The contract fixes the reading to the member itself. -/
def exFixed : Space Bool Bool Unit where
  base := fun _ => True
  within := fun x σ => σ = x
  cons := fun _ _ => True
  ans := fun _ _ => ()

/-- **FF needs an existence condition.** -/
theorem fixed_may_not_exist : exFixed.Relative id ∧ ∀ σ, ¬ exFixed.Fixed σ := by
  refine ⟨fun _ _ => rfl, fun σ h => ?_⟩
  have h1 := h true trivial
  have h2 := h false trivial
  simp only [exFixed] at h1 h2
  rw [h1] at h2; cases h2

/-- Members are pairs; the observation shows only the first coordinate, and the contract ties the
slot to it. -/
def exObs : Space (Bool × Bool) Bool Unit where
  base := fun _ => True
  within := fun x σ => σ = x.1
  cons := fun _ _ => True
  ans := fun _ _ => ()

/-- **One rule, varying value**: the only faithful reading of `exObs` is uniform through an
observation that forgets the second coordinate (so is not injective), takes both values, and is not
a family-fixed reading — none exists. -/
theorem uniform_not_fixed : ¬ Function.Injective (Prod.fst : Bool × Bool → Bool) ∧
    Factors Prod.fst (Prod.fst : Bool × Bool → Bool) ∧ exObs.Relative Prod.fst ∧
    (∀ M, exObs.Relative M → M = Prod.fst) ∧ (∀ σ, ¬ exObs.Fixed σ) := by
  refine ⟨fun h => ?_, ⟨id, fun _ => rfl⟩, fun _ _ => rfl,
    fun M hM => funext fun x => hM x trivial, fun σ h => ?_⟩
  · have : ((true, false) : Bool × Bool) = (true, true) := h rfl
    cases this
  · have h1 : σ = false := h (false, false) trivial
    have h2 : σ = true := h (true, true) trivial
    rw [h1] at h2; cases h2

/-- Members carry an observable part and a hidden part (what a rule can and cannot read); the slot
constraint ties the slot to the hidden part. -/
def exHidden : Space (Bool × Bool) Bool Unit where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun x σ => (σ = true ↔ x.2 = true)
  ans := fun _ _ => ()

/-- **Uniform readings agree; a non-uniform relative reading does not.**  A refusal under the
completion-relative standard is then conservative, not a semantic impossibility for readings that
see only the observable part. -/
theorem uniformInvariant_not_invariant :
    exHidden.UniformInvariant Prod.fst ∧ ¬ exHidden.Invariant := by
  refine ⟨fun M M' _ _ hM hM' => ?_, fun h => ?_⟩
  · have hu : ∀ N : Bool × Bool → Bool, Factors Prod.fst N → exHidden.field N = {()} := by
      rintro N ⟨g, hg⟩
      ext u
      rw [Set.mem_singleton_iff, field_mem_iff]
      refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨(true, g true), trivial, ?_,
        Subsingleton.elim _ _⟩⟩
      show (N (true, g true) = true ↔ g true = true)
      rw [hg]
    rw [hu M hM, hu M' hM']
  · rw [invariant_iff] at h
    obtain ⟨x, -, hf⟩ := h () ⟨(true, true), trivial, true, trivial, by simp [exHidden], rfl⟩
    have := (hf (!x.2) trivial).1
    cases h2 : x.2 <;> simp [exHidden, h2] at this

/-- Three members: `0` and `1` force their answers, `2` is admitted only when the slot holds. -/
def exThree : Space (Fin 3) Bool Ans where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun x σ => x ≠ 2 ∨ σ = true
  ans := fun x _ => if x = 1 then .no else .yes

/-- **Invariant, not pointwise**: the open member realizes only answers forced elsewhere. -/
theorem invariant_not_pointwise : exThree.Invariant ∧ ¬ exThree.Pointwise := by
  refine ⟨invariant_iff.mpr ?_, fun h => ?_⟩
  · rintro a ⟨x, -, σ, -, -, he⟩
    by_cases hx : x = 1
    · subst hx
      refine ⟨1, trivial, fun σ' _ => ⟨Or.inl (by decide), ?_⟩⟩
      simpa [exThree] using he
    · refine ⟨0, trivial, fun σ' _ => ⟨Or.inl (by decide), ?_⟩⟩
      simp only [exThree, if_neg hx] at he
      simp [exThree, ← he]
  · have := (h 2 trivial true false trivial trivial).1
    simp [exThree] at this

/-- Two members; the slot constraint requires the slot; the answer is the member. -/
def exShift : Space Bool Bool Bool where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun _ σ => σ = true
  ans := fun x _ => x

/-- **Two nonempty families with different possible-answer sets.** -/
theorem exShift_differ :
    exShift.field (fun x => x) = {true} ∧ exShift.field (fun x => !x) = {false} := by
  constructor
  · ext a; rw [field_mem_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, -, hx, rfl⟩; exact hx
    · rintro rfl; exact ⟨true, trivial, rfl, rfl⟩
  · ext a; rw [field_mem_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, -, hx, rfl⟩; simpa [exShift] using hx
    · rintro rfl; exact ⟨false, trivial, rfl, rfl⟩

/-- The contract fixes the slot `true`; the slot constraint requires it; the answer is the member. -/
def exSelf : Space Bool Bool Bool where
  base := fun _ => True
  within := fun _ σ => σ = true
  cons := fun _ σ => σ = true
  ans := fun x _ => x

/-- **Circular admission is unsound**: a reading unfaithful at `false` excludes `false` itself,
passes the circular test and answers `{true}`; every relative reading answers `{true, false}`. -/
theorem selfFaithful_unsound :
    ∃ M, exSelf.SelfFaithful M ∧ ¬ exSelf.Relative M ∧
      ∀ M', exSelf.Relative M' → exSelf.field M ≠ exSelf.field M' := by
  refine ⟨fun x => x, fun x hx => hx.2, fun h => by simpa [exSelf] using h false trivial,
    fun M' hM' e => ?_⟩
  have hf : false ∈ exSelf.field M' := exSelf.field_mem_iff.mpr ⟨false, trivial, hM' false trivial, rfl⟩
  rw [← e] at hf
  obtain ⟨x, -, hx, he⟩ := exSelf.field_mem_iff.mp hf
  simp only [exSelf] at hx he
  rw [hx] at he; cases he

end Cascade.Answer.Readings
