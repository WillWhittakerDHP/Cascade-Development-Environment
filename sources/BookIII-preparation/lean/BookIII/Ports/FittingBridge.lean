import Cascade.Family.Fitting

/-!
# Cascade.Port.Fitting — the Cascade 3.0.0 Part IX update shape, restated over declared families

Checked against the Book III project (second assembly + Mathlib).  No `sorry`, no new axiom.

Cascade 3.0.0 Part IX (`Cascade.ChangePreservation`) has, for a change `U : X → X`, a record
`ρ : X → C` and a map `V : C → C` with `ρ ∘ U = V ∘ ρ`:

* `hasAnswerKey_updatedDescription` — the record after the change is `V` of the record before;
* `answer_after_update` — for `Q = q ∘ ρ`, `q ∘ V ∘ ρ = Q ∘ U`.

Here the same shape is stated natively for a family `Γ : Set M` and a transition contract
`next : M → Set M` (`Cascade.Family.expand Γ next`), and proved from
`Cascade.Family.Fitting.future_field` and `present_preserved`:

* `future_record_field_sub`       — a contract the record tracks gives `future field ⊆ V '' present field`;
* `future_record_field_eq`        — equality when no present completion is blocked;
* `future_answer_field_eq`        — the `answer_after_update` form;
* `future_field_eq_image_of_present_on_pairs` — both sides read on the expanded family;
* `update_contract_field`         — the functional case `next m = {U m}` (Part IX verbatim);
* `nonempty_premise_needed`       — a blocked completion makes the inclusion strict;
* `tracking_premise_needed`       — without tracking, no map of records gives the future field;
* `afterOn_of_tracksOn_of_detOn_changed` — Part IX's three-way separation and its one implication,
  with `tracks_and_present_not_after` and `after_without_tracks` as the native counterexamples.
-/

namespace Cascade.Port.Fitting
open Cascade Cascade.Answer Cascade.Family Cascade.Family.Fitting

variable {M C A : Type}

/-- The record **tracks the contract** on `Γ` through `V`: every permitted successor of a
present completion has record `V` of the present record.  For `next m = {U m}` this is the
restriction to `Γ` of Part IX's `Function.Semiconj ρ U V`. -/
def TracksContract (Γ : Set M) (next : M → Set M) (ρ : M → C) (V : C → C) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ next m, ρ m' = V (ρ m)

/-- Book III §3's **step law** for one operation (`∀ u w, Ev u w → q w = g (q u)`, the
hypothesis `hg` of `Cascade.History.value_of_visit` at a fixed operation) is exactly a tracked
contract for the contract "the typed steps of that operation", on every family.  So the three
vocabularies name one premise: 3.0.0 `Function.Semiconj ρ U V` (functional), Book III's step
law (relational), and `TracksContract` over a declared family. -/
theorem tracksContract_of_stepLaw (Γ : Set M) (Ev : M → M → Prop) (q : M → C) (g : C → C)
    (hg : ∀ u w, Ev u w → q w = g (q u)) : TracksContract Γ (fun u => {w | Ev u w}) q g :=
  fun u _ w hw => hg u w hw

/-- A tracked contract: the future record field is inside the `V`-image of the present record
field.  No totality premise.  From `future_field`. -/
theorem future_record_field_sub (Γ : Set M) (next : M → Set M) (ρ : M → C) (V : C → C)
    (hT : TracksContract Γ next ρ V) :
    Field (expand Γ next) (ρ ∘ Prod.snd) ⊆ V '' Field Γ ρ := by
  intro c hc
  obtain ⟨m, hm, m', hm', rfl⟩ := (future_field Γ next ρ c).mp hc
  exact ⟨ρ m, ⟨m, hm, rfl⟩, (hT m hm m' hm').symm⟩

/-- **Part IX update shape, native.**  A tracked contract with no blocked present completion:
the future record field *is* the `V`-image of the present record field.  From `future_field`. -/
theorem future_record_field_eq (Γ : Set M) (next : M → Set M) (ρ : M → C) (V : C → C)
    (hT : TracksContract Γ next ρ V) (hne : ∀ m ∈ Γ, (next m).Nonempty) :
    Field (expand Γ next) (ρ ∘ Prod.snd) = V '' Field Γ ρ := by
  refine Set.Subset.antisymm (future_record_field_sub Γ next ρ V hT) ?_
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  obtain ⟨m', hm'⟩ := hne m hm
  exact (future_field Γ next ρ _).mpr ⟨m, hm, m', hm', hT m hm m' hm'⟩

/-- The `answer_after_update` form: a question answered from the record (`Q = q ∘ ρ`) has
future field the `(q ∘ V)`-image of the present record field. -/
theorem future_answer_field_eq (Γ : Set M) (next : M → Set M) (ρ : M → C) (V : C → C)
    (q : C → A) (hT : TracksContract Γ next ρ V) (hne : ∀ m ∈ Γ, (next m).Nonempty) :
    Field (expand Γ next) ((q ∘ ρ) ∘ Prod.snd) = (q ∘ V) '' Field Γ ρ := by
  ext a
  rw [future_field]
  constructor
  · rintro ⟨m, hm, m', hm', rfl⟩
    exact ⟨ρ m, ⟨m, hm, rfl⟩, by simp [Function.comp, hT m hm m' hm']⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨m', hm'⟩ := hne m hm
    exact ⟨m, hm, m', hm', by simp [Function.comp, hT m hm m' hm']⟩

/-- Both fields read on the one expanded family of (present, next) pairs: the field of the next
record is the `V`-image of the field of the present record.  Uses `present_preserved` to move
the present field onto the pairs; this is where the totality premise is consumed twice. -/
theorem future_field_eq_image_of_present_on_pairs (Γ : Set M) (next : M → Set M) (ρ : M → C)
    (V : C → C) (hT : TracksContract Γ next ρ V) (hne : ∀ m ∈ Γ, (next m).Nonempty) :
    Field (expand Γ next) (ρ ∘ Prod.snd) = V '' Field (expand Γ next) (ρ ∘ Prod.fst) := by
  rw [present_preserved Γ next hne ρ]
  exact future_record_field_eq Γ next ρ V hT hne

/-- On the pairs the inclusion-free form holds with no totality premise at all: pairs that
exist have both a present and a next record. -/
theorem future_field_eq_image_on_pairs_unconditional (Γ : Set M) (next : M → Set M) (ρ : M → C)
    (V : C → C) (hT : TracksContract Γ next ρ V) :
    Field (expand Γ next) (ρ ∘ Prod.snd) = V '' Field (expand Γ next) (ρ ∘ Prod.fst) := by
  ext c
  constructor
  · rintro ⟨⟨m, m'⟩, ⟨hm, hm'⟩, rfl⟩
    exact ⟨ρ m, ⟨(m, m'), ⟨hm, hm'⟩, rfl⟩, (hT m hm m' hm').symm⟩
  · rintro ⟨_, ⟨⟨m, m'⟩, ⟨hm, hm'⟩, rfl⟩, rfl⟩
    exact ⟨(m, m'), ⟨hm, hm'⟩, hT m hm m' hm'⟩

/-- The functional contract of a change `U`. -/
def updateContract (U : M → M) : M → Set M := fun m => {U m}

/-- **Part IX verbatim.**  For a change `U` with `ρ (U m) = V (ρ m)` on `Γ`, the record field
after the change is the `V`-image of the present record field, and the present field is
unchanged by passing to pairs.  The totality premise is automatic for a function. -/
theorem update_contract_field (Γ : Set M) (U : M → M) (ρ : M → C) (V : C → C)
    (hV : ∀ m ∈ Γ, ρ (U m) = V (ρ m)) :
    Field (expand Γ (updateContract U)) (ρ ∘ Prod.snd) = V '' Field Γ ρ ∧
      Field (expand Γ (updateContract U)) (ρ ∘ Prod.fst) = Field Γ ρ := by
  have hne : ∀ m ∈ Γ, (updateContract U m).Nonempty := fun m _ => ⟨U m, rfl⟩
  have hT : TracksContract Γ (updateContract U) ρ V := by
    intro m hm m' hm'
    have e : m' = U m := hm'
    rw [e]; exact hV m hm
  exact ⟨future_record_field_eq Γ _ ρ V hT hne, present_preserved Γ _ hne ρ⟩

/-- **The premise `(next m).Nonempty` matters.**  Present family all of `Bool`, record and `V`
the identity, the contract keeps `true` and blocks `false`.  The contract is tracked, the
future field is `{true}`, and the `V`-image of the present field is all of `Bool`: the
inclusion of `future_record_field_sub` is strict, and `present_preserved` fails too. -/
theorem nonempty_premise_needed :
    ∃ (Γ : Set Bool) (next : Bool → Set Bool),
      TracksContract Γ next id id ∧
      Field (expand Γ next) (id ∘ Prod.snd) ≠ id '' Field Γ id ∧
      Field (expand Γ next) (id ∘ Prod.fst) ≠ Field Γ id := by
  refine ⟨Set.univ, fun b => {b' | b = true ∧ b' = true}, ?_, ?_, ?_⟩
  · rintro m _ m' ⟨hm, hm'⟩
    simp [hm, hm']
  · intro h
    have hf : false ∈ id '' Field (Set.univ : Set Bool) id := ⟨false, ⟨false, trivial, rfl⟩, rfl⟩
    rw [← h] at hf
    obtain ⟨m, _, m', ⟨_, hm'⟩, he⟩ := (future_field _ _ _ _).mp hf
    simp only [id] at he
    rw [hm'] at he
    exact Bool.noConfusion he
  · intro h
    have hf : false ∈ Field (Set.univ : Set Bool) id := ⟨false, trivial, rfl⟩
    rw [← h] at hf
    obtain ⟨⟨m, m'⟩, ⟨_, ⟨hm, _⟩⟩, he⟩ := hf
    have hm1 : m = true := hm
    have he1 : m = false := he
    rw [hm1] at he1
    exact Bool.noConfusion he1

/-- **The tracking premise matters.**  One present record value, two successors with different
records: no map `V` of records gives the future record field as the image of the present one
(the image of a singleton is a singleton). -/
theorem tracking_premise_needed :
    ∃ (Γ : Set Bool) (next : Bool → Set Bool) (ρ : Bool → Bool),
      (∀ m ∈ Γ, (next m).Nonempty) ∧
      ∀ V : Bool → Bool, Field (expand Γ next) (ρ ∘ Prod.snd) ≠ V '' Field Γ ρ := by
  refine ⟨{true}, fun _ => Set.univ, id, fun _ _ => ⟨true, trivial⟩, fun V h => ?_⟩
  have ht : true ∈ Field (expand ({true} : Set Bool) (fun _ => Set.univ)) (id ∘ Prod.snd) :=
    (future_field _ _ _ _).mpr ⟨true, rfl, true, trivial, rfl⟩
  have hf : false ∈ Field (expand ({true} : Set Bool) (fun _ => Set.univ)) (id ∘ Prod.snd) :=
    (future_field _ _ _ _).mpr ⟨true, rfl, false, trivial, rfl⟩
  rw [h] at ht hf
  obtain ⟨_, ⟨m₁, hm₁, rfl⟩, e₁⟩ := ht
  obtain ⟨_, ⟨m₂, hm₂, rfl⟩, e₂⟩ := hf
  have h1 : m₁ = true := hm₁
  have h2 : m₂ = true := hm₂
  rw [h1] at e₁
  rw [h2] at e₂
  simp only [id] at e₁ e₂
  rw [e₁] at e₂
  exact Bool.noConfusion e₂

/-! ## The three properties of Part IX, kept apart over a declared family

Cascade 3.0.0 Part IX keeps apart, for a change on a family: the record *tracks* the change
(`RecordTracks`); the record before determines a question after (`DeterminesAfter`); the record
determines the question on the changed family.  The same three, for a contract `next` on `Γ`,
are determination statements on the expanded family of (present, next) pairs and on its image.
-/

/-- Determination on a set: completions of `Γ` with equal records have equal answers
(the 3.0.0 `Determines` for the inclusion of `Γ`). -/
def DetOn {X : Type} (Γ : Set X) (ρ : X → C) (q : X → A) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, ρ m = ρ m' → q m = q m'

/-- The record tracks the contract (3.0.0 `RecordTracks`): on the pairs, the next record is
determined by the present record. -/
def TracksOn (Γ : Set M) (next : M → Set M) (ρ : M → C) : Prop :=
  DetOn (expand Γ next) (ρ ∘ Prod.fst) (ρ ∘ Prod.snd)

/-- The present record determines the question after the step (3.0.0 `DeterminesAfter`). -/
def AfterOn (Γ : Set M) (next : M → Set M) (ρ : M → C) (q : M → A) : Prop :=
  DetOn (expand Γ next) (ρ ∘ Prod.fst) (q ∘ Prod.snd)

/-- The changed family: the successors that occur. -/
def changed (Γ : Set M) (next : M → Set M) : Set M := Prod.snd '' expand Γ next

/-- A contract tracked through a map `V` is tracked. -/
theorem tracksOn_of_tracksContract (Γ : Set M) (next : M → Set M) (ρ : M → C) (V : C → C)
    (hT : TracksContract Γ next ρ V) : TracksOn Γ next ρ := by
  rintro ⟨m, m₁⟩ ⟨hm, hm₁⟩ ⟨n, n₁⟩ ⟨hn, hn₁⟩ h
  have e : ρ m = ρ n := h
  show ρ m₁ = ρ n₁
  rw [hT m hm m₁ hm₁, hT n hn n₁ hn₁, e]

/-- **Native form of `determinesAfter_of_recordTracks_of_determinesOnChanged`.**  If the record
tracks the contract and determines the question on the changed family, the present record
determines the question after the step. -/
theorem afterOn_of_tracksOn_of_detOn_changed (Γ : Set M) (next : M → Set M) (ρ : M → C)
    (q : M → A) (hc : TracksOn Γ next ρ) (hd : DetOn (changed Γ next) ρ q) :
    AfterOn Γ next ρ q := by
  intro p hp p' hp' h
  exact hd p.2 ⟨p, hp, rfl⟩ p'.2 ⟨p', hp', rfl⟩ (hc p hp p' hp' h)

/-- What `AfterOn` means for answer fields: on each fibre of the present record, the future
answer field has at most one value. -/
theorem future_field_subsingleton_of_afterOn (Γ : Set M) (next : M → Set M) (ρ : M → C)
    (q : M → A) (h : AfterOn Γ next ρ q) (c : C) :
    (Field (restrict (expand Γ next) (fun p => ρ p.1 = c)) (q ∘ Prod.snd)).Subsingleton := by
  rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩ _ ⟨p', ⟨hp', hpc'⟩, rfl⟩
  exact h p hp p' hp' (hpc.trans hpc'.symm)

/-- **Tracking is not enough** (3.0.0 `determined_recordTracks_not_determinesAfter`, native).
Cases `Bool × Bool × Bool`, family `c ↦ (true, false, c)`, record the first coordinate,
question the second, step `(a, b, c) ↦ (a, c, c)`.  The record determines the question now,
tracks the step, and does not determine the question after it. -/
theorem tracks_and_present_not_after :
    ∃ (Γ : Set (Bool × Bool × Bool)) (next : Bool × Bool × Bool → Set (Bool × Bool × Bool)),
      DetOn Γ (fun x => x.1) (fun x => x.2.1) ∧ TracksOn Γ next (fun x => x.1) ∧
        ¬ AfterOn Γ next (fun x => x.1) (fun x => x.2.1) := by
  refine ⟨{x | x.1 = true ∧ x.2.1 = false}, fun x => {(x.1, x.2.2, x.2.2)}, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨_, hb⟩ ⟨a', b', c'⟩ ⟨_, hb'⟩ _
    simp only at hb hb'
    show b = b'
    rw [hb, hb']
  · rintro ⟨m, m₁⟩ ⟨_, hm₁⟩ ⟨n, n₁⟩ ⟨_, hn₁⟩ h
    have e₁ : m₁ = (m.1, m.2.2, m.2.2) := hm₁
    have e₂ : n₁ = (n.1, n.2.2, n.2.2) := hn₁
    have e : m.1 = n.1 := h
    show m₁.1 = n₁.1
    rw [e₁, e₂]; exact e
  · intro h
    have h1 : (((true, false, true), (true, true, true)) :
        (Bool × Bool × Bool) × (Bool × Bool × Bool)) ∈
        expand {x : Bool × Bool × Bool | x.1 = true ∧ x.2.1 = false}
          (fun x => {(x.1, x.2.2, x.2.2)}) := ⟨⟨rfl, rfl⟩, rfl⟩
    have h2 : (((true, false, false), (true, false, false)) :
        (Bool × Bool × Bool) × (Bool × Bool × Bool)) ∈
        expand {x : Bool × Bool × Bool | x.1 = true ∧ x.2.1 = false}
          (fun x => {(x.1, x.2.2, x.2.2)}) := ⟨⟨rfl, rfl⟩, rfl⟩
    exact Bool.noConfusion (h _ h1 _ h2 rfl)

/-- **Tracking is not necessary** (3.0.0 `determinesAfter_without_recordTracks`, native).
Cases `Bool × Bool`, record the first component, step `(a, b) ↦ (b, b)`: the record does not
track the step, and it determines the constant question after it. -/
theorem after_without_tracks :
    ∃ (Γ : Set (Bool × Bool)) (next : Bool × Bool → Set (Bool × Bool)),
      ¬ TracksOn Γ next Prod.fst ∧ AfterOn Γ next Prod.fst (fun _ => ()) := by
  refine ⟨Set.univ, fun x => {(x.2, x.2)}, ?_, fun _ _ _ _ _ => rfl⟩
  intro h
  have h1 : (((true, false), (false, false)) : (Bool × Bool) × (Bool × Bool)) ∈
      expand (Set.univ : Set (Bool × Bool)) (fun x => {(x.2, x.2)}) := ⟨trivial, rfl⟩
  have h2 : (((true, true), (true, true)) : (Bool × Bool) × (Bool × Bool)) ∈
      expand (Set.univ : Set (Bool × Bool)) (fun x => {(x.2, x.2)}) := ⟨trivial, rfl⟩
  exact Bool.noConfusion (h _ h1 _ h2 rfl)

end Cascade.Port.Fitting

section AxiomAudit
open Cascade.Port.Fitting
#print axioms tracksContract_of_stepLaw
#print axioms future_record_field_sub
#print axioms future_record_field_eq
#print axioms future_answer_field_eq
#print axioms future_field_eq_image_of_present_on_pairs
#print axioms future_field_eq_image_on_pairs_unconditional
#print axioms update_contract_field
#print axioms nonempty_premise_needed
#print axioms tracking_premise_needed
#print axioms tracksOn_of_tracksContract
#print axioms afterOn_of_tracksOn_of_detOn_changed
#print axioms future_field_subsingleton_of_afterOn
#print axioms tracks_and_present_not_after
#print axioms after_without_tracks
end AxiomAudit
