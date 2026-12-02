import Cascade.Family
import Cascade.Agreement
import Cascade.Abstraction
import ASIMath.Components
import ASIMath.Interface
import ASIMath.Context
import BookIII.History.Transport
import BookIII.Records.Forgetting
import BookIII.State.Present
import BookIII.State.Stages
import Mathlib.Data.List.Chain

/-!
# PresentsBridge — the first draft's "Presents" equivalences over the CURRENT vocabulary (rows D03, D04, D06b)

Checked against the Book III project (`current/lean`): the second assembly (`Cascade.Answer.Field`,
`Cascade.Family`, `Cascade.Agreement`, `Cascade.Abstraction`), the monolith-free historical modules carried
unchanged (`ASIMath.Components`, `ASIMath.Interface`, `ASIMath.Context`) and the existing `BookIII.*` modules.
No `sorry`, no new axiom.

**What is restated here and by whom.**  `ASIMath.PresentConfig` and `ASIMath.Formed` import the pre-assembly
`Cascade` monolith and cannot be imported beside the second assembly.  The following definitions are therefore
RESTATED in this file, by the author of this file, from `ASIMath/PresentConfig.lean`:
`Realizable` (L72), `DetAt` (L76), `AtMostOne` (L80), `Multiple` (L83) in section `Described`; and, in
namespace `Route`, the whole `Routes` section L173–L337 — `Spatial`, `Temporal`, `Read`, `Poss`, `Certain`,
`Coherent`, `CommonWitness`, the lemmas `isRoute_map`, `isRoute_mono`, `spatial_const`, `push_spatial_iff`,
`push_route_const` and the theorem `routeLifting_spatial_iff` with its proof — copied character for character,
preceded by a restatement of the monolith's one-line `Cascade.Coarsening.RoutesLift`, which the second assembly
does not contain.  `JointObs`, `SepObs`, `Reconstructs`, `sepObs_iff_reconstructs`, `ContSufficient`, `Run`,
`Dyn` are NOT restated: they are the historical declarations themselves.

* **D03.**  `detOn_iff_not_underdetermined`, `determined_iff_realizable_detOn` (and `detAt_empty_fibre`: the
  historical notion holds vacuously where the current one reports no admissible case);
  `detAt_all_iff_factors` (the joint view); `jointObs_iff_field`, `sepObs_iff_fields`,
  `hiding_exact_iff_field_eq`, `reconstructs_iff_field_eq`; `own_marginals_weaker` (the family on which each
  observation is taken cannot be replaced by the pooled family).
* **D04.**  `Route.routeLifting_spatial_iff` (native port); `Route.map_iff_zoomRel`;
  `stageReach_of_commonWitness`; `reach_exact_not_route_exact`.
* **D06b.**  `contSufficient_of_transportData`; `fork_contSufficient`, `fork_not_transportData`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cascade.Port.PresentsBridge

open Cascade.Answer Cascade.Family Cascade.Agreement

/-! ## D03 (a) — "fixed by a description" over the current answer field -/

section Described
variable {C W V : Type}

/-- RESTATED from `ASIMath.PresentConfig.Realizable` (L72). -/
def Realizable (d : C → W) (w : W) : Prop := ∃ c : C, d c = w

/-- RESTATED from `ASIMath.PresentConfig.DetAt` (L76). -/
def DetAt (d : C → W) (w : W) (p : C → V) : Prop := ∀ c c' : C, d c = w → d c' = w → p c = p c'

/-- RESTATED from `ASIMath.PresentConfig.AtMostOne` (L80). -/
def AtMostOne (d : C → W) (w : W) : Prop := ∀ c c' : C, d c = w → d c' = w → c = c'

/-- RESTATED from `ASIMath.PresentConfig.Multiple` (L83). -/
def Multiple (d : C → W) (w : W) : Prop := ∃ c c' : C, d c = w ∧ d c' = w ∧ c ≠ c'

/-- NEW: fixedness on a declared family `Γ` of configurations (the historical sources pass to a subtype
instead; `detOn_iff_subtype`). -/
def DetOn (Γ : Set C) (d : C → W) (w : W) (p : C → V) : Prop :=
  ∀ c ∈ Γ, ∀ c' ∈ Γ, d c = w → d c' = w → p c = p c'

/-- The family on which the observation `d = w` is taken: the fibre of `Γ`. -/
abbrev fibre (Γ : Set C) (d : C → W) (w : W) : Set C := restrict Γ fun c => d c = w

theorem detOn_univ (d : C → W) (w : W) (p : C → V) : DetOn Set.univ d w p ↔ DetAt d w p :=
  ⟨fun h c c' => h c trivial c' trivial, fun h c _ c' _ => h c c'⟩

/-- The historical device for a family (`Config`, `FConfig`): `DetAt` over the subtype. -/
theorem detOn_iff_subtype (Γ : Set C) (d : C → W) (w : W) (p : C → V) :
    DetOn Γ d w p ↔ DetAt (fun c : Γ => d c.1) w (fun c : Γ => p c.1) :=
  ⟨fun h c c' => h c.1 c.2 c'.1 c'.2, fun h c hc c' hc' => h ⟨c, hc⟩ ⟨c', hc'⟩⟩

/-- **D03 (`detAt_iff_determinedOn`, natively, first half).**  A quantity is fixed by a description on a family
iff it is NOT underdetermined on the fibre of that family. -/
theorem detOn_iff_not_underdetermined (Γ : Set C) (d : C → W) (w : W) (p : C → V) :
    DetOn Γ d w p ↔ ¬ Field.Underdetermined (fibre Γ d w) p := by
  constructor
  · rintro h ⟨c, hc, c', hc', hne⟩
    exact hne (h c hc.1 c' hc'.1 hc.2 hc'.2)
  · intro h c hc c' hc' e e'
    by_contra hne
    exact h ⟨c, ⟨hc, e⟩, c', ⟨hc', e'⟩, hne⟩

/-- **D03 (`detAt_iff_determinedOn`, natively, second half).**  The current "determined" is the historical
"fixed by the description" TOGETHER WITH realizability of the description on the family. -/
theorem determined_iff_realizable_detOn (Γ : Set C) (d : C → W) (w : W) (p : C → V) :
    (∃ a, Field.Determined (fibre Γ d w) p a) ↔ (∃ c ∈ Γ, d c = w) ∧ DetOn Γ d w p := by
  constructor
  · rintro ⟨a, ⟨c, hc⟩, h⟩
    exact ⟨⟨c, hc.1, hc.2⟩, fun c₁ h₁ c₂ h₂ e₁ e₂ => (h c₁ ⟨h₁, e₁⟩).trans (h c₂ ⟨h₂, e₂⟩).symm⟩
  · rintro ⟨⟨c, hc, e⟩, h⟩
    exact ⟨p c, ⟨c, hc, e⟩, fun c' hc' => h c' hc'.1 c hc hc'.2 e⟩

/-- **D03 (where the two notions part).**  On an unrealizable description the historical notion holds of every
quantity, and the current field is empty: no admissible case, and no determined answer. -/
theorem detAt_empty_fibre (Γ : Set C) (d : C → W) (w : W) (p : C → V) (h : ¬ ∃ c ∈ Γ, d c = w) :
    DetOn Γ d w p ∧ fibre Γ d w = ∅ ∧ ¬ ∃ a, Field.Determined (fibre Γ d w) p a := by
  refine ⟨fun c hc _ _ e _ => absurd ⟨c, hc, e⟩ h, ?_, fun ⟨_, ⟨c, hc⟩, _⟩ => h ⟨c, hc.1, hc.2⟩⟩
  ext c
  exact ⟨fun hc => h ⟨c, hc.1, hc.2⟩, fun hc => hc.elim⟩

/-- **D03 (the source's `trichotomy`, natively).**  The three alternatives of the draft's 3.1 are the three
outcomes of the current answer field for the question "which configuration?" on the fibre. -/
theorem trichotomy_as_field (d : C → W) (w : W) :
    (¬ Realizable d w ↔ fibre Set.univ d w = ∅) ∧
      ((Realizable d w ∧ AtMostOne d w) ↔ ∃ c, Field.Determined (fibre Set.univ d w) id c) ∧
      (Multiple d w ↔ Field.Underdetermined (fibre Set.univ d w) id) := by
  refine ⟨⟨fun h => ?_, fun h ⟨c, hc⟩ => ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext c
    exact ⟨fun hc => h ⟨c, hc.2⟩, fun hc => hc.elim⟩
  · have : c ∈ fibre Set.univ d w := ⟨trivial, hc⟩
    rw [h] at this
    exact this
  · rintro ⟨⟨c, hc⟩, hu⟩
    exact ⟨c, ⟨c, trivial, hc⟩, fun c' hc' => hu c' c hc'.2 hc⟩
  · rintro ⟨c, ⟨c₀, hc₀⟩, h⟩
    exact ⟨⟨c₀, hc₀.2⟩, fun c₁ c₂ h₁ h₂ => (h c₁ ⟨trivial, h₁⟩).trans (h c₂ ⟨trivial, h₂⟩).symm⟩
  · rintro ⟨c, c', hc, hc', hne⟩
    exact ⟨c, ⟨trivial, hc⟩, c', ⟨trivial, hc'⟩, hne⟩
  · rintro ⟨c, hc, c', hc', hne⟩
    exact ⟨c, c', hc.2, hc'.2, hne⟩

/-- **D03 (restriction of the family; the source's `restrict_detAt`).**  What a description fixes on a family
it fixes on every subfamily; the determined STATUS survives only if the smaller fibre is still inhabited
(`Cascade.Family.restrict_determined`). -/
theorem detOn_mono {Γ Γ' : Set C} (hsub : Γ' ⊆ Γ) {d : C → W} {w : W} {p : C → V} (h : DetOn Γ d w p) :
    DetOn Γ' d w p := fun c hc c' hc' => h c (hsub hc) c' (hsub hc')

end Described

section JointView
variable {M ι α β : Type}

/-- **D03 (the joint view; the source's `determinedOn_id_iff`, natively).**  A question is fixed by every value
of the joint observation view iff it is constant on agreement classes — iff (`Cascade.Agreement.factors_iff`)
it is a function of the joint view. -/
theorem detAt_all_iff_agree (obs : ι → M → α) (p : M → β) :
    (∀ v, DetAt (view obs) v p) ↔ ∀ m m', Agree obs m m' → p m = p m' :=
  ⟨fun h m m' hag => h (view obs m) m m' rfl (agree_iff_view.1 hag).symm,
    fun h v m m' e e' => h m m' (agree_iff_view.2 (e.trans e'.symm))⟩

theorem detAt_all_iff_factors [Nonempty β] (obs : ι → M → α) (p : M → β) :
    (∀ v, DetAt (view obs) v p) ↔ ∃ g : (ι → α) → β, ∀ m, p m = g (view obs m) :=
  (detAt_all_iff_agree obs p).trans (factors_iff obs p).symm

end JointView

/-- **D03 (the draft's aggregate, on the current book's own example).**  For the two-leg aggregate of
`BookIII.State.Present`: the aggregate 5 "fixes" the first leg in the historical sense, while the current book
reports the fibre empty (`Cascade.State.aggregate_unrealized`). -/
theorem aggregate_five_vacuous :
    DetOn Set.univ Cascade.State.aggregate 5 (fun p : Cascade.State.TwoLegs => p.1) ∧
      fibre Set.univ Cascade.State.aggregate 5 = ∅ := by
  have h := detAt_empty_fibre (Set.univ : Set Cascade.State.TwoLegs) Cascade.State.aggregate 5
    (fun p => p.1) (by
      rintro ⟨c, -, hc⟩
      have : c ∈ restrict (Set.univ : Set Cascade.State.TwoLegs) (fun p => Cascade.State.aggregate p = 5) :=
        ⟨trivial, hc⟩
      rw [Cascade.State.aggregate_unrealized] at this
      exact this)
  exact ⟨h.1, h.2.1⟩

/-! ## D03 (b) — hiding before pooling over the current answer field -/

section Hiding
open ASIMath
variable {Sg O₁ O₂ : Type}

/-- The family on which ONE reading is observed: its graph. -/
def graph {O : Type} (R : Sg → O → Prop) : Set (Sg × O) := {t | R t.1 t.2}

/-- The pooled family: one shared assignment with both observed values. -/
def jointGraph (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) : Set (Sg × O₁ × O₂) :=
  {t | R₁ t.1 t.2.1 ∧ R₂ t.1 t.2.2}

/-- **D03.**  The historical joint observation is membership in the answer field of the pooled family. -/
theorem jointObs_iff_field (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) (o₁ : O₁) (o₂ : O₂) :
    JointObs R₁ R₂ o₁ o₂ ↔ (o₁, o₂) ∈ Field (jointGraph R₁ R₂) (fun t => t.2) := by
  constructor
  · rintro ⟨s, h1, h2⟩
    exact ⟨(s, o₁, o₂), ⟨h1, h2⟩, rfl⟩
  · rintro ⟨⟨s, o₁', o₂'⟩, ⟨h1, h2⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨s, h1, h2⟩

/-- **D03.**  The historical separate observation is membership in the PRODUCT of two answer fields, each
taken on the family of its own reading. -/
theorem sepObs_iff_fields (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) (o₁ : O₁) (o₂ : O₂) :
    SepObs R₁ R₂ o₁ o₂ ↔ (o₁, o₂) ∈ Field (graph R₁) Prod.snd ×ˢ Field (graph R₂) Prod.snd := by
  constructor
  · rintro ⟨⟨s, h1⟩, ⟨s', h2⟩⟩
    exact ⟨⟨(s, o₁), h1, rfl⟩, ⟨(s', o₂), h2, rfl⟩⟩
  · rintro ⟨⟨⟨s, o⟩, h1, rfl⟩, ⟨⟨s', o'⟩, h2, rfl⟩⟩
    exact ⟨⟨s, h1⟩, ⟨s', h2⟩⟩

/-- The pooled field always lies inside the product of the separately hidden fields
(`sepObs_of_jointObs`). -/
theorem pooled_sub_hidden (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) :
    Field (jointGraph R₁ R₂) (fun t => t.2) ⊆ Field (graph R₁) Prod.snd ×ˢ Field (graph R₂) Prod.snd := by
  rintro ⟨o₁, o₂⟩ h
  exact (sepObs_iff_fields R₁ R₂ o₁ o₂).1 (sepObs_of_jointObs ((jointObs_iff_field R₁ R₂ o₁ o₂).2 h))

/-- **D03 (hiding before pooling is exact iff the two fields coincide).** -/
theorem hiding_exact_iff_field_eq (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) :
    (∀ o₁ o₂, SepObs R₁ R₂ o₁ o₂ → JointObs R₁ R₂ o₁ o₂) ↔
      Field (jointGraph R₁ R₂) (fun t => t.2) = Field (graph R₁) Prod.snd ×ˢ Field (graph R₂) Prod.snd := by
  constructor
  · intro h
    refine Set.Subset.antisymm (pooled_sub_hidden R₁ R₂) ?_
    rintro ⟨o₁, o₂⟩ ho
    exact (jointObs_iff_field R₁ R₂ o₁ o₂).1 (h o₁ o₂ ((sepObs_iff_fields R₁ R₂ o₁ o₂).2 ho))
  · intro h o₁ o₂ hs
    rw [jointObs_iff_field, h]
    exact (sepObs_iff_fields R₁ R₂ o₁ o₂).1 hs

/-- **D03 (`sepObs_iff_reconstructs`, bridged).**  The historical reconstruction at the trivial key — stated
with the historical `Reconstructs` itself — holds iff the pooled answer field is the product of the two
separately taken fields. -/
theorem reconstructs_iff_field_eq (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) :
    Reconstructs (X₁ := {o // ASIMath.Realizable R₁ o}) (X₂ := {o // ASIMath.Realizable R₂ o}) (K := Unit)
        (Wh := {q : O₁ × O₂ // JointObs R₁ R₂ q.1 q.2})
        (fun _ => ()) (fun _ => ())
        (fun w => ⟨w.1.1, (sepObs_of_jointObs w.2).1⟩)
        (fun w => ⟨w.1.2, (sepObs_of_jointObs w.2).2⟩) ↔
      Field (jointGraph R₁ R₂) (fun t => t.2) = Field (graph R₁) Prod.snd ×ˢ Field (graph R₂) Prod.snd :=
  (sepObs_iff_reconstructs R₁ R₂).symm.trans (hiding_exact_iff_field_eq R₁ R₂)

/-- **D03 (the family on which the observation is taken is part of the statement).**  The pooled field can be
the product of ITS OWN two marginal fields while hiding before pooling is not exact: the separately hidden
observation of the first reading is taken on that reading's own family, which contains an assignment the second
reading never accompanies. -/
theorem own_marginals_weaker :
    ∃ (R₁ : Bool → Bool → Prop) (R₂ : Bool → Unit → Prop),
      Field (jointGraph R₁ R₂) (fun t => t.2) =
          Field (jointGraph R₁ R₂) (fun t => t.2.1) ×ˢ Field (jointGraph R₁ R₂) (fun t => t.2.2) ∧
        ¬ ∀ o₁ o₂, SepObs R₁ R₂ o₁ o₂ → JointObs R₁ R₂ o₁ o₂ := by
  refine ⟨fun s o => o = s, fun s _ => s = true, ?_, ?_⟩
  · ext ⟨o₁, o₂⟩
    constructor
    · rintro ⟨t, ht, e⟩
      exact ⟨⟨t, ht, congrArg Prod.fst e⟩, ⟨t, ht, congrArg Prod.snd e⟩⟩
    · rintro ⟨⟨⟨s, a, u⟩, ⟨h1, h2⟩, e⟩, _⟩
      exact ⟨(s, a, u), ⟨h1, h2⟩, Prod.ext e rfl⟩
  · intro h
    obtain ⟨s, h1, h2⟩ := h false () ⟨⟨false, rfl⟩, ⟨true, rfl⟩⟩
    have h1' : false = s := h1
    have h2' : s = true := h2
    exact Bool.noConfusion (h1'.trans h2')

variable {M A B : Type}

/-- A total reading `q` of the members of a family `Γ`, as a historical reading relation. -/
def ofQuestion (Γ : Set M) (q : M → A) : M → A → Prop := fun m a => m ∈ Γ ∧ q m = a

/-- **D03 (functional readings of ONE family).**  For two questions on one family the historical joint and
separate observations are the two sides of `Cascade.Family.pair_field_sub`. -/
theorem jointObs_ofQuestion (Γ : Set M) (q₁ : M → A) (q₂ : M → B) (a : A) (b : B) :
    JointObs (ofQuestion Γ q₁) (ofQuestion Γ q₂) a b ↔ (a, b) ∈ Field Γ (fun m => (q₁ m, q₂ m)) :=
  ⟨fun ⟨m, ⟨hm, e₁⟩, ⟨_, e₂⟩⟩ => ⟨m, hm, Prod.ext e₁ e₂⟩,
    fun ⟨m, hm, e⟩ => ⟨m, ⟨hm, congrArg Prod.fst e⟩, ⟨hm, congrArg Prod.snd e⟩⟩⟩

theorem sepObs_ofQuestion (Γ : Set M) (q₁ : M → A) (q₂ : M → B) (a : A) (b : B) :
    SepObs (ofQuestion Γ q₁) (ofQuestion Γ q₂) a b ↔ (a, b) ∈ Field Γ q₁ ×ˢ Field Γ q₂ :=
  ⟨fun ⟨⟨m, hm, e₁⟩, ⟨m', hm', e₂⟩⟩ => ⟨⟨m, hm, e₁⟩, ⟨m', hm', e₂⟩⟩,
    fun ⟨⟨m, hm, e₁⟩, ⟨m', hm', e₂⟩⟩ => ⟨⟨m, hm, e₁⟩, ⟨m', hm', e₂⟩⟩⟩

/-- So, for two questions on one family, hiding before pooling is exact iff `pair_field_sub` is an equality. -/
theorem hiding_exact_ofQuestion (Γ : Set M) (q₁ : M → A) (q₂ : M → B) :
    (∀ a b, SepObs (ofQuestion Γ q₁) (ofQuestion Γ q₂) a b → JointObs (ofQuestion Γ q₁) (ofQuestion Γ q₂) a b) ↔
      Field Γ (fun m => (q₁ m, q₂ m)) = Field Γ q₁ ×ˢ Field Γ q₂ := by
  constructor
  · intro h
    refine Set.Subset.antisymm (pair_field_sub Γ q₁ q₂) ?_
    rintro ⟨a, b⟩ hab
    exact (jointObs_ofQuestion Γ q₁ q₂ a b).1 (h a b ((sepObs_ofQuestion Γ q₁ q₂ a b).2 hab))
  · intro h a b hs
    rw [jointObs_ofQuestion, h]
    exact (sepObs_ofQuestion Γ q₁ q₂ a b).1 hs

end Hiding

/-! ## D04 — one present for a whole route, natively -/

namespace Route

universe u

/-- RESTATED from the pre-assembly monolith (`Cascade.Coarsening.RoutesLift`); the second assembly has no
declaration of this name. -/
def RoutesLift {X Y : Type u} (r : X → Y) (R : X → X → Prop) : Prop :=
  ∀ ys : List Y, List.IsChain (Relation.Map R r r) ys → ∃ xs : List X, xs.map r = ys ∧ List.IsChain R xs

-- BEGIN COPY of ASIMath/PresentConfig.lean lines 173–337 (definitions and proofs unchanged)
section Routes

variable {C J W : Type u}

/-- Spatial passage: a step keeps the configuration and moves between interfaces permitted by it. -/
def Spatial (Step : C → J → J → Prop) : C × J → C × J → Prop :=
  fun x y => y.1 = x.1 ∧ Step x.1 x.2 y.2

/-- The temporal reading: the configuration may change within the same description between steps. -/
def Temporal (d : C → W) (Step : C → J → J → Prop) : C × J → C × J → Prop :=
  fun x y => d y.1 = d x.1 ∧ Step x.1 x.2 y.2

/-- Read a configuration-interface pair at the level of the whole description. -/
def Read (d : C → W) : C × J → W × J := fun x => (d x.1, x.2)

/-- Some realization of `w` permits the step `j → k`. -/
def Poss (d : C → W) (Step : C → J → J → Prop) (w : W) (j k : J) : Prop :=
  ∃ c : C, d c = w ∧ Step c j k

/-- Every realization of `w` permits the route `js`. -/
def Certain (d : C → W) (Step : C → J → J → Prop) (w : W) (js : List J) : Prop :=
  ∀ c : C, d c = w → List.IsChain (Step c) js

/-- One realization of `w` permits the whole route `js`: a common witness. -/
def Coherent (d : C → W) (Step : C → J → J → Prop) (w : W) (js : List J) : Prop :=
  ∃ c : C, d c = w ∧ List.IsChain (Step c) js

/-- Every route possible step by step under a description is coherently possible. A one-point
route is possible step by step under every description, so over a nonempty interface type the
condition includes that every description `w` is realized. -/
def CommonWitness (d : C → W) (Step : C → J → J → Prop) : Prop :=
  ∀ (w : W) (js : List J), js ≠ [] → List.IsChain (Poss d Step w) js → Coherent d Step w js

theorem isRoute_map {α β : Type _} {S : α → α → Prop} {S' : β → β → Prop} (f : α → β)
    (hf : ∀ a b, S a b → S' (f a) (f b)) :
    ∀ l : List α, List.IsChain S l → List.IsChain S' (l.map f)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, h =>
      .cons_cons (hf a b (List.isChain_cons_cons.1 h).1)
        (isRoute_map f hf (b :: t) (List.isChain_cons_cons.1 h).2)

theorem isRoute_mono {α : Type _} {S S' : α → α → Prop} (hf : ∀ a b, S a b → S' a b) :
    ∀ l : List α, List.IsChain S l → List.IsChain S' l
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, h =>
      .cons_cons (hf a b (List.isChain_cons_cons.1 h).1)
        (isRoute_mono hf (b :: t) (List.isChain_cons_cons.1 h).2)

/-- A spatial route keeps one configuration throughout. -/
theorem spatial_const {Step : C → J → J → Prop} :
    ∀ (xs : List (C × J)) (x0 : C × J), List.IsChain (Spatial Step) (x0 :: xs) →
      List.IsChain (Step x0.1) ((x0 :: xs).map Prod.snd) ∧ ∀ x ∈ x0 :: xs, x.1 = x0.1
  | [], x0, _ => ⟨.singleton _, by intro x hx; simp at hx; subst hx; rfl⟩
  | x1 :: t, x0, h => by
      obtain ⟨⟨hc, hs⟩, hrest⟩ := List.isChain_cons_cons.1 h
      obtain ⟨ih1, ih2⟩ := spatial_const t x1 hrest
      have hc1 : ∀ x ∈ x1 :: t, x.1 = x0.1 := fun x hx => (ih2 x hx).trans hc
      refine ⟨?_, ?_⟩
      · have : List.IsChain (Step x0.1) ((x1 :: t).map Prod.snd) := by
          apply isRoute_mono _ _ ih1
          intro a b hab
          rw [← hc]
          exact hab
        cases t with
        | nil => exact .cons_cons hs (.singleton _)
        | cons t1 t2 =>
            exact .cons_cons hs this
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact hc1 x hx

/-- A coarse step of the spatial relation is a step possible under one description. -/
theorem push_spatial_iff (d : C → W) (Step : C → J → J → Prop) (a b : W × J) :
    Relation.Map (Spatial Step) (Read d) (Read d) a b ↔ b.1 = a.1 ∧ Poss d Step a.1 a.2 b.2 := by
  constructor
  · rintro ⟨⟨c, j⟩, ⟨c', k⟩, ⟨hc, hs⟩, hx, hx'⟩
    simp only [Read] at hx hx'
    subst hx hx'
    simp only at hc hs
    subst hc
    exact ⟨rfl, _, rfl, hs⟩
  · rintro ⟨hw, c, hc, hs⟩
    refine ⟨(c, a.2), (c, b.2), ⟨rfl, hs⟩, ?_, ?_⟩
    · show (d c, a.2) = a
      rw [hc]
    · show (d c, b.2) = b
      rw [hc, ← hw]

theorem push_route_const (d : C → W) (Step : C → J → J → Prop) :
    ∀ (ys : List (W × J)) (y0 : W × J),
      List.IsChain (Relation.Map (Spatial Step) (Read d) (Read d)) (y0 :: ys) →
      List.IsChain (Poss d Step y0.1) ((y0 :: ys).map Prod.snd) ∧ ∀ y ∈ y0 :: ys, y.1 = y0.1
  | [], y0, _ => ⟨.singleton _, by intro y hy; simp at hy; subst hy; rfl⟩
  | y1 :: t, y0, h => by
      obtain ⟨hpush, hrest⟩ := List.isChain_cons_cons.1 h
      obtain ⟨hw, hp⟩ := (push_spatial_iff d Step y0 y1).mp hpush
      obtain ⟨ih1, ih2⟩ := push_route_const d Step t y1 hrest
      refine ⟨?_, ?_⟩
      · cases t with
        | nil => exact .cons_cons hp (.singleton _)
        | cons t1 t2 =>
            refine .cons_cons hp ?_
            apply isRoute_mono _ _ ih1
            intro a b hab
            rw [hw] at hab
            exact hab
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · rfl
        · exact (ih2 y hy).trans hw

/-- **Coherent spatial lifting is exactly the existence of a common witness.** Lifting every
coarse route of the spatial relation along the reading `Read d` is equivalent to: whenever a
route is possible step by step under a description (each step by some realization), one
realization of that description permits the whole route. -/
theorem routeLifting_spatial_iff (d : C → W) (Step : C → J → J → Prop) :
    RoutesLift (Read d) (Spatial Step) ↔ CommonWitness d Step := by
  constructor
  · intro hl w js hne hr
    cases js with
    | nil => exact absurd rfl hne
    | cons j t =>
        have hys : List.IsChain (Relation.Map (Spatial Step) (Read d) (Read d))
            ((j :: t).map (fun j => (w, j))) := by
          apply isRoute_map (fun j => (w, j)) _ _ hr
          intro a b hab
          rw [push_spatial_iff]
          exact ⟨rfl, hab⟩
        obtain ⟨xs, hxs, hR⟩ := hl _ hys
        cases xs with
        | nil => simp at hxs
        | cons x0 xt =>
            obtain ⟨h1, _⟩ := spatial_const xt x0 hR
            refine ⟨x0.1, ?_, ?_⟩
            · have := congrArg List.head? hxs
              simp [Read] at this
              exact this.1
            · have hmap : (x0 :: xt).map Prod.snd = j :: t := by
                have := congrArg (List.map Prod.snd) hxs
                simpa [List.map_map, Function.comp_def, Read] using this
              rw [hmap] at h1
              exact h1
  · intro hc ys hys
    cases ys with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons y0 yt =>
        obtain ⟨h1, h2⟩ := push_route_const d Step yt y0 hys
        obtain ⟨c, hcw, hcr⟩ := hc y0.1 ((y0 :: yt).map Prod.snd) (by simp) h1
        refine ⟨((y0 :: yt).map Prod.snd).map (fun j => (c, j)), ?_, ?_⟩
        · rw [List.map_map, List.map_map]
          refine Eq.trans ?_ (List.map_id (y0 :: yt))
          apply List.map_congr_left
          intro y hy
          have := h2 y hy
          show (d c, y.2) = id y
          rw [hcw, ← this]
          rfl
        · apply isRoute_map (fun j => (c, j)) _ _ hcr
          intro a b hab
          exact ⟨rfl, hab⟩

end Routes
-- END COPY

/-- The pushed relation of the copy is the current Book II `zoomRel`. -/
theorem map_iff_zoomRel {N M : Type} (E : N → N → Prop) (f : N → M) (u v : M) :
    Relation.Map E f f u v ↔ Cascade.Abstraction.zoomRel E f u v :=
  ⟨fun ⟨a, b, h, ha, hb⟩ => ⟨a, b, ha, hb, h⟩, fun ⟨a, b, ha, hb, h⟩ => ⟨a, b, h, ha, hb⟩⟩

end Route

section Stages
open Route Cascade.State
variable {C X : Type}

/-- **D04 (consumer against the current book).**  With the present forgotten altogether, the historical
common-witness condition gives the current book's "a spliced route is a route at one stage" (§8.6). -/
theorem stageReach_of_commonWitness {R : C → X → X → Prop} (h : Route.CommonWitness (fun _ : C => ()) R)
    {a b : X} (hs : SplicedReach R a b) : StageReach R a b := by
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hs
  have hposs : List.IsChain (Route.Poss (fun _ : C => ()) R ()) (a :: l) :=
    Route.isRoute_mono (fun x y ⟨c, hc⟩ => ⟨c, rfl, hc⟩) _ hl
  obtain ⟨c, _, hc⟩ := h () (a :: l) (by simp) hposs
  exact ⟨c, List.relationReflTransGen_of_exists_isChain_cons l hc hlast⟩

/-- Positions `false`, `true`; `false` passes `0 → 1` and `0 → 2`, `true` passes `1 → 2`. -/
abbrev shortcut (c : Bool) (j k : Fin 3) : Prop :=
  (c = false ∧ j = 0 ∧ (k = 1 ∨ k = 2)) ∨ (c = true ∧ j = 1 ∧ k = 2)

/-- **D04 (the route statement is strictly finer than the reachability statement).**  Every pair joined by a
spliced route is joined at one stage — the current book's §8.6 conclusion holds — and yet the route `0, 1, 2`,
each step of which has a witness, has no common witness.  One present for the END POINTS is not one present for
the ROUTE. -/
theorem reach_exact_not_route_exact :
    (∀ a b : Fin 3, SplicedReach shortcut a b → StageReach shortcut a b) ∧
      ¬ Route.CommonWitness (fun _ : Bool => ()) shortcut := by
  constructor
  · intro a b h
    have hstep : ∀ (c : Bool) (y z : Fin 3), shortcut c y z → y ≤ z := by decide
    have hle : a ≤ b := by
      induction h with
      | refl => exact le_refl _
      | tail _ hs ih =>
        obtain ⟨c, hc⟩ := hs
        exact le_trans ih (hstep c _ _ hc)
    have hall : ∀ a b : Fin 3, a ≤ b → a = b ∨ shortcut false a b ∨ shortcut true a b := by decide
    rcases hall a b hle with rfl | h | h
    · exact ⟨false, Relation.ReflTransGen.refl⟩
    · exact ⟨false, Relation.ReflTransGen.single h⟩
    · exact ⟨true, Relation.ReflTransGen.single h⟩
  · intro h
    have hposs : List.IsChain (Route.Poss (fun _ : Bool => ()) shortcut ()) [0, 1, 2] :=
      .cons_cons ⟨false, rfl, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
        (.cons_cons ⟨true, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩ (.singleton _))
    obtain ⟨c, _, hc⟩ := h () [0, 1, 2] (by simp) hposs
    have h1 : shortcut c 0 1 := (List.isChain_cons_cons.1 hc).1
    have h2 : shortcut c 1 2 := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hc).2).1
    revert h1 h2
    cases c <;> decide

/-- **D04.**  The current book's separating example `Splice.rerouted` fails the historical criterion too: by
`stageReach_of_commonWitness` and `Splice.no_stage_has_route`. -/
theorem rerouted_not_commonWitness : ¬ Route.CommonWitness (fun _ : Fin 2 => ()) Splice.rerouted :=
  fun h => Splice.no_stage_has_route (stageReach_of_commonWitness h Splice.spliced_route)

end Stages

/-! ## D06b — continuation sufficiency against data-level transport (O5) -/

section Transport
open ASIMath ASIMath.Inquiry Cascade.History
variable {T V K O : Type} [LE T] [Std.IsLinearOrder T] {D : Dyn T V} {Ev : O → V → V → Prop}

/-- **D06b (transport gives lifting).**  When the typed steps are exactly the labelled events (every event has
a label, every typed step is an event), data-level transport at a key implies continuation sufficiency of that
key.  The proof discards the transported history's log: `ContSufficient` keeps the end key only. -/
theorem contSufficient_of_transportData (hcov : ∀ x y, D.E x y → ∃ o, Ev o x y)
    (hEv : ∀ o x y, Ev o x y → D.E x y) (k : V → K) (hT : TransportData D Ev k) : ContSufficient D k := by
  intro a c x x' y hx' hk r
  obtain ⟨h⟩ := hist_of_run (Ev := Ev) hcov r
  obtain ⟨z', h', hz, -⟩ := hT a c x x' y hx' hk h
  exact ⟨z', Cascade.Record.run_of_hist hEv h', hz⟩

end Transport

section Fork
open ASIMath ASIMath.Inquiry Cascade.History

/-- Three presents; `0` and `1` each have one event, to `2`; segments are constant; all presents formed. -/
def forkDyn : Dyn Nat (Fin 3) :=
  Dyn.ofFormation (T := Nat) (fun _ => True) (ConstOn (T := Nat) (fun x : Fin 3 => x))
    (fun x y => (x = 0 ∨ x = 1) ∧ y = 2) (fun a x _ => constOn_unit (fun x : Fin 3 => x) a x)
    (fun _ => ⟨trivial, trivial⟩)

/-- The two events carry different operation labels. -/
def forkEv (o : Bool) (x y : Fin 3) : Prop := y = 2 ∧ x = if o then 1 else 0

/-- The key: "has the event happened?". -/
abbrev forkKey (x : Fin 3) : Bool := decide (x = 2)

theorem fork_labels :
    (∀ x y, forkDyn.E x y → ∃ o, forkEv o x y) ∧ ∀ o x y, forkEv o x y → forkDyn.E x y := by
  constructor
  · rintro x y ⟨h | h, hy⟩
    · exact ⟨false, hy, h⟩
    · exact ⟨true, hy, h⟩
  · rintro o x y ⟨hy, hx⟩
    refine ⟨?_, hy⟩
    cases o
    · exact Or.inl hx
    · exact Or.inr hx

theorem fork_segmentsConstant : SegmentsConstant forkDyn := fun hp t h1 h2 => hp.2 t h1 h2

theorem fork_run {a c : Nat} {x y : Fin 3} (r : Run forkDyn a c x y) : y = x ∨ (x ≠ 2 ∧ y = 2) := by
  induction r with
  | @seg a b p hab h => exact Or.inl (h.2 b hab (Nat.le_refl b))
  | ev h =>
    refine Or.inr ⟨?_, h.2⟩
    rcases h.1 with rfl | rfl <;> decide
  | seq _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hx, rfl⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨h, _⟩
      · exact Or.inr ⟨hx, rfl⟩
      · exact absurd rfl h

/-- **D06b (lifting holds).**  The key is continuation-sufficient: from either unkeyed present the same end
keys are reachable over the same span. -/
theorem fork_contSufficient : ContSufficient forkDyn forkKey := by
  have rest : ∀ (a c : Nat) (x : Fin 3), a ≤ c → Run forkDyn a c x x := fun a c x hac =>
    Run.seg (D := forkDyn) (p := fun _ => x) hac ⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩
  have key : ∀ x x' : Fin 3, forkKey x = forkKey x' → x ≠ 2 → x' = 0 ∨ x' = 1 := by decide
  intro a c x x' y _ hk r
  have hac := r.le
  rcases fork_run r with rfl | ⟨hx, rfl⟩
  · exact ⟨x', rest a c x' hac, hk.symm⟩
  · exact ⟨2, Run.seq (Run.ev (D := forkDyn) ⟨key x x' hk hx, rfl⟩) (rest a c 2 hac), rfl⟩

/-- The one-step history from `0`. -/
def forkHist : Hist forkDyn forkEv 0 0 0 2 := Hist.evt false ⟨rfl, rfl⟩ (Hist.done 0 2 trivial)

/-- **D06b (transport fails: the log is the extra datum).**  The same key does NOT have data-level transport:
the continuation from `0` has the log `[(0, false)]`, and no history from `1` — which has the same key — has
that log, although one reaches the same end key.  O5 transport retains the timed operations in addition to the
end key; anchored lifting retains the keys at the cuts and nothing of the log. -/
theorem fork_not_transportData : ¬ TransportData forkDyn forkEv forkKey := by
  intro hT
  obtain ⟨z', h₂', -, hops⟩ := hT 0 0 0 1 2 trivial rfl forkHist
  have hc := stepChain_ops fork_segmentsConstant h₂'
  rw [hops] at hc
  obtain ⟨_, ⟨-, h1⟩, -⟩ := hc
  exact absurd h1 (by decide)

/-- **D06b (summary).**  With typed steps and events in correspondence, transport implies lifting and not
conversely. -/
theorem transport_strictly_stronger :
    ContSufficient forkDyn forkKey ∧ ¬ TransportData forkDyn forkEv forkKey ∧
      ∀ {K : Type} (k : Fin 3 → K), TransportData forkDyn forkEv k → ContSufficient forkDyn k :=
  ⟨fork_contSufficient, fork_not_transportData,
    fun k hT => contSufficient_of_transportData fork_labels.1 fork_labels.2 k hT⟩

end Fork

end Cascade.Port.PresentsBridge
