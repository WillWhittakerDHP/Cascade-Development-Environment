import Organization.Incidence
import Cascade.Language.Preservation
import Cascade.Agreement

/-!
# Organization.Language.Incidence — incidences as interpretations of the general language

The general language of inquiry (`Cascade.Language`) reads any structure through a signature.  An
incidence `I : M → W → Prop` interprets the two-sorted signature `incSig` (participants, wholes; one
binary symbol `inc`) in the sum `M ⊕ W` (`incInterp`), and the facts proved about incidences are
instances of the general theorems on preservation and on agreement relative to a question language.

* **Overlap is positive existential.**  Overlap of two wholes is the formula
  `∃ p. inc(p, w) ∧ inc(p, w')` (`shareM_iff_sat`, `overlapFml_posEx`).  A map of incidences
  (`IncHom`) is a homomorphism of interpretations (`IncHom.toHom`), so overlap is carried forward
  (`IncHom.shareM`) — derived from the general preservation theorem, not reproved.
* **Contents as a question language.**  The observations `w ↦ I m w`, one per participant, form a
  question language on wholes (`contentObs`).  Agreement on it is equality of contents
  (`agree_contents_iff`), and "a question about wholes is answered from contents" is the general
  criterion `Cascade.Agreement.factors_iff` at this language (`contents_iff_view`).
* **An added empty whole.**  Adding a whole with no participant (`addWhole`) is a homomorphic
  equivalence when some whole exists (`addWhole_homEquiv`), so no positive existential sentence — in
  particular no overlap question — can see it (`addWhole_posEx_iff`, `addWhole_shareM_iff`).
  Extensionality is the negation of a sentence with negation and a universal quantifier
  (`extensional_iff_not_sat`), and that sentence does see the addition (`EmptyWhole.added_whole_seen`);
  the two empty wholes of `Organization.Incidence.EmptyWholes` satisfy it
  (`EmptyWhole.emptyWholes_sat`).
-/

namespace Organization.Language

open Cascade.Language

/-! ## Incidences -/

/-- The sorts of an incidence. -/
inductive IncSort where
  | participant
  | whole
  deriving DecidableEq, Repr

/-- The single symbol of an incidence. -/
inductive IncRel where
  | inc
  deriving DecidableEq, Repr

/-- **The incidence signature**: `inc` relates a participant to a whole. -/
def incSig : Signature := ⟨IncSort, IncRel, fun _ => [.participant, .whole]⟩

/-- The extent of `inc` in the interpretation of an incidence. -/
def incHolds {M W : Type} (I : M → W → Prop) : List (M ⊕ W) → Prop
  | [.inl m, .inr w] => I m w
  | _ => False

/-- **An incidence as an interpretation** of the incidence signature, in `M ⊕ W`. -/
def incInterp {M W : Type} (I : M → W → Prop) : Interp incSig (M ⊕ W) where
  dom s := match s with
    | .participant => Set.range Sum.inl
    | .whole => Set.range Sum.inr
  const _ := none
  holds _ es := incHolds I es

/-- The assignment sending variable `0` to the whole `w` and variable `1` to the whole `w'`. -/
def wholes {M W : Type} (w w' : W) : Assign (M ⊕ W) := fun x =>
  if x = 0 then some (.inr w) else if x = 1 then some (.inr w') else none

/-- **Overlap** of the wholes named by variables `0` and `1`. -/
def overlapFml : Formula incSig :=
  .ex 2 (IncSort.participant : incSig.sort)
    (.and (.rel (IncRel.inc : incSig.rel) [.var 2, .var 0]) (.rel (IncRel.inc : incSig.rel) [.var 2, .var 1]))

theorem overlapFml_posEx : overlapFml.PosEx := by
  simp [overlapFml, Formula.PosEx]

/-- **Overlap is a positive existential formula**: two wholes share a participant iff the
interpretation of the incidence satisfies `overlapFml` at those wholes. -/
theorem shareM_iff_sat {M W : Type} (I : M → W → Prop) (w w' : W) :
    Organization.Incidence.ShareM I w w' ↔ sat (incInterp I) (wholes w w') overlapFml := by
  simp only [overlapFml, sat, Term.evalList, Term.eval, incInterp]
  constructor
  · rintro ⟨m, h1, h2⟩
    refine ⟨.inl m, ⟨m, rfl⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩ <;>
      simpa [wholes, Function.update, incHolds] using ‹_›
  · rintro ⟨e, ⟨m, rfl⟩, ⟨es, hes, h1⟩, ⟨es', hes', h2⟩⟩
    simp [wholes, Function.update] at hes hes'
    subst hes hes'
    exact ⟨m, h1, h2⟩

/-- **A map of incidences**: participants to participants, wholes to wholes, incidence preserved. -/
structure IncHom {M W M' W' : Type} (I : M → W → Prop) (J : M' → W' → Prop) where
  onParticipants : M → M'
  onWholes : W → W'
  map_inc : ∀ m w, I m w → J (onParticipants m) (onWholes w)

/-- **A map of incidences is a homomorphism of their interpretations.** -/
def IncHom.toHom {M W M' W' : Type} {I : M → W → Prop} {J : M' → W' → Prop} (h : IncHom I J) :
    Hom (incInterp I) (incInterp J) where
  toFun := Sum.map h.onParticipants h.onWholes
  dom s e he := by
    cases s
    · obtain ⟨m, rfl⟩ := he; exact ⟨h.onParticipants m, rfl⟩
    · obtain ⟨w, rfl⟩ := he; exact ⟨h.onWholes w, rfl⟩
  const c e he := by cases he
  holds r es he := by
    match es, he with
    | [.inl m, .inr w], he => exact h.map_inc m w he

theorem mapAssign_wholes {M W M' W' : Type} (f : M → M') (g : W → W') (w w' : W) :
    mapAssign (Sum.map f g) (wholes w w' : Assign (M ⊕ W)) = wholes (g w) (g w') := by
  funext x
  by_cases h0 : x = 0
  · subst h0; simp [mapAssign, wholes]
  · by_cases h1 : x = 1
    · subst h1; simp [mapAssign, wholes]
    · simp [mapAssign, wholes, h0, h1]

/-- **Maps of incidences carry overlap forward**, as an instance of the preservation of positive
existential formulas by homomorphisms (`Cascade.Language.Hom.sat_of_posEx`). -/
theorem IncHom.shareM {M W M' W' : Type} {I : M → W → Prop} {J : M' → W' → Prop} (h : IncHom I J)
    {w w' : W} (hs : Organization.Incidence.ShareM I w w') :
    Organization.Incidence.ShareM J (h.onWholes w) (h.onWholes w') := by
  rw [shareM_iff_sat] at hs ⊢
  have := h.toHom.sat_of_posEx overlapFml (wholes w w') overlapFml_posEx hs
  simpa [IncHom.toHom, mapAssign_wholes] using this

/-! ## Contents as a question language -/

/-- **The contents language** on wholes: one observation per participant, "is this participant
incident to the whole?". -/
def contentObs {M W : Type} (I : M → W → Prop) : M → W → Prop := fun m w => I m w

/-- **Agreement on the contents language is equality of contents.** -/
theorem agree_contents_iff {M W : Type} (I : M → W → Prop) (w w' : W) :
    Cascade.Agreement.Agree (contentObs I) w w' ↔ Organization.Incidence.fib I w = Organization.Incidence.fib I w' := by
  constructor
  · intro h; ext m; exact Iff.of_eq (h m)
  · intro h m
    have := congrArg (fun S : Set M => m ∈ S) h
    simpa [Organization.Incidence.fib, contentObs] using this

/-- **"Answered from contents" is "answered by the contents language"**: a predicate of wholes
factors through contents iff it factors through the joint view of the contents language.  The proof
goes through the two invariance criteria (`Organization.Incidence.factors_through_fib_iff`,
`Cascade.Agreement.factors_iff`) and the identification of agreement with equal contents. -/
theorem contents_iff_view {M W : Type} (I : M → W → Prop) (Φ : W → Prop) :
    (∃ φ : Set M → Prop, ∀ w, Φ w ↔ φ (Organization.Incidence.fib I w)) ↔
      ∃ g : (M → Prop) → Prop, ∀ w, Φ w = g (Cascade.Agreement.view (contentObs I) w) := by
  rw [Organization.Incidence.factors_through_fib_iff, Cascade.Agreement.factors_iff]
  constructor
  · intro h w w' ha
    exact propext (h w w' ((agree_contents_iff I w w').1 ha))
  · intro h w w' he
    exact (h w w' ((agree_contents_iff I w w').2 he)) ▸ Iff.rfl

/-! ## An added empty whole -/

/-- **Add a whole with no participant** (`none`). -/
def addWhole {M W : Type} (I : M → W → Prop) : M → Option W → Prop
  | m, some w => I m w
  | _, none => False

/-- **An added empty whole is a homomorphic equivalence**, when some whole already exists: the
inclusion goes forward, and the empty whole can be sent to any existing whole on the way back. -/
theorem addWhole_homEquiv {M W : Type} (I : M → W → Prop) (w₀ : W) :
    HomEquiv (incInterp I) (incInterp (addWhole I)) :=
  ⟨⟨(⟨id, some, fun _ _ h => h⟩ : IncHom I (addWhole I)).toHom⟩,
   ⟨(⟨id, fun o => o.getD w₀, fun m o h => by
      cases o with
      | none => exact h.elim
      | some w => exact h⟩ : IncHom (addWhole I) I).toHom⟩⟩

/-- **No positive existential sentence sees an added empty whole.** -/
theorem addWhole_posEx_iff {M W : Type} (I : M → W → Prop) (w₀ : W) {φ : Formula incSig}
    (hφ : φ.PosEx) :
    sat (incInterp I) Assign.empty φ ↔ sat (incInterp (addWhole I)) Assign.empty φ :=
  posEx_sat_iff_of_homEquiv (addWhole_homEquiv I w₀) hφ

/-- **Overlap does not see an added empty whole**, from the two maps of incidences. -/
theorem addWhole_shareM_iff {M W : Type} (I : M → W → Prop) (w w' : W) :
    Organization.Incidence.ShareM (addWhole I) (some w) (some w') ↔
      Organization.Incidence.ShareM I w w' :=
  ⟨fun h => (⟨id, fun o => o.getD w, fun m o h => by
      cases o with
      | none => exact h.elim
      | some v => exact h⟩ : IncHom (addWhole I) I).shareM h,
   fun h => (⟨id, some, fun _ _ h => h⟩ : IncHom I (addWhole I)).shareM h⟩

/-- **Two distinct wholes with the same contents** — a sentence with negation and a universal
quantifier: `∃ v w. v ≠ w ∧ ∀ p. (inc(p,v) → inc(p,w)) ∧ (inc(p,w) → inc(p,v))`. -/
def sameContentsTwice : Formula incSig :=
  .ex 0 (IncSort.whole : incSig.sort) (.ex 1 (IncSort.whole : incSig.sort)
    (.and (.not (.eq (.var 0) (.var 1)))
      (.all 2 (IncSort.participant : incSig.sort)
        (.and (.or (.not (.rel (IncRel.inc : incSig.rel) [.var 2, .var 0]))
                    (.rel (IncRel.inc : incSig.rel) [.var 2, .var 1]))
              (.or (.not (.rel (IncRel.inc : incSig.rel) [.var 2, .var 1]))
                    (.rel (IncRel.inc : incSig.rel) [.var 2, .var 0]))))))

theorem sameContentsTwice_not_posEx : ¬ sameContentsTwice.PosEx := by
  simp [sameContentsTwice, Formula.PosEx]

/-- **Extensionality is the negation of a sentence of the language**: an incidence is extensional
(equal contents only for equal wholes) iff its interpretation does not satisfy
`sameContentsTwice`. -/
theorem extensional_iff_not_sat {M W : Type} (I : M → W → Prop) :
    Organization.Incidence.Extensional I ↔ ¬ sat (incInterp I) Assign.empty sameContentsTwice := by
  unfold Organization.Incidence.Extensional
  constructor
  · rintro hinj ⟨e, ⟨v, rfl⟩, e', ⟨w, rfl⟩, hne, hall⟩
    apply hne
    refine ⟨.inr w, ?_, ?_⟩
    · simp [Term.eval, Function.update]
      exact hinj (Set.ext fun m => by
        have := hall (.inl m) ⟨m, rfl⟩
        simp [sat, Term.evalList, Term.eval, Function.update, incInterp, incHolds] at this
        simp only [Organization.Incidence.fib, Set.mem_ofPred_eq]
        tauto)
    · simp [Term.eval, Function.update]
  · intro hn v w hvw
    by_contra hne
    apply hn
    refine ⟨.inr v, ⟨v, rfl⟩, .inr w, ⟨w, rfl⟩, ?_, ?_⟩
    · rintro ⟨e, h1, h2⟩
      simp [Term.eval, Function.update] at h1 h2
      rw [← h1] at h2
      exact hne (Sum.inr_injective h2).symm
    · rintro e ⟨m, rfl⟩
      have hm : I m v ↔ I m w := by
        have := congrArg (fun S : Set M => m ∈ S) hvw
        simpa [Organization.Incidence.fib] using this
      simp only [sat, Term.evalList, Term.eval, Function.update, incInterp]
      simp [incHolds, hm]
      tauto

/-! ### The added whole is seen by extensionality -/

namespace EmptyWhole

/-- One participant, one whole, no incidence. -/
def J : Unit → Unit → Prop := fun _ _ => False

theorem J_extensional : Organization.Incidence.Extensional J := fun _ _ _ => rfl

theorem added_not_extensional : ¬ Organization.Incidence.Extensional (addWhole J) := by
  intro h
  have : (some () : Option Unit) = none := h (by
    ext m; simp [Organization.Incidence.fib, addWhole, J])
  cases this

/-- **The added empty whole is seen by extensionality but by no positive existential sentence**:
the two interpretations are homomorphically equivalent, yet `sameContentsTwice` fails before the
addition and holds after it. -/
theorem added_whole_seen :
    HomEquiv (incInterp J) (incInterp (addWhole J)) ∧
      ¬ sat (incInterp J) Assign.empty sameContentsTwice ∧
      sat (incInterp (addWhole J)) Assign.empty sameContentsTwice := by
  refine ⟨addWhole_homEquiv J (), (extensional_iff_not_sat J).1 J_extensional, ?_⟩
  by_contra h
  exact added_not_extensional ((extensional_iff_not_sat (addWhole J)).2 h)

/-- **The two empty wholes of `Organization.Incidence.EmptyWholes`** satisfy the same sentence. -/
theorem emptyWholes_sat :
    sat (incInterp Organization.Incidence.EmptyWholes.I) Assign.empty sameContentsTwice := by
  by_contra h
  exact Organization.Incidence.EmptyWholes.not_extensional ((extensional_iff_not_sat _).2 h)

end EmptyWhole

end Organization.Language
