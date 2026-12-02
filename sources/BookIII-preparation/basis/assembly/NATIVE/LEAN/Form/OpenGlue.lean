import Form.Glue
import Form.Check
import Cascade.Assembly
import Form.Identity

/-!
# Form.OpenGlue — gluing completions through an open, possibly unsettled, interface

For completions of a presentation cut by an open interface, **amalgamation along interface values is
derived from the constructors of `Form.Pres.Completes`**, not assumed.

## The supported class: a sealed cut

A `Cut` of a presentation `R` assigns each referent a side — inside, interface (`face`) or
outside — such that

* containment never leaves a side, and interface referents are top-level and have no declared
  descendant (`ups_ins`, `ups_out`, `ups_face`, `face_bottom`);
* **the inside is sealed**: no connection between an inside holder and an outside holder or the
  exterior is licensed, in either direction (`sealed_out`, `sealed_ext`).

Interface referents may be **open** holders (unboundedly many anonymous leaves), **unsettled**,
claimed closed or not, and may be connected from both sides under the declared scope.  No
condition is placed on the outside.  `glue P Q` with interface `I` is one way to produce a cut
presentation; the theorem does not need to know where `R` came from.  When the interface consists
of settled points the interface value is constant (`face_const_of_points`).  Whether every
presentation satisfying `Form.Pres.GlueOK` admits a `Cut` is not proved here; `Form.Pres.ask_glue`
answers cross-cut route questions from local summaries, which this module does not.

## Parts, interface value, recombination

The **inside part** of a completion keeps its inside and interface leaves and the connections
touching an inside leaf; the **outside part** keeps its interface, outside and exterior leaves and
every other connection (`ins`, `out`).  The **interface value** of a part is the set of its
interface leaves with their owners (`face`); inside and outside parts of one completion always
have the same interface value (`face_ins`, `face_out`).

Leaves are anonymous numbers, so literal recombination needs the names of inside and outside
leaves to be kept apart.  The family studied is the family of completions whose leaf **names
determine their side** (`Disc nm`, `fam nm`) for a fixed naming `nm`.  The discipline is
load-bearing: two completions can share a leaf name on different sides.  Every completion has a
disciplined representative of the standard naming with the same route answers (`normalize`,
`routes_of_disc`), by admissible renaming (`Form.Pres.ans_rename`); the transfer back to all
completions is proved for route questions one at a time, without evidence.

## Results

* `recomb_completes` — **the gluing theorem**: the inside part of one disciplined completion and
  the outside part of another, with equal interface values, recombine into a disciplined
  completion whose parts are exactly those two (`ins_recomb`, `out_recomb`).  Every clause of
  `Completes` is checked from the constructors: presence on each side from the side's own
  completion, licensing and ownership from the side that supplied the leaf, every known connection
  from the side that realizes it without crossing (the sealing lemma `sealed_edge`).
* `amalg` and, through `Cascade.Assembly.field_of_amalg`, **interface locality of every inside
  question under every outside evidence** (`field_local`) — an *inside question* is a function of
  the inside part.  A route question between two *inside* referents is in general **not** an inside
  question: a route may leave through an interface leaf, run through the outside and return
  (`Reentry.inside_route_not_inside_question`, `Reentry.no_inside_factorization`).  The interface value
  (interface leaves and owners) omits the outside's excursions between interface leaves; with them
  added, inside route questions become local (`Form.OpenGlue.Excursion`).  The family is the
  **fibre product** of its parts over interface values (`fibre_product`), and every route question
  is a function of the two parts together (`ans_of_parts`).
* **Coupled versus isolated, on actual presentations** (`Unsettled`): with an unsettled open
  interface holder, outside evidence that the holder has no leaf changes the inside field
  (`Unsettled.coupled_field_changes`); with no interface the inside field under any satisfiable
  outside evidence is the local field (`isolated_product`; on an actual presentation
  `Isolated.isolated_instance`); an inside evidence and an outside evidence that are each
  satisfiable can have no common completion (`Unsettled.empty_compatibility`); and a known
  connection anchored at the interface forces presence across the cut
  (`Unsettled.anchored_forces_face`).
* On actual presentations amalgamation holds while neither saturation of the triple (inside
  readout, interface value, outside readout) holds (`Unsaturated.amalg_but_no_saturation`), and the
  premises of a cut matter (`CutPremises.sealing_broken`, `CutPremises.settled_forces_face`).

## Scope and refusals

Outside the class (not approximated): an unsealed inside (an inside holder that may connect to the
exterior or to the outside), interface referents with declared parts or wholes, and literal leaf
identity without the naming discipline.  The interface value of an open holder is a *set* of
leaves: there are unboundedly many interface values, so no finite listed route is offered here;
the executable routes of `Cascade.Assembly` apply to listed families only.  The coupled, empty and
anchored cases of `Unsettled` are semantic: `Form.Pres.ask` declines them (an endpoint is
unsettled).
-/

namespace Form.Pres.Open
open Cascade.Answer Cascade.Family

/-- The side of a referent in a cut. -/
inductive Side where
  | ins
  | face
  | out
  deriving DecidableEq, Repr, Inhabited

/-- **A sealed cut of a presentation through an interface.** -/
structure Cut (R : Pres) where
  side : Nat → Side
  ups_ins : ∀ o ∈ R.refs, side o = .ins → ∀ x ∈ R.ups o, side x = .ins
  ups_out : ∀ o ∈ R.refs, side o = .out → ∀ x ∈ R.ups o, side x = .out
  ups_face : ∀ o ∈ R.refs, side o = .face → ∀ x ∈ R.ups o, x = o
  face_bottom : ∀ o ∈ R.refs, ∀ x ∈ R.ups o, side x = .face → x = o
  sealed_ext : ∀ o ∈ R.holders, side o = .ins →
    R.lic (some o) none = false ∧ R.lic none (some o) = false
  sealed_out : ∀ o ∈ R.holders, side o = .ins → ∀ o' ∈ R.holders, side o' = .out →
    R.lic (some o) (some o') = false ∧ R.lic (some o') (some o) = false

namespace Cut
variable {R : Pres} (C : Cut R)

/-- The side of a leaf of a complete structure: its owner's side; exterior leaves are outside. -/
def cls (G : Comp) (a : Nat) : Side :=
  match G.owner a with
  | some o => C.side o
  | none => .out

theorem cls_some {G : Comp} {a o : Nat} (h : G.owner a = some o) : C.cls G a = C.side o := by
  simp [cls, h]

theorem cls_none {G : Comp} {a : Nat} (h : G.owner a = none) : C.cls G a = .out := by
  simp [cls, h]

/-- An inside leaf has an inside owner. -/
theorem owner_of_cls_ins {G : Comp} {a : Nat} (h : C.cls G a = .ins) :
    ∃ o, G.owner a = some o ∧ C.side o = .ins := by
  unfold cls at h
  cases ho : G.owner a with
  | none => rw [ho] at h; cases h
  | some o => rw [ho] at h; exact ⟨o, rfl, h⟩

/-- An interface leaf has an interface owner. -/
theorem owner_of_cls_face {G : Comp} {a : Nat} (h : C.cls G a = .face) :
    ∃ o, G.owner a = some o ∧ C.side o = .face := by
  unfold cls at h
  cases ho : G.owner a with
  | none => rw [ho] at h; cases h
  | some o => rw [ho] at h; exact ⟨o, rfl, h⟩

/-- **The sealing lemma**: in a completion, a connection touching an inside leaf never touches an
outside or exterior leaf. -/
theorem sealed_edge {G : Comp} (hG : R.Completes G) {e : Edge} (he : e ∈ G.E) :
    (C.cls G e.1 = .ins → C.cls G e.2 ≠ .out) ∧ (C.cls G e.2 = .ins → C.cls G e.1 ≠ .out) := by
  have hl := hG.lic e he
  have hle := hG.edges e he
  constructor
  · intro h1 h2
    obtain ⟨o, ho, hs⟩ := C.owner_of_cls_ins h1
    have hho := (hG.own e.1 hle.1 o ho).1
    have hoH : o ∈ R.holders := R.mem_holders.2 hho
    rw [ho] at hl
    cases ho' : G.owner e.2 with
    | none => rw [ho'] at hl; exact absurd hl (by rw [(C.sealed_ext o hoH hs).1]; decide)
    | some o' =>
      rw [ho'] at hl
      have hs' : C.side o' = .out := by rw [← C.cls_some ho']; exact h2
      have hh' := (hG.own e.2 hle.2 o' ho').1
      exact absurd hl (by rw [(C.sealed_out o hoH hs o' (R.mem_holders.2 hh') hs').1]; decide)
  · intro h1 h2
    obtain ⟨o, ho, hs⟩ := C.owner_of_cls_ins h1
    have hho := (hG.own e.2 hle.2 o ho).1
    have hoH : o ∈ R.holders := R.mem_holders.2 hho
    rw [ho] at hl
    cases ho' : G.owner e.1 with
    | none => rw [ho'] at hl; exact absurd hl (by rw [(C.sealed_ext o hoH hs).2]; decide)
    | some o' =>
      rw [ho'] at hl
      have hs' : C.side o' = .out := by rw [← C.cls_some ho']; exact h2
      have hh' := (hG.own e.1 hle.1 o' ho').1
      exact absurd hl (by rw [(C.sealed_out o hoH hs o' (R.mem_holders.2 hh') hs').2]; decide)

/-- A leaf of a referent on a given side has an owner on the same side (for inside and outside
referents) or is owned by the interface referent itself. -/
theorem den_side {G : Comp} (hG : R.Completes G) {x a : Nat} (ha : a ∈ G.leaves) (hd : R.den G x a) :
    (C.side x = .ins → C.cls G a = .ins) ∧ (C.side x = .out → C.cls G a = .out) ∧
      (C.side x = .face → G.owner a = some x) := by
  obtain ⟨o, ho, hx⟩ := hd
  have hoR : o ∈ R.refs := R.mem_refs_of_isHolder (hG.own a ha o ho).1
  have hcls : C.cls G a = C.side o := C.cls_some ho
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · rw [hcls]
    cases h : C.side o with
    | ins => rfl
    | out => have := C.ups_out o hoR h x hx; rw [hs] at this; cases this
    | face => have := C.ups_face o hoR h x hx; subst this; rw [hs] at h; cases h
  · rw [hcls]
    cases h : C.side o with
    | out => rfl
    | ins => have := C.ups_ins o hoR h x hx; rw [hs] at this; cases this
    | face => have := C.ups_face o hoR h x hx; subst this; rw [hs] at h; cases h
  · have := C.face_bottom o hoR x hx hs; subst this; exact ho

/-! ## Parts -/

/-- A part of a complete structure: leaves, owners (`none` off the part), connections. -/
structure Part where
  leaves : Set Nat
  owner : Nat → Option Nat
  E : Set Edge

theorem Part.ext' {x y : Part} (h1 : x.leaves = y.leaves) (h2 : x.owner = y.owner) (h3 : x.E = y.E) :
    x = y := by
  cases x; cases y; simp_all

/-- Inside-part leaves: inside and interface leaves. -/
def InLeaf (G : Comp) (a : Nat) : Prop := a ∈ G.leaves ∧ C.cls G a ≠ .out

/-- Outside-part leaves: interface, outside and exterior leaves. -/
def OutLeaf (G : Comp) (a : Nat) : Prop := a ∈ G.leaves ∧ C.cls G a ≠ .ins

/-- A connection belongs to the inside part when it touches an inside leaf. -/
def InEdge (G : Comp) (e : Edge) : Prop := C.cls G e.1 = .ins ∨ C.cls G e.2 = .ins

instance (G : Comp) (a : Nat) : Decidable (C.InLeaf G a) := by unfold InLeaf; infer_instance
instance (G : Comp) (a : Nat) : Decidable (C.OutLeaf G a) := by unfold OutLeaf; infer_instance
instance (G : Comp) (e : Edge) : Decidable (C.InEdge G e) := by unfold InEdge; infer_instance

/-- **The inside part.** -/
def ins (G : Comp) : Part :=
  ⟨{a | C.InLeaf G a}, fun a => if C.InLeaf G a then G.owner a else none, {e | e ∈ G.E ∧ C.InEdge G e}⟩

/-- **The outside part.** -/
def out (G : Comp) : Part :=
  ⟨{a | C.OutLeaf G a}, fun a => if C.OutLeaf G a then G.owner a else none,
    {e | e ∈ G.E ∧ ¬ C.InEdge G e}⟩

/-- **The interface value of a part**: its interface leaves with their owners. -/
def face (x : Part) : Set (Nat × Nat) :=
  {p | p.1 ∈ x.leaves ∧ x.owner p.1 = some p.2 ∧ C.side p.2 = .face}

/-- The interface leaves of a complete structure, with their owners. -/
def faceOf (G : Comp) : Set (Nat × Nat) :=
  {p | p.1 ∈ G.leaves ∧ G.owner p.1 = some p.2 ∧ C.side p.2 = .face}

theorem face_ins (G : Comp) : C.face (C.ins G) = C.faceOf G := by
  ext ⟨a, o⟩
  simp only [face, faceOf, ins, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hl, ho, hs⟩
    rw [if_pos hl] at ho; exact ⟨hl.1, ho, hs⟩
  · rintro ⟨hl, ho, hs⟩
    have hin : C.InLeaf G a := ⟨hl, by rw [C.cls_some ho, hs]; decide⟩
    exact ⟨hin, by rw [if_pos hin]; exact ho, hs⟩

theorem face_out (G : Comp) : C.face (C.out G) = C.faceOf G := by
  ext ⟨a, o⟩
  simp only [face, faceOf, out, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hl, ho, hs⟩
    rw [if_pos hl] at ho; exact ⟨hl.1, ho, hs⟩
  · rintro ⟨hl, ho, hs⟩
    have hout : C.OutLeaf G a := ⟨hl, by rw [C.cls_some ho, hs]; decide⟩
    exact ⟨hout, by rw [if_pos hout]; exact ho, hs⟩

/-- Inside and outside parts of one structure have the same interface value. -/
theorem face_compat (G : Comp) : C.face (C.ins G) = C.face (C.out G) := by
  rw [face_ins, face_out]

/-! ## Disciplined completions and recombination -/

/-- The naming discipline: the name of a leaf determines its side. -/
def Disc (nm : Nat → Side) (G : Comp) : Prop := ∀ a ∈ G.leaves, C.cls G a = nm a

/-- **The family studied**: completions of `R` obeying the naming discipline `nm`. -/
def fam (nm : Nat → Side) : Set Comp := {G | R.Completes G ∧ C.Disc nm G}

/-- **Recombination**: the inside of `G₁` with the outside of `G₂`. -/
def recomb (G₁ G₂ : Comp) : Comp where
  leaves := G₁.leaves.filter (fun a => C.cls G₁ a == .ins) ++
    G₂.leaves.filter (fun a => C.cls G₂ a != .ins)
  owner a := if a ∈ G₁.leaves ∧ C.cls G₁ a = .ins then G₁.owner a else G₂.owner a
  E := G₁.E.filter (fun e => decide (C.InEdge G₁ e)) ++ G₂.E.filter (fun e => !decide (C.InEdge G₂ e))

section Recomb
variable {nm : Nat → Side} {G₁ G₂ : Comp}

theorem mem_recomb_leaves {a : Nat} :
    a ∈ (C.recomb G₁ G₂).leaves ↔
      (a ∈ G₁.leaves ∧ C.cls G₁ a = .ins) ∨ (a ∈ G₂.leaves ∧ C.cls G₂ a ≠ .ins) := by
  simp [recomb, List.mem_append, List.mem_filter]

theorem mem_recomb_E {e : Edge} :
    e ∈ (C.recomb G₁ G₂).E ↔ (e ∈ G₁.E ∧ C.InEdge G₁ e) ∨ (e ∈ G₂.E ∧ ¬ C.InEdge G₂ e) := by
  simp [recomb, List.mem_append, List.mem_filter]

/-- Inside leaves of `G₁` keep their owners. -/
theorem owner_recomb_ins {a : Nat} (ha : a ∈ G₁.leaves) (hc : C.cls G₁ a = .ins) :
    (C.recomb G₁ G₂).owner a = G₁.owner a := by
  simp [recomb, ha, hc]

/-- Non-inside leaves of `G₂` keep their owners (the naming discipline keeps them apart from the
inside leaves of `G₁`). -/
theorem owner_recomb_out (h₁ : C.Disc nm G₁) (h₂ : C.Disc nm G₂) {a : Nat} (ha : a ∈ G₂.leaves)
    (hc : C.cls G₂ a ≠ .ins) : (C.recomb G₁ G₂).owner a = G₂.owner a := by
  have : ¬ (a ∈ G₁.leaves ∧ C.cls G₁ a = .ins) := by
    rintro ⟨h1, h2⟩; apply hc; rw [h₂ a ha, ← h₁ a h1, h2]
  simp only [recomb]; rw [if_neg this]

/-- Interface leaves of `G₁` keep their owners when the interface values agree. -/
theorem owner_recomb_face (hf : C.faceOf G₁ = C.faceOf G₂) (h₁ : C.Disc nm G₁) (h₂ : C.Disc nm G₂)
    {a : Nat} (ha : a ∈ G₁.leaves) (hc : C.cls G₁ a = .face) :
    (C.recomb G₁ G₂).owner a = G₁.owner a ∧ a ∈ G₂.leaves ∧ C.cls G₂ a = .face := by
  obtain ⟨o, ho, hs⟩ := C.owner_of_cls_face hc
  have hmem : (a, o) ∈ C.faceOf G₂ := by rw [← hf]; exact ⟨ha, ho, hs⟩
  obtain ⟨ha2, ho2, -⟩ := hmem
  have hc2 : C.cls G₂ a = .face := by rw [C.cls_some ho2, hs]
  refine ⟨?_, ha2, hc2⟩
  rw [C.owner_recomb_out h₁ h₂ ha2 (by rw [hc2]; decide), ho2, ho]

theorem cls_recomb_ins {a : Nat} (ha : a ∈ G₁.leaves) (hc : C.cls G₁ a = .ins) :
    C.cls (C.recomb G₁ G₂) a = .ins := by
  unfold cls; rw [C.owner_recomb_ins ha hc]; exact hc

theorem cls_recomb_out (h₁ : C.Disc nm G₁) (h₂ : C.Disc nm G₂) {a : Nat} (ha : a ∈ G₂.leaves)
    (hc : C.cls G₂ a ≠ .ins) : C.cls (C.recomb G₁ G₂) a = C.cls G₂ a := by
  unfold cls; rw [C.owner_recomb_out h₁ h₂ ha hc]

/-- **The gluing theorem.** -/
theorem recomb_completes (hG₁ : R.Completes G₁) (hG₂ : R.Completes G₂) (h₁ : C.Disc nm G₁)
    (h₂ : C.Disc nm G₂) (hf : C.faceOf G₁ = C.faceOf G₂) : R.Completes (C.recomb G₁ G₂) where
  edges e he := by
    rcases (C.mem_recomb_E).1 he with ⟨he1, hin⟩ | ⟨he2, hnin⟩
    · have hl := hG₁.edges e he1
      have hs := C.sealed_edge hG₁ he1
      -- each endpoint is inside (kept) or interface (present in `G₂`)
      have side_ok : ∀ a ∈ G₁.leaves, C.cls G₁ a ≠ .out → a ∈ (C.recomb G₁ G₂).leaves := by
        intro a ha hne
        rw [C.mem_recomb_leaves]
        cases hca : C.cls G₁ a with
        | ins => exact Or.inl ⟨ha, rfl⟩
        | face =>
          obtain ⟨-, ha2, hc2⟩ := C.owner_recomb_face hf h₁ h₂ ha hca
          exact Or.inr ⟨ha2, by rw [hc2]; decide⟩
        | out => exact absurd hca hne
      rcases hin with h | h
      · exact ⟨side_ok _ hl.1 (by rw [h]; decide), side_ok _ hl.2 (hs.1 h)⟩
      · exact ⟨side_ok _ hl.1 (hs.2 h), side_ok _ hl.2 (by rw [h]; decide)⟩
    · have hl := hG₂.edges e he2
      simp only [InEdge, not_or] at hnin
      exact ⟨(C.mem_recomb_leaves).2 (Or.inr ⟨hl.1, hnin.1⟩),
        (C.mem_recomb_leaves).2 (Or.inr ⟨hl.2, hnin.2⟩)⟩
  own a ha o ho := by
    rcases (C.mem_recomb_leaves).1 ha with ⟨ha1, hc⟩ | ⟨ha2, hc⟩
    · rw [C.owner_recomb_ins ha1 hc] at ho; exact hG₁.own a ha1 o ho
    · rw [C.owner_recomb_out h₁ h₂ ha2 hc] at ho; exact hG₂.own a ha2 o ho
  pres x hx hu := by
    cases hs : C.side x with
    | ins =>
      obtain ⟨a, ha, hd⟩ := hG₁.pres x hx hu
      have hc := (C.den_side hG₁ ha hd).1 hs
      refine ⟨a, (C.mem_recomb_leaves).2 (Or.inl ⟨ha, hc⟩), ?_⟩
      obtain ⟨o, ho, hxo⟩ := hd
      exact ⟨o, by rw [C.owner_recomb_ins ha hc]; exact ho, hxo⟩
    | out =>
      obtain ⟨a, ha, hd⟩ := hG₂.pres x hx hu
      have hc := (C.den_side hG₂ ha hd).2.1 hs
      have hc' : C.cls G₂ a ≠ .ins := by rw [hc]; decide
      refine ⟨a, (C.mem_recomb_leaves).2 (Or.inr ⟨ha, hc'⟩), ?_⟩
      obtain ⟨o, ho, hxo⟩ := hd
      exact ⟨o, by rw [C.owner_recomb_out h₁ h₂ ha hc']; exact ho, hxo⟩
    | face =>
      obtain ⟨a, ha, hd⟩ := hG₂.pres x hx hu
      have ho := (C.den_side hG₂ ha hd).2.2 hs
      have hc' : C.cls G₂ a ≠ .ins := by rw [C.cls_some ho, hs]; decide
      refine ⟨a, (C.mem_recomb_leaves).2 (Or.inr ⟨ha, hc'⟩), ?_⟩
      obtain ⟨o, ho', hxo⟩ := hd
      exact ⟨o, by rw [C.owner_recomb_out h₁ h₂ ha hc']; exact ho', hxo⟩
  lic e he := by
    rcases (C.mem_recomb_E).1 he with ⟨he1, hin⟩ | ⟨he2, hnin⟩
    · have hl := hG₁.edges e he1
      have hs := C.sealed_edge hG₁ he1
      have keep : ∀ a ∈ G₁.leaves, C.cls G₁ a ≠ .out → (C.recomb G₁ G₂).owner a = G₁.owner a := by
        intro a ha hne
        cases hca : C.cls G₁ a with
        | ins => exact C.owner_recomb_ins ha hca
        | face => exact (C.owner_recomb_face hf h₁ h₂ ha hca).1
        | out => exact absurd hca hne
      have hlic := hG₁.lic e he1
      rcases hin with h | h
      · rw [keep _ hl.1 (by rw [h]; decide), keep _ hl.2 (hs.1 h)]; exact hlic
      · rw [keep _ hl.1 (hs.2 h), keep _ hl.2 (by rw [h]; decide)]; exact hlic
    · have hl := hG₂.edges e he2
      simp only [InEdge, not_or] at hnin
      rw [C.owner_recomb_out h₁ h₂ hl.1 hnin.1, C.owner_recomb_out h₁ h₂ hl.2 hnin.2]
      exact hG₂.lic e he2
  kn e he := by
    obtain ⟨f, hf2, hd1, hd2⟩ := hG₂.kn e he
    have hl2 := hG₂.edges f hf2
    by_cases hin : C.InEdge G₂ f
    · -- the realizing connection of `G₂` crosses into the inside: use `G₁`'s realization
      have hside : C.side e.1 = .ins ∨ C.side e.2 = .ins := by
        rcases hin with h | h
        · obtain ⟨o, ho, hso⟩ := C.owner_of_cls_ins h
          obtain ⟨o', ho', hx⟩ := hd1
          rw [ho] at ho'; cases ho'
          have hoR := R.mem_refs_of_isHolder (hG₂.own f.1 hl2.1 o ho).1
          exact Or.inl (C.ups_ins o hoR hso e.1 hx)
        · obtain ⟨o, ho, hso⟩ := C.owner_of_cls_ins h
          obtain ⟨o', ho', hx⟩ := hd2
          rw [ho] at ho'; cases ho'
          have hoR := R.mem_refs_of_isHolder (hG₂.own f.2 hl2.2 o ho).1
          exact Or.inr (C.ups_ins o hoR hso e.2 hx)
      obtain ⟨g, hg1, he1, he2⟩ := hG₁.kn e he
      have hl1 := hG₁.edges g hg1
      have hs := C.sealed_edge hG₁ hg1
      have hgin : C.InEdge G₁ g := by
        rcases hside with h | h
        · exact Or.inl ((C.den_side hG₁ hl1.1 he1).1 h)
        · exact Or.inr ((C.den_side hG₁ hl1.2 he2).1 h)
      have keep : ∀ a ∈ G₁.leaves, C.cls G₁ a ≠ .out → (C.recomb G₁ G₂).owner a = G₁.owner a := by
        intro a ha hne
        cases hca : C.cls G₁ a with
        | ins => exact C.owner_recomb_ins ha hca
        | face => exact (C.owner_recomb_face hf h₁ h₂ ha hca).1
        | out => exact absurd hca hne
      have hne1 : C.cls G₁ g.1 ≠ .out := by
        rcases hgin with h | h
        · rw [h]; decide
        · exact hs.2 h
      have hne2 : C.cls G₁ g.2 ≠ .out := by
        rcases hgin with h | h
        · exact hs.1 h
        · rw [h]; decide
      refine ⟨g, (C.mem_recomb_E).2 (Or.inl ⟨hg1, hgin⟩), ?_, ?_⟩
      · obtain ⟨o, ho, hx⟩ := he1; exact ⟨o, by rw [keep _ hl1.1 hne1]; exact ho, hx⟩
      · obtain ⟨o, ho, hx⟩ := he2; exact ⟨o, by rw [keep _ hl1.2 hne2]; exact ho, hx⟩
    · simp only [InEdge, not_or] at hin
      refine ⟨f, (C.mem_recomb_E).2 (Or.inr ⟨hf2, by simp only [InEdge, not_or]; exact hin⟩), ?_, ?_⟩
      · obtain ⟨o, ho, hx⟩ := hd1
        exact ⟨o, by rw [C.owner_recomb_out h₁ h₂ hl2.1 hin.1]; exact ho, hx⟩
      · obtain ⟨o, ho, hx⟩ := hd2
        exact ⟨o, by rw [C.owner_recomb_out h₁ h₂ hl2.2 hin.2]; exact ho, hx⟩

theorem recomb_disc (h₁ : C.Disc nm G₁) (h₂ : C.Disc nm G₂) : C.Disc nm (C.recomb G₁ G₂) := by
  intro a ha
  rcases (C.mem_recomb_leaves).1 ha with ⟨ha1, hc⟩ | ⟨ha2, hc⟩
  · rw [C.cls_recomb_ins ha1 hc, ← hc]; exact h₁ a ha1
  · rw [C.cls_recomb_out h₁ h₂ ha2 hc]; exact h₂ a ha2

/-- **The recombination has exactly the inside part of `G₁`.** -/
theorem ins_recomb (hG₁ : R.Completes G₁) (hG₂ : R.Completes G₂) (h₁ : C.Disc nm G₁) (h₂ : C.Disc nm G₂)
    (hf : C.faceOf G₁ = C.faceOf G₂) : C.ins (C.recomb G₁ G₂) = C.ins G₁ := by
  -- membership of the inside part's leaves
  have hleaf : ∀ a, C.InLeaf (C.recomb G₁ G₂) a ↔ C.InLeaf G₁ a := by
    intro a
    constructor
    · rintro ⟨ha, hc⟩
      rcases (C.mem_recomb_leaves).1 ha with ⟨ha1, hc1⟩ | ⟨ha2, hc2⟩
      · exact ⟨ha1, by rw [hc1]; decide⟩
      · rw [C.cls_recomb_out h₁ h₂ ha2 hc2] at hc
        -- an interface leaf of `G₂` is an interface leaf of `G₁`
        have hface : C.cls G₂ a = .face := by
          cases h : C.cls G₂ a with
          | ins => exact absurd h hc2
          | out => exact absurd h hc
          | face => rfl
        obtain ⟨o, ho, hs⟩ := C.owner_of_cls_face hface
        have : (a, o) ∈ C.faceOf G₁ := by rw [hf]; exact ⟨ha2, ho, hs⟩
        obtain ⟨ha1, ho1, -⟩ := this
        exact ⟨ha1, by rw [C.cls_some ho1, hs]; decide⟩
    · rintro ⟨ha, hc⟩
      cases hca : C.cls G₁ a with
      | ins => exact ⟨(C.mem_recomb_leaves).2 (Or.inl ⟨ha, hca⟩), by rw [C.cls_recomb_ins ha hca]; decide⟩
      | face =>
        obtain ⟨ho, ha2, hc2⟩ := C.owner_recomb_face hf h₁ h₂ ha hca
        refine ⟨(C.mem_recomb_leaves).2 (Or.inr ⟨ha2, by rw [hc2]; decide⟩), ?_⟩
        unfold cls; rw [ho]; unfold cls at hca; rw [hca]; decide
      | out => exact absurd hca hc
  have hown : ∀ a, C.InLeaf G₁ a → (C.recomb G₁ G₂).owner a = G₁.owner a := by
    rintro a ⟨ha, hc⟩
    cases hca : C.cls G₁ a with
    | ins => exact C.owner_recomb_ins ha hca
    | face => exact (C.owner_recomb_face hf h₁ h₂ ha hca).1
    | out => exact absurd hca hc
  have hcls : ∀ a, C.InLeaf G₁ a → C.cls (C.recomb G₁ G₂) a = C.cls G₁ a := by
    intro a h; unfold cls; rw [hown a h]
  apply Part.ext'
  · ext a; exact hleaf a
  · funext a
    simp only [ins]
    by_cases h : C.InLeaf G₁ a
    · rw [if_pos ((hleaf a).2 h), if_pos h, hown a h]
    · rw [if_neg (fun h' => h ((hleaf a).1 h')), if_neg h]
  · ext e
    simp only [ins, Set.mem_setOf_eq]
    constructor
    · rintro ⟨he, hin⟩
      rcases (C.mem_recomb_E).1 he with ⟨he1, hin1⟩ | ⟨he2, hnin⟩
      · exact ⟨he1, hin1⟩
      · exfalso
        have hl := hG₂.edges e he2
        simp only [InEdge, not_or] at hnin
        rcases hin with h | h
        · rw [C.cls_recomb_out h₁ h₂ hl.1 hnin.1] at h; exact hnin.1 h
        · rw [C.cls_recomb_out h₁ h₂ hl.2 hnin.2] at h; exact hnin.2 h
    · rintro ⟨he, hin⟩
      refine ⟨(C.mem_recomb_E).2 (Or.inl ⟨he, hin⟩), ?_⟩
      have hl := hG₁.edges e he
      have hs := C.sealed_edge hG₁ he
      rcases hin with h | h
      · left; rw [hcls _ ⟨hl.1, by rw [h]; decide⟩]; exact h
      · right; rw [hcls _ ⟨hl.2, by rw [h]; decide⟩]; exact h

/-- **The recombination has exactly the outside part of `G₂`.** -/
theorem out_recomb (hG₁ : R.Completes G₁) (hG₂ : R.Completes G₂) (h₁ : C.Disc nm G₁) (h₂ : C.Disc nm G₂)
    (hf : C.faceOf G₁ = C.faceOf G₂) : C.out (C.recomb G₁ G₂) = C.out G₂ := by
  have hleaf : ∀ a, C.OutLeaf (C.recomb G₁ G₂) a ↔ C.OutLeaf G₂ a := by
    intro a
    constructor
    · rintro ⟨ha, hc⟩
      rcases (C.mem_recomb_leaves).1 ha with ⟨ha1, hc1⟩ | ⟨ha2, hc2⟩
      · rw [C.cls_recomb_ins ha1 hc1] at hc; exact absurd rfl hc
      · exact ⟨ha2, hc2⟩
    · rintro ⟨ha, hc⟩
      exact ⟨(C.mem_recomb_leaves).2 (Or.inr ⟨ha, hc⟩), by rw [C.cls_recomb_out h₁ h₂ ha hc]; exact hc⟩
  apply Part.ext'
  · ext a; exact hleaf a
  · funext a
    simp only [out]
    by_cases h : C.OutLeaf G₂ a
    · rw [if_pos ((hleaf a).2 h), if_pos h, C.owner_recomb_out h₁ h₂ h.1 h.2]
    · rw [if_neg (fun h' => h ((hleaf a).1 h')), if_neg h]
  · ext e
    simp only [out, Set.mem_setOf_eq]
    constructor
    · rintro ⟨he, hnin⟩
      rcases (C.mem_recomb_E).1 he with ⟨he1, hin1⟩ | ⟨he2, hnin2⟩
      · exfalso; apply hnin
        have hl := hG₁.edges e he1
        rcases hin1 with h | h
        · left; exact C.cls_recomb_ins hl.1 h
        · right; exact C.cls_recomb_ins hl.2 h
      · exact ⟨he2, hnin2⟩
    · rintro ⟨he, hnin⟩
      refine ⟨(C.mem_recomb_E).2 (Or.inr ⟨he, hnin⟩), ?_⟩
      have hl := hG₂.edges e he
      have hn := hnin
      simp only [InEdge, not_or] at hn
      simp only [InEdge, not_or]
      rw [C.cls_recomb_out h₁ h₂ hl.1 hn.1, C.cls_recomb_out h₁ h₂ hl.2 hn.2]
      exact hn

end Recomb

/-! ## Amalgamation and its consequences -/

/-- The readouts of the disciplined family. -/
def pre (nm : Nat → Side) : Cascade.Assembly.PreSurgery (C.fam nm) Part Part (Set (Nat × Nat)) where
  ins := C.ins
  out := C.out
  ι := C.face
  κ := C.face
  compat m _ := C.face_compat m

/-- **Amalgamation, derived from the constructors.** -/
theorem amalg (nm : Nat → Side) : Cascade.Assembly.Amalg (C.pre nm) := by
  rintro G₁ ⟨hG₁, h₁⟩ G₂ ⟨hG₂, h₂⟩ he
  have hf : C.faceOf G₁ = C.faceOf G₂ := by
    have := he; simp only [pre, face_ins, face_out] at this; exact this
  exact ⟨C.recomb G₁ G₂, ⟨C.recomb_completes hG₁ hG₂ h₁ h₂ hf, C.recomb_disc h₁ h₂⟩,
    C.ins_recomb hG₁ hG₂ h₁ h₂ hf, C.out_recomb hG₁ hG₂ h₁ h₂ hf⟩

/-- **Interface locality** of every inside question under every inside and outside evidence. -/
theorem field_local {A : Type} (nm : Nat → Side) (q : Part → A) (i o : Part → Prop) :
    Field (restrict (C.fam nm) (fun G => i (C.ins G) ∧ o (C.out G))) (q ∘ C.ins) =
      ⋃ v ∈ {v | ∃ G ∈ C.fam nm, o (C.out G) ∧ C.face (C.out G) = v},
        Field (restrict (C.fam nm) (fun G => i (C.ins G) ∧ C.face (C.ins G) = v)) (q ∘ C.ins) :=
  Cascade.Assembly.field_of_amalg (C.pre nm) (C.amalg nm) q i o

/-- **The family is the fibre product of its parts over interface values.** -/
theorem fibre_product (nm : Nat → Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      Cascade.Assembly.join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y) := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Cascade.Assembly.join, Set.mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨G, hG, rfl, rfl⟩; exact ⟨⟨G, hG, rfl⟩, ⟨G, hG, rfl⟩, C.face_compat G⟩
  · rintro ⟨⟨G₁, hG₁, rfl⟩, ⟨G₂, hG₂, rfl⟩, he⟩
    obtain ⟨G, hG, e1, e2⟩ := C.amalg nm G₁ hG₁ G₂ hG₂ he
    exact ⟨G, hG, e1, e2⟩

/-- Every leaf is in one of the two parts, and its owner is read there. -/
theorem owner_of_parts (G : Comp) {a : Nat} (ha : a ∈ G.leaves) :
    G.owner a = (C.ins G).owner a ∨ G.owner a = (C.out G).owner a := by
  by_cases h : C.cls G a = .out
  · right; simp only [out]; rw [if_pos ⟨ha, by rw [h]; decide⟩]
  · left; simp only [ins]; rw [if_pos ⟨ha, h⟩]

theorem leaf_iff_parts (G : Comp) (a : Nat) :
    a ∈ G.leaves ↔ a ∈ (C.ins G).leaves ∨ a ∈ (C.out G).leaves := by
  simp only [ins, out, Set.mem_setOf_eq, InLeaf, OutLeaf]
  constructor
  · intro ha
    by_cases h : C.cls G a = .out
    · exact Or.inr ⟨ha, by rw [h]; decide⟩
    · exact Or.inl ⟨ha, h⟩
  · rintro (⟨ha, -⟩ | ⟨ha, -⟩) <;> exact ha

theorem edge_iff_parts (G : Comp) (e : Edge) : e ∈ G.E ↔ e ∈ (C.ins G).E ∨ e ∈ (C.out G).E := by
  simp only [ins, out, Set.mem_setOf_eq]
  by_cases h : C.InEdge G e <;> simp [h]

/-- **Every route question is a function of the two parts.** -/
theorem ans_of_parts {G G' : Comp} (hi : C.ins G = C.ins G') (ho : C.out G = C.out G')
    (hG : R.Completes G) (hG' : R.Completes G') (S T : List Nat) (ℓ : Nat) :
    R.Ans G S T ℓ ↔ R.Ans G' S T ℓ := by
  have hE : ∀ e, e ∈ G.E ↔ e ∈ G'.E := by
    intro e; rw [C.edge_iff_parts G, C.edge_iff_parts G', hi, ho]
  have hL : ∀ a, a ∈ G.leaves ↔ a ∈ G'.leaves := by
    intro a; rw [C.leaf_iff_parts G, C.leaf_iff_parts G', hi, ho]
  have hO : ∀ a ∈ G'.leaves, G.owner a = G'.owner a := by
    intro a ha'
    have ha := (hL a).2 ha'
    have hin : ∀ b, (C.ins G).owner b = (C.ins G').owner b := fun b => by rw [hi]
    have hout : ∀ b, (C.out G).owner b = (C.out G').owner b := fun b => by rw [ho]
    -- the owner is read in the same part on both sides
    by_cases h : C.cls G a = .out
    · have e1 : G.owner a = (C.out G).owner a := by simp only [out]; rw [if_pos ⟨ha, by rw [h]; decide⟩]
      have hmem : a ∈ (C.out G').leaves := by rw [← ho]; exact ⟨ha, by rw [h]; decide⟩
      have e2 : G'.owner a = (C.out G').owner a := by
        simp only [out]; rw [if_pos (show C.OutLeaf G' a from hmem)]
      rw [e1, e2, hout]
    · have e1 : G.owner a = (C.ins G).owner a := by simp only [ins]; rw [if_pos ⟨ha, h⟩]
      have hmem : a ∈ (C.ins G').leaves := by rw [← hi]; exact ⟨ha, h⟩
      have e2 : G'.owner a = (C.ins G').owner a := by
        simp only [ins]; rw [if_pos (show C.InLeaf G' a from hmem)]
      rw [e1, e2, hin]
  unfold Ans
  have step : RouteP G.E (fun a => ∃ x ∈ S, R.den G x a) (fun c => ∃ y ∈ T, R.den G y c) ℓ ↔
      RouteP G'.E (fun a => ∃ x ∈ S, R.den G x a) (fun c => ∃ y ∈ T, R.den G y c) ℓ :=
    ⟨RouteP.map id (fun e he => by simpa using (hE e).1 he) (fun _ h => h) (fun _ h => h),
     RouteP.map id (fun e he => by simpa using (hE e).2 he) (fun _ h => h) (fun _ h => h)⟩
  rw [step]
  have hden : ∀ x a, a ∈ G'.leaves → (R.den G x a ↔ R.den G' x a) := by
    intro x a ha; unfold den; rw [hO a ha]
  exact RouteP.congr_on hG'.edges (fun a ha => by
      constructor
      · rintro ⟨x, hx, hd⟩; exact ⟨x, hx, (hden x a ha).1 hd⟩
      · rintro ⟨x, hx, hd⟩; exact ⟨x, hx, (hden x a ha).2 hd⟩)
    (fun c hc => by
      constructor
      · rintro ⟨y, hy, hd⟩; exact ⟨y, hy, (hden y c hc).1 hd⟩
      · rintro ⟨y, hy, hd⟩; exact ⟨y, hy, (hden y c hc).2 hd⟩)

/-! ## Isolation: no interface referent -/

/-- With no interface referent the interface value is empty for every completion. -/
theorem faceOf_empty_of_no_face (hno : ∀ x ∈ R.refs, C.side x ≠ .face) {G : Comp}
    (hG : R.Completes G) : C.faceOf G = ∅ := by
  ext ⟨a, o⟩
  simp only [faceOf, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro ha ho hs
  exact hno o (R.mem_refs_of_isHolder (hG.own a ha o ho).1) hs

/-- **Isolated pieces assemble as a product**: with no interface referent, the inside field under
any satisfiable outside evidence is the inside field without it. -/
theorem isolated_product {A : Type} (nm : Nat → Side) (hno : ∀ x ∈ R.refs, C.side x ≠ .face)
    (q : Part → A) (i o : Part → Prop) (hsat : ∃ G ∈ C.fam nm, o (C.out G)) :
    Field (restrict (C.fam nm) (fun G => i (C.ins G) ∧ o (C.out G))) (q ∘ C.ins) =
      Field (restrict (C.fam nm) (fun G => i (C.ins G))) (q ∘ C.ins) := by
  rw [C.field_local nm q i o]
  obtain ⟨G₀, hG₀, ho₀⟩ := hsat
  have hz : ∀ G ∈ C.fam nm, C.face (C.ins G) = ∅ := fun G hG => by
    rw [face_ins]; exact C.faceOf_empty_of_no_face hno hG.1
  have hz' : C.face (C.out G₀) = ∅ := by rw [← face_compat]; exact hz G₀ hG₀
  ext a
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, Field, Set.mem_image, restrict]
  constructor
  · rintro ⟨v, -, G, ⟨hG, hi, -⟩, rfl⟩; exact ⟨G, ⟨hG, hi⟩, rfl⟩
  · rintro ⟨G, ⟨hG, hi⟩, rfl⟩
    exact ⟨∅, ⟨G₀, hG₀, ho₀, hz'⟩, G, ⟨hG, hi, hz G hG⟩, rfl⟩

/-- **Settled interface points carry a constant interface value**: if every interface referent is
a settled point, every completion has exactly the interface leaves `h` owned by `h`.  (This is the
interface of `Form.Pres.GlueOK`; with constant interface value the field equation reduces to the
product form, as in `isolated_product`.) -/
theorem face_const_of_points (hpt : ∀ x ∈ R.refs, C.side x = .face → R.isPoint x = true ∧ x ∉ R.unsettled)
    {G : Comp} (hG : R.Completes G) :
    C.faceOf G = {p | p.1 = p.2 ∧ p.2 ∈ R.refs ∧ C.side p.2 = .face} := by
  ext ⟨a, o⟩
  simp only [faceOf, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ha, ho, hs⟩
    have hown := hG.own a ha o ho
    have hoR := R.mem_refs_of_isHolder hown.1
    exact ⟨hown.2 (hpt o hoR hs).1, hoR, hs⟩
  · rintro ⟨rfl, hoR, hs⟩
    obtain ⟨b, hb, hd⟩ := hG.pres a hoR (hpt a hoR hs).2
    have ho := (C.den_side hG hb hd).2.2 hs
    have hb' : b = a := (hG.own b hb a ho).2 (hpt a hoR hs).1
    subst hb'
    exact ⟨hb, ho, hs⟩

end Cut


/-! ## Normalization: the disciplined family loses no route answer -/

namespace Cut
variable {R : Pres} (C : Cut R)

/-- The side code of a leaf class. -/
def code : Side → Nat
  | .ins => 0
  | .face => 1
  | .out => 2

/-- The **standard naming** above a bound `N`: names below `N` are read as referents (their side),
names `N + 3k + c` carry side code `c`. -/
def stdName (N : Nat) (b : Nat) : Side :=
  if b < N then C.side b else
    match (b - N) % 3 with
    | 0 => .ins
    | 1 => .face
    | _ => .out

/-- Whether a leaf is owned by a point (and so must keep its name). -/
def pointOwned (R : Pres) (G : Comp) (a : Nat) : Bool :=
  match G.owner a with
  | some o => R.isPoint o
  | none => false

/-- The normalizing renaming: point-owned leaves keep their names; every other leaf `a` moves to
`N + 3a + code (cls a)`. -/
def normρ (N : Nat) (G : Comp) (a : Nat) : Nat :=
  if pointOwned R G a then a else N + 3 * a + code (C.cls G a)

/-- Its inverse on the renamed leaves. -/
def normι (N : Nat) (b : Nat) : Nat := if b < N then b else (b - N) / 3

theorem code_lt (s : Side) : code s < 3 := by cases s <;> decide

/-- **Normalization.**  If `N` exceeds every referent, every completion has an admissible renaming
into the disciplined family of the standard naming, with the same route answers. -/
theorem normalize {N : Nat} (hN : ∀ x ∈ R.refs, x < N) {G : Comp} (hG : R.Completes G) :
    RenameOK R G (C.normρ N G) (normι N) ∧
      C.Disc (C.stdName N) (rename (C.normρ N G) (normι N) G) ∧
      R.Completes (rename (C.normρ N G) (normι N) G) ∧
      ∀ S T ℓ, R.Ans (rename (C.normρ N G) (normι N) G) S T ℓ ↔ R.Ans G S T ℓ := by
  have hpt : ∀ a ∈ G.leaves, pointOwned R G a = true → a < N := by
    intro a ha hp
    unfold pointOwned at hp
    cases ho : G.owner a with
    | none => rw [ho] at hp; cases hp
    | some o =>
      rw [ho] at hp
      have := (hG.own a ha o ho).2 hp; subst this
      exact hN a (R.mem_refs_of_isHolder (hG.own a ha a ho).1)
  have hok : RenameOK R G (C.normρ N G) (normι N) := by
    refine ⟨fun a ha => ?_, fun a ha o ho hp => ?_⟩
    · unfold normρ normι
      by_cases hp : pointOwned R G a = true
      · rw [if_pos hp, if_pos (hpt a ha hp)]
      · rw [if_neg hp]
        have hc := code_lt (C.cls G a)
        rw [if_neg (by omega)]
        omega
    · unfold normρ
      have : pointOwned R G a = true := by unfold pointOwned; rw [ho]; exact hp
      rw [if_pos this]
  refine ⟨hok, ?_, rename_completes hG hok, fun S T ℓ => ans_rename hG hok S T ℓ⟩
  intro b hb
  simp only [rename, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have hcls : C.cls (rename (C.normρ N G) (normι N) G) (C.normρ N G a) = C.cls G a := by
    unfold cls rename; simp only; rw [hok.inv a ha]
  rw [hcls]
  unfold normρ stdName
  by_cases hp : pointOwned R G a = true
  · rw [if_pos hp, if_pos (hpt a ha hp)]
    unfold pointOwned at hp
    cases ho : G.owner a with
    | none => rw [ho] at hp; cases hp
    | some o =>
      rw [ho] at hp
      have := (hG.own a ha o ho).2 hp; subst this
      rw [C.cls_some ho]
  · rw [if_neg hp]
    rw [if_neg (by omega)]
    have : (N + 3 * a + code (C.cls G a) - N) % 3 = code (C.cls G a) := by
      have hc := code_lt (C.cls G a); omega
    rw [this]
    cases C.cls G a <;> rfl

/-- **The disciplined family loses no route answer**: every route answer of some completion is the
route answer of some disciplined completion of the standard naming. -/
theorem routes_of_disc {N : Nat} (hN : ∀ x ∈ R.refs, x < N) (S T : List Nat) (ℓ : Nat) :
    {b | ∃ G, R.Completes G ∧ (R.Ans G S T ℓ ↔ b = true)} =
      {b | ∃ G ∈ C.fam (C.stdName N), (R.Ans G S T ℓ ↔ b = true)} := by
  ext b; constructor
  · rintro ⟨G, hG, hb⟩
    obtain ⟨-, hd, hc, ha⟩ := C.normalize hN hG
    exact ⟨_, ⟨hc, hd⟩, (ha S T ℓ).trans hb⟩
  · rintro ⟨G, ⟨hG, -⟩, hb⟩; exact ⟨G, hG, hb⟩

end Cut

/-! ## Discriminating cases on actual presentations -/

namespace Unsettled

/-- Inside piece: a point `1` with a closed boundary, licensed to connect to the interface
holder `3`.  Interface `3`: an **open, unsettled** holder. -/
def P : Pres := ⟨[1, 3], [], [3], [1], [3], [], [(1, 3)], []⟩
/-- Outside piece: a point `2`, licensed to connect to `3`. -/
def Q : Pres := ⟨[2, 3], [], [3], [], [3], [], [(2, 3)], []⟩
/-- The glued presentation. -/
def R : Pres := P.glue Q

def side (x : Nat) : Side := if x = 1 then .ins else if x = 3 then .face else .out

/-- The cut, checked on the declarations. -/
def C : Cut R where
  side := side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

/-- The naming discipline: points name themselves; inside leaves are `≡ 1`, interface leaves
`≡ 0` and outside leaves `≡ 2` modulo 3, above the referents. -/
def nm (a : Nat) : Side :=
  if a = 1 then .ins else if a = 2 then .out else if a = 3 then .face else
  if a % 3 = 1 then .ins else if a % 3 = 0 then .face else .out

/-- A completion in which the inside point connects to an interface leaf `6`. -/
def Gyes : Comp := ⟨[1, 2, 6], fun a => if a = 1 then some 1 else if a = 2 then some 2 else
  if a = 6 then some 3 else none, [(1, 6)]⟩
/-- A completion with no interface leaf. -/
def Gno : Comp := ⟨[1, 2], fun a => if a = 1 then some 1 else if a = 2 then some 2 else none, []⟩

theorem Gyes_completes : R.Completes Gyes := (R.completesB_iff Gyes).1 (by decide)
theorem Gno_completes : R.Completes Gno := (R.completesB_iff Gno).1 (by decide)

theorem Gyes_disc : C.Disc nm Gyes := by
  intro a ha; simp only [Gyes, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> decide
theorem Gno_disc : C.Disc nm Gno := by
  intro a ha; simp only [Gno, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide

/-- The inside question: does the inside point connect to an interface leaf? -/
def touches (x : Cut.Part) : Prop := ∃ e ∈ x.E, e.1 = 1 ∧ ∃ o, x.owner e.2 = some o ∧ side o = .face

/-- Outside evidence: the outside part carries no interface leaf. -/
def noFace (y : Cut.Part) : Prop := C.face y = ∅

theorem touches_Gyes : touches (C.ins Gyes) := by
  refine ⟨(1, 6), ?_, rfl, 3, ?_, by decide⟩
  · simp only [Cut.ins, Set.mem_setOf_eq]; exact ⟨by decide, Or.inl (by decide)⟩
  · simp only [Cut.ins]; rw [if_pos ⟨by decide, by decide⟩]; rfl

theorem not_touches_Gno : ¬ touches (C.ins Gno) := by
  rintro ⟨e, ⟨he, -⟩, -⟩; simp [Gno] at he

theorem noFace_Gno : noFace (C.out Gno) := by
  unfold noFace; rw [Cut.face_out]
  ext ⟨a, o⟩; simp only [Cut.faceOf, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro ha ho hs
  simp only [Gno, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [Gno] at ho <;> subst ho <;> exact absurd hs (by decide)

/-- **Coupling through an open interface.**  Without outside evidence the inside question is open
(both answers occur); under the outside evidence "no interface leaf" it is determined `False`. -/
theorem coupled_field_changes :
    (∃ G ∈ C.fam nm, touches (C.ins G)) ∧ (∃ G ∈ C.fam nm, ¬ touches (C.ins G)) ∧
      ∀ G ∈ C.fam nm, noFace (C.out G) → ¬ touches (C.ins G) := by
  refine ⟨⟨Gyes, ⟨Gyes_completes, Gyes_disc⟩, touches_Gyes⟩,
    ⟨Gno, ⟨Gno_completes, Gno_disc⟩, not_touches_Gno⟩, ?_⟩
  rintro G ⟨hG, -⟩ hno ⟨e, ⟨he, hin⟩, h1, o, ho, hs⟩
  -- the touched interface leaf is an interface leaf of `G`, hence of the outside part
  have hl := hG.edges e he
  have hin2 : C.InLeaf G e.2 := by
    by_cases h : C.InLeaf G e.2
    · exact h
    · simp only [Cut.ins] at ho; rw [if_neg h] at ho; cases ho
  simp only [Cut.ins] at ho; rw [if_pos hin2] at ho
  have hmem : (e.2, o) ∈ C.face (C.out G) := by
    rw [Cut.face_out]; exact ⟨hl.2, ho, hs⟩
  unfold noFace at hno; rw [hno] at hmem; exact hmem

/-- **Empty compatibility.**  The inside evidence "touches an interface leaf" and the outside
evidence "no interface leaf" are each satisfiable, but no completion satisfies both. -/
theorem empty_compatibility :
    (∃ G ∈ C.fam nm, touches (C.ins G)) ∧ (∃ G ∈ C.fam nm, noFace (C.out G)) ∧
      ¬ ∃ G ∈ C.fam nm, touches (C.ins G) ∧ noFace (C.out G) := by
  refine ⟨⟨Gyes, ⟨Gyes_completes, Gyes_disc⟩, touches_Gyes⟩,
    ⟨Gno, ⟨Gno_completes, Gno_disc⟩, noFace_Gno⟩, ?_⟩
  rintro ⟨G, hG, ht, hn⟩
  exact coupled_field_changes.2.2 G hG hn ht

/-- An anchored variant: the inside piece *knows* a connection from `1` to the interface holder. -/
def Pa : Pres := ⟨[1, 3], [], [3], [1], [3], [(1, 3)], [(1, 3)], []⟩
def Ra : Pres := Pa.glue Q

def Ca : Cut Ra where
  side := side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

/-- **An anchored inside forces interface presence across the cut**: although the interface holder
is unsettled, every completion has an interface leaf, so the outside evidence "no interface leaf"
leaves no admissible completion. -/
theorem anchored_forces_face :
    ∀ G, Ra.Completes G → Ca.faceOf G ≠ ∅ := by
  intro G hG hz
  obtain ⟨f, hf, -, ⟨o, ho, hx⟩⟩ := hG.kn (1, 3) (by decide)
  have hl := hG.edges f hf
  have hoR := Ra.mem_refs_of_isHolder (hG.own f.2 hl.2 o ho).1
  have hsx : side 3 = .face := by decide
  have : o = 3 := (Ca.face_bottom o hoR 3 hx hsx).symm
  subst this
  have hmem : (f.2, 3) ∈ Ca.faceOf G := ⟨hl.2, ho, hsx⟩
  rw [hz] at hmem; exact hmem

end Unsettled

/-! ## The scope of interface locality for route questions

Two inside points with closed boundaries, an open unsettled interface holder, an outside point.  Two
disciplined completions have the same inside part and the same interface value and differ only in
outside connections between interface leaves; the inside-to-inside route question differs. -/

namespace Reentry

/-- Inside piece: points `1`, `4` with closed boundaries, licensed to the interface `3` and back. -/
def P : Pres := ⟨[1, 4, 3], [], [3], [1, 4], [3], [], [(1, 3), (3, 4)], []⟩
/-- Outside piece: point `2`, open unsettled interface `3`. -/
def Q : Pres := ⟨[2, 3], [], [3], [], [3], [], [(2, 3), (3, 2)], []⟩
def R : Pres := P.glue Q

def side (x : Nat) : Side := if x = 1 ∨ x = 4 then .ins else if x = 3 then .face else .out

def C : Cut R where
  side := side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

def nm (a : Nat) : Side :=
  if a = 1 ∨ a = 4 then .ins else if a = 2 then .out else if a = 3 then .face else
  if a % 3 = 1 then .ins else if a % 3 = 0 then .face else .out

def own (a : Nat) : Option Nat :=
  if a = 1 then some 1 else if a = 4 then some 4 else if a = 2 then some 2 else
  if a = 6 ∨ a = 9 then some 3 else none

/-- Route `1 → 6 → 2 → 9 → 4` (through the outside). -/
def G1 : Comp := ⟨[1, 4, 2, 6, 9], own, [(1, 6), (6, 2), (2, 9), (9, 4)]⟩
/-- Same inside part; the outside connections are missing. -/
def G2 : Comp := ⟨[1, 4, 2, 6, 9], own, [(1, 6), (9, 4)]⟩

theorem G1_completes : R.Completes G1 := (R.completesB_iff G1).1 (by decide)
theorem G2_completes : R.Completes G2 := (R.completesB_iff G2).1 (by decide)

theorem G1_disc : C.Disc nm G1 := by
  intro a ha; simp only [G1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
theorem G2_disc : C.Disc nm G2 := by
  intro a ha; simp only [G2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide

theorem G1_fam : G1 ∈ C.fam nm := ⟨G1_completes, G1_disc⟩
theorem G2_fam : G2 ∈ C.fam nm := ⟨G2_completes, G2_disc⟩

/-- The two completions have the same inside part. -/
theorem same_ins : C.ins G1 = C.ins G2 := by
  apply Cut.Part.ext'
  · rfl
  · rfl
  · ext e
    simp only [Cut.ins, Set.mem_setOf_eq]
    constructor
    · rintro ⟨he, hin⟩
      simp only [G1, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨by decide, hin⟩
      · exact absurd hin (by decide)
      · exact absurd hin (by decide)
      · exact ⟨by decide, hin⟩
    · rintro ⟨he, hin⟩
      simp only [G2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by decide, hin⟩
      · exact ⟨by decide, hin⟩

/-- …and the same interface value. -/
theorem same_face : C.faceOf G1 = C.faceOf G2 := rfl

theorem route_G1 : R.Ans G1 [1] [4] 4 := (R.ansB_iff G1_completes [1] [4] 4).1 (by decide)
theorem no_route_G2 : ¬ R.Ans G2 [1] [4] 4 := fun h =>
  absurd ((R.ansB_iff G2_completes [1] [4] 4).2 h) (by decide)

/-- **Refutation of the implicature "only questions joining both sides fail to be one-sided":**
a route question between two *inside* referents is not a function of the inside part, even on the
disciplined family and with equal interface values. -/
theorem inside_route_not_inside_question :
    G1 ∈ C.fam nm ∧ G2 ∈ C.fam nm ∧ C.ins G1 = C.ins G2 ∧ C.faceOf G1 = C.faceOf G2 ∧
      R.Ans G1 [1] [4] 4 ∧ ¬ R.Ans G2 [1] [4] 4 :=
  ⟨G1_fam, G2_fam, same_ins, same_face, route_G1, no_route_G2⟩

/-- Consequently no `q : Part → Prop` with `q ∘ C.ins` equal to this route question exists on
`fam nm`, so `field_local` cannot be applied to it. -/
theorem no_inside_factorization :
    ¬ ∃ q : Cut.Part → Prop, ∀ G ∈ C.fam nm, (q (C.ins G) ↔ R.Ans G [1] [4] 4) := by
  rintro ⟨q, hq⟩
  have a : q (C.ins G1) := (hq G1 G1_fam).2 route_G1
  rw [same_ins] at a
  exact no_route_G2 ((hq G2 G2_fam).1 a)

-- `Form.Pres.ask` on this presentation: the inside-to-inside route is underdetermined
example : R.ask [1] [4] 4 = .underdetermined := by decide

end Reentry

/-! ## Saturation, isolation and the premises of a cut

* `Unsaturated.amalg_but_no_saturation`: on `Unsettled`, amalgamation holds while neither saturation of the triple
  (inside readout, interface value, outside readout) holds — saturation quantifies over every `Comp`, so the
  local sufficient conditions of `Cascade.Relational` never deliver the amalgamation instance.
* `Isolated.isolated_instance`: a concrete cut with no interface referent and a satisfiable outside evidence, on
  which `Cut.isolated_product` applies.
* `CutPremises.sealing_broken`: removing the closed boundary of the inside point breaks `sealed_ext`;
  `CutPremises.settled_forces_face`: with the interface holder settled, every completion has an interface leaf. -/

namespace Unsaturated
open Form Form.Pres Form.Pres.Open Cascade.Assembly Cascade.Relational

/-- The empty structure: not a completion (the settled points are absent). -/
def E0 : Comp := ⟨[], fun _ => none, []⟩

theorem E0_not : ¬ Unsettled.R.Completes E0 := fun h => absurd ((Unsettled.R.completesB_iff E0).2 h) (by decide)

theorem val_E0 : val (Unsettled.C.pre Unsettled.nm) E0 = ∅ := by
  show Unsettled.C.face (Unsettled.C.ins E0) = ∅
  rw [Cut.face_ins]; ext ⟨a, o⟩; simp [Cut.faceOf, E0]

theorem val_Gno : val (Unsettled.C.pre Unsettled.nm) Unsettled.Gno = ∅ := by
  show Unsettled.C.face (Unsettled.C.ins Unsettled.Gno) = ∅
  rw [Cut.face_compat]; exact Unsettled.noFace_Gno

theorem Gno_fam : Unsettled.Gno ∈ Unsettled.C.fam Unsettled.nm := ⟨Unsettled.Gno_completes, Unsettled.Gno_disc⟩

theorem amalg_but_no_saturation :
    Amalg (Unsettled.C.pre Unsettled.nm) ∧
      ¬ RightSat (val (Unsettled.C.pre Unsettled.nm)) (outRel (Unsettled.C.pre Unsettled.nm)) ∧
      ¬ LeftSat (insRel (Unsettled.C.pre Unsettled.nm)) (val (Unsettled.C.pre Unsettled.nm)) := by
  refine ⟨Unsettled.C.amalg Unsettled.nm, fun h => ?_, fun h => ?_⟩
  · have := h E0 Unsettled.Gno (Unsettled.C.out Unsettled.Gno) (val_E0.trans val_Gno.symm) ⟨Gno_fam, rfl⟩
    exact E0_not this.1.1
  · have := h (Unsettled.C.ins Unsettled.Gno) Unsettled.Gno E0 ⟨Gno_fam, rfl⟩ (val_Gno.trans val_E0.symm)
    exact E0_not this.1.1

end Unsaturated

namespace Isolated
open Form Form.Pres Form.Pres.Open Cascade.Answer Cascade.Family

/-- Inside: closed point `1`; outside: point `2`; no interface referent. -/
def R : Pres := ⟨[1, 2], [], [], [1], [], [], [], []⟩
def side (x : Nat) : Side := if x = 1 then .ins else .out

def C : Cut R where
  side := side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

def nm (a : Nat) : Side := if a = 1 then .ins else .out

def G : Comp := ⟨[1, 2], fun a => if a = 1 then some 1 else if a = 2 then some 2 else none, [(2, 2)]⟩

theorem G_fam : G ∈ C.fam nm := ⟨(R.completesB_iff G).1 (by decide), by
  intro a ha; simp only [G, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide⟩

/-- Outside evidence: the outside part has a connection (satisfiable, by `G`). -/
def hasEdge (y : Cut.Part) : Prop := ∃ e, e ∈ y.E

theorem isolated_instance (q : Cut.Part → Bool) (i : Cut.Part → Prop) :
    Field (restrict (C.fam nm) (fun G => i (C.ins G) ∧ hasEdge (C.out G))) (q ∘ C.ins) =
      Field (restrict (C.fam nm) (fun G => i (C.ins G))) (q ∘ C.ins) :=
  C.isolated_product nm (by decide) q i hasEdge
    ⟨G, G_fam, (2, 2), by simp only [Cut.out, Set.mem_setOf_eq]; exact ⟨by decide, by decide⟩⟩

end Isolated

namespace CutPremises
open Form Form.Pres Form.Pres.Open

/-- `Unsettled.P` without the closed boundary of `1`. -/
def P' : Pres := ⟨[1, 3], [], [3], [], [3], [], [(1, 3)], []⟩
def R' : Pres := P'.glue Unsettled.Q

theorem sealing_broken :
    ¬ (∀ o ∈ R'.holders, Unsettled.side o = .ins → R'.lic (some o) none = false ∧ R'.lic none (some o) = false) := by
  decide

/-- `Unsettled` with `3` settled on both sides. -/
def Ps : Pres := ⟨[1, 3], [], [3], [1], [], [], [(1, 3)], []⟩
def Qs : Pres := ⟨[2, 3], [], [3], [], [], [], [(2, 3)], []⟩
def Rs : Pres := Ps.glue Qs

def Cs : Cut Rs where
  side := Unsettled.side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

theorem settled_forces_face : ∀ G, Rs.Completes G → Cs.faceOf G ≠ ∅ := by
  intro G hG hz
  obtain ⟨a, ha, o, ho, hx⟩ := hG.pres 3 (by decide) (by decide)
  have hoR := Rs.mem_refs_of_isHolder (hG.own a ha o ho).1
  have : o = 3 := (Cs.face_bottom o hoR 3 hx (by decide)).symm
  subst this
  have h3 : Cs.side 3 = .face := by decide
  have hmem : (a, 3) ∈ Cs.faceOf G := ⟨ha, ho, h3⟩
  rw [hz] at hmem; exact hmem

end CutPremises

end Form.Pres.Open
