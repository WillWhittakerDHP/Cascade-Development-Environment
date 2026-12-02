import Organization.Lift
import Form.Graph
import Cascade.Correspondence.Harel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Organization.Occurrence — identified relation occurrences, their endpoints and their incidence

An **occurrence structure** over `A × B` is a carrier `O` of independently identified occurrences
with an endpoint map `ends : O → A × B`.  Its **image relation** `img ends a b` forgets which
occurrence realizes a pair.

## What is proved
* **Multiplicity is the complete invariant.**  Two finite occurrence structures are isomorphic over
  their endpoints (a bijection of occurrences commuting with `ends`) iff every endpoint pair has the
  same number of occurrences (`iso_iff_mult`).  The image relation is the support of the
  multiplicity, so it determines the structure exactly when both are **simple** (`ends` injective,
  `simple_iso_of_img`), and two parallel occurrences refute it in general
  (`Parallel.parallel_not_iso`).
* **Endpoint factorization** (`factors_iff`); its universal converse: **every** occurrence property factors through the endpoints iff the
  endpoint map is injective (`all_factor_iff_injective`).  So "can the projection be inverted
  under a checked premise" has an exact answer: simplicity, a property of the structure, not of
  any one predicate.  `Parallel.leak_occurrence` is the two-parallel-occurrences example.
* **Witness-retaining composition.**  The span composite of two occurrence structures (pairs of
  occurrences that agree on the middle endpoint) keeps its middle witness (`mid`); its image is
  the relational composite of the images (`img_spanComp`), so composing images loses only
  multiplicity and witness identity; `Parallel.two_middles` exhibits two distinct composites with
  the same ends and different middles (no general counting theorem is proved).
* **Arity.**  Pairwise projections do not determine a ternary relation: even parity on `Bool³`
  and the full relation have the same three projections and differ jointly (`Parity.parity`).
  Forgetting the argument positions of a binary occurrence (`Cascade.Correspondence.Harel.forget`,
  reused) loses orientation (`forget_swap`) and collapses repeated endpoints
  (`forget_loop`), so argument positions are formal data the participation set does not carry.
* **Occurrences are an incidence structure.**  Participation (`partInc`) is an
  `Incidence` relation with occurrences in the role of wholes, so co-participation inherits every
  incidence result (symmetric, reflexive exactly on participating elements, not transitive).  What
  distinguishes an occurrence from a whole is the supplied position structure, not the incidence:
  two occurrence structures with reversed orientation have the same participation incidence
  (`partInc_reverse`).

* **Same occurrence, same witness, same fitting.**  With occurrences and portions both explicit,
  "some occurrence does both", "some portion receives both" and "some occurrence does both at one
  portion" are three different relations; four situations separate them
  (`SameSite.occurrence_witness_fitting`), and existence of each kind of occurrence does not give
  one occurrence of both kinds (`SameSite.same_evidence_different_occurrence`).

## Three reversals compared
* **Orientation reversal is the converse** (`upstream_reverse_conv`): reversing a supplied
  orientation turns the upstream relation of an occurrence into its relational converse
  `Organization.Lift.conv`.
* **Route reversal is the converse** (`walk_swap_iff`, `routeP_swap_iff`,
  `routeP_swap_conv`): on Book I's presentation graphs (`Form.Graph`), routes along the swapped
  connection list are the converse of routes, with source and target predicates exchanged.
* `Cascade.Reversal.linkQ_rev` states the same law for the gated route relation of the executable
  inquiry over interpreted organizations (`LinkQ … T S (es.map GEdge.rev) ↔ LinkQ … S T es`); it is
  not imported here, so that the intrinsic organization chapters do not depend on the executable
  pipeline.
* What the three share is converse; what differs is what is reversed: a supplied orientation of one
  occurrence (no structure changes), the connection list of a graph (a new structure), and the
  gated edge list of an interpreted organization.  None is physical bidirectionality: the converse
  is a different question (`Cascade.Reversal.linkQ_not_symmetric`).
-/

namespace Organization.Occurrence
open Organization.Incidence


section General

variable {O : Type} {A : Type} {B : Type}

/-- The image relation of an occurrence structure. -/
def img (ends : O → A × B) (a : A) (b : B) : Prop := ∃ o, ends o = (a, b)

/-- The fibre of an endpoint pair: the occurrences realizing it. -/
abbrev fibre (ends : O → A × B) (p : A × B) : Type := {o // ends o = p}

/-! ## Multiplicity is the complete invariant -/

section Mult
variable {O' : Type} [Fintype O] [Fintype O'] [DecidableEq A] [DecidableEq B]
  (ends : O → A × B) (ends' : O' → A × B)

instance (p : A × B) : Fintype (fibre ends p) := by unfold fibre; infer_instance

/-- An isomorphism of occurrence structures over the endpoints. -/
def IsoOver : Prop := ∃ e : O ≃ O', ∀ o, ends' (e o) = ends o

/-- **Two finite occurrence structures are isomorphic over the endpoints iff every endpoint pair
has the same multiplicity.** -/
theorem iso_iff_mult :
    IsoOver ends ends' ↔ ∀ p, Fintype.card (fibre ends p) = Fintype.card (fibre ends' p) := by
  constructor
  · rintro ⟨e, he⟩ p
    exact Fintype.card_congr
      { toFun := fun x => ⟨e x.1, (he x.1).trans x.2⟩
        invFun := fun y => ⟨e.symm y.1, by rw [← he, e.apply_symm_apply]; exact y.2⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  · intro h
    classical
    let φ : ∀ p, fibre ends p ≃ fibre ends' p := fun p => Fintype.equivOfCardEq (h p)
    let e : O ≃ O' := (Equiv.sigmaFiberEquiv ends).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv ends'))
    refine ⟨e, fun o => ?_⟩
    show ends' ((φ (ends o)) ⟨o, rfl⟩).1 = ends o
    exact ((φ (ends o)) ⟨o, rfl⟩).2

/-- Simple occurrence structures (injective endpoints). -/
def Simple : Prop := Function.Injective ends

theorem card_fibre_simple (hs : Simple ends) (p : A × B) :
    (img ends p.1 p.2 → Fintype.card (fibre ends p) = 1) ∧
      (¬ img ends p.1 p.2 → Fintype.card (fibre ends p) = 0) := by
  constructor
  · rintro ⟨o, ho⟩
    exact Fintype.card_eq_one_iff.2 ⟨⟨o, ho⟩, fun x => Subtype.ext (hs (x.2.trans ho.symm))⟩
  · intro hp; exact Fintype.card_eq_zero_iff.2 ⟨fun x => hp ⟨x.1, x.2⟩⟩

/-- **Simple structures are determined by their image relations.** -/
theorem simple_iso_of_img (hs : Simple ends) (hs' : Simple ends')
    (himg : ∀ a b, img ends a b ↔ img ends' a b) : IsoOver ends ends' := by
  rw [iso_iff_mult]; intro p
  by_cases h : img ends p.1 p.2
  · rw [(card_fibre_simple ends hs p).1 h, (card_fibre_simple ends' hs' p).1 ((himg _ _).1 h)]
  · rw [(card_fibre_simple ends hs p).2 h,
      (card_fibre_simple ends' hs' p).2 (fun h' => h ((himg _ _).2 h'))]

end Mult

/-! ## Occurrence properties and endpoints -/

section Factor
variable {P : Type} (ends : O → P × P)

/-- **Endpoint factorization**: a property of occurrences is a function of their endpoints iff it
agrees on occurrences with equal endpoints. -/
theorem factors_iff (Φ : O → Prop) :
    (∃ φ : P × P → Prop, ∀ o, Φ o ↔ φ (ends o)) ↔ ∀ o o', ends o = ends o' → (Φ o ↔ Φ o') := by
  constructor
  · rintro ⟨φ, hφ⟩ o o' he; rw [hφ, hφ, he]
  · intro h
    refine ⟨fun e => ∃ o, ends o = e ∧ Φ o, fun o => ⟨fun ho => ⟨o, rfl, ho⟩, ?_⟩⟩
    rintro ⟨o', he, ho'⟩; exact (h o' o he).1 ho'

/-- **Every occurrence property is endpoint-determined iff the endpoint map is injective.** -/
theorem all_factor_iff_injective :
    (∀ Φ : O → Prop, ∃ φ : P × P → Prop, ∀ o, Φ o ↔ φ (ends o)) ↔ Function.Injective ends := by
  constructor
  · intro h o o' he
    have := ((factors_iff ends (fun x => x = o)).1 (h _)) o o' he
    exact (this.1 rfl).symm
  · intro hinj Φ
    exact (factors_iff ends Φ).2 (fun o o' he => by rw [hinj he])

end Factor

/-! ## Witness-retaining (span) composition -/

section Span
variable {O₁ O₂ : Type} {C : Type} (e₁ : O₁ → A × B) (e₂ : O₂ → B × C)

/-- The span composite: pairs of occurrences agreeing on the middle endpoint. -/
def SpanComp : Type := {p : O₁ × O₂ // (e₁ p.1).2 = (e₂ p.2).1}

instance [Fintype O₁] [Fintype O₂] [DecidableEq B] : Fintype (SpanComp e₁ e₂) :=
  @Subtype.fintype _ _ (fun p => inferInstanceAs (Decidable ((e₁ p.1).2 = (e₂ p.2).1))) _

def spanEnds (p : SpanComp e₁ e₂) : A × C := ((e₁ p.1.1).1, (e₂ p.1.2).2)

/-- The retained middle witness. -/
def mid (p : SpanComp e₁ e₂) : B := (e₁ p.1.1).2

/-- **The image of the span composite is the composite of the images.** -/
theorem img_spanComp (a : A) (c : C) :
    img (spanEnds e₁ e₂) a c ↔ Lift.comp (img e₁) (img e₂) a c := by
  constructor
  · rintro ⟨⟨⟨o₁, o₂⟩, hm⟩, he⟩
    simp only [spanEnds, Prod.mk.injEq] at he
    exact ⟨(e₁ o₁).2, ⟨o₁, Prod.ext he.1 rfl⟩, ⟨o₂, Prod.ext hm.symm he.2⟩⟩
  · rintro ⟨b, ⟨o₁, h₁⟩, ⟨o₂, h₂⟩⟩
    refine ⟨⟨(o₁, o₂), ?_⟩, ?_⟩
    · show (e₁ o₁).2 = (e₂ o₂).1; rw [h₁, h₂]
    · simp only [spanEnds, h₁, h₂]

theorem mid_spec (p : SpanComp e₁ e₂) : img e₁ (spanEnds e₁ e₂ p).1 (mid e₁ e₂ p) ∧
    img e₂ (mid e₁ e₂ p) (spanEnds e₁ e₂ p).2 :=
  ⟨⟨p.1.1, rfl⟩, ⟨p.1.2, by simp only [spanEnds, mid]; rw [p.2]⟩⟩

end Span

/-! ## Positions, orientation and repeated endpoints -/

open Cascade.Correspondence.Harel (forget) in
/-- Forgetting positions loses orientation. -/
theorem forget_swap {α : Type} (a b : α) : forget (a, b) = forget (b, a) := Set.pair_comm a b

open Cascade.Correspondence.Harel (forget) in
/-- Forgetting positions collapses a loop to a single participant. -/
theorem forget_loop {α : Type} (a : α) : forget (a, a) = {a} := Set.pair_eq_singleton a

/-- Participation: `p` is an endpoint of `o`, in either position. -/
def partInc {P : Type} (ends : O → P × P) (p : P) (o : O) : Prop := (ends o).1 = p ∨ (ends o).2 = p

/-- Reversing the orientation of every occurrence leaves participation unchanged. -/
theorem partInc_reverse {P : Type} (ends : O → P × P) (p : P) (o : O) :
    partInc (fun o => ((ends o).2, (ends o).1)) p o ↔ partInc ends p o := Or.comm

/-- Co-participation is the `ShareW` projection of the participation incidence. -/
theorem coPart_iff {P : Type} (ends : O → P × P) (p q : P) :
    ShareW (partInc ends) p q ↔ ∃ o, partInc ends p o ∧ partInc ends q o := Iff.rfl

/-! ## Orientation is a supply -/

/-- "`x` is upstream of `y` along occurrence `o`" relative to a supplied orientation `ori`. -/
def upstream {P : Type} (ends : O → P × P) (ori : O → Bool) (o : O) (x y : P) : Prop :=
  (ori o = true ∧ ends o = (x, y)) ∨ (ori o = false ∧ ends o = (y, x))

/-- **Reversing a supplied orientation swaps every upstream answer.** -/
theorem upstream_reverse {P : Type} (ends : O → P × P) (ori : O → Bool) (o : O) (x y : P) :
    upstream ends (fun o => !ori o) o x y ↔ upstream ends ori o y x := by
  unfold upstream; cases h : ori o <;> simp [h] <;> tauto

/-- **Reversing a supplied orientation is the converse of the upstream relation.** -/
theorem upstream_reverse_conv {P : Type} (ends : O → P × P) (ori : O → Bool) (o : O) :
    upstream ends (fun o => !ori o) o = Lift.conv (upstream ends ori o) := by
  funext x y; exact propext (upstream_reverse ends ori o x y)

end General

/-! ## Route reversal on presentation graphs -/

section Routes
open Form

theorem walk_swap {E : List Edge} {k a b : Nat} (w : Walk E k a b) :
    Walk (E.map Prod.swap) k b a := by
  induction w with
  | nil a => exact .nil a
  | @cons k a m b he _ ih => exact ih.snoc (List.mem_map.2 ⟨(a, m), he, rfl⟩)

theorem swap_swap_list (E : List Edge) : (E.map Prod.swap).map Prod.swap = E := by
  simp [List.map_map, Function.comp_def]

/-- **Walks along the swapped connections are the reversed walks.** -/
theorem walk_swap_iff {E : List Edge} {k a b : Nat} :
    Walk (E.map Prod.swap) k b a ↔ Walk E k a b :=
  ⟨fun w => by have := walk_swap w; rwa [swap_swap_list] at this, walk_swap⟩

/-- **Routes along the swapped connections are the converse routes.** -/
theorem routeP_swap_iff {E : List Edge} {S T : Nat → Prop} {ℓ : Nat} :
    RouteP (E.map Prod.swap) T S ℓ ↔ RouteP E S T ℓ := by
  constructor
  · rintro ⟨c, a, k, hc, ha, h1, h2, w⟩; exact ⟨a, c, k, ha, hc, h1, h2, walk_swap_iff.1 w⟩
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩; exact ⟨c, a, k, hc, ha, h1, h2, walk_swap_iff.2 w⟩

/-- The same law in the vocabulary of lifts: the route relation of the swapped list is the
converse of the route relation. -/
theorem routeP_swap_conv (E : List Edge) (ℓ : Nat) :
    (fun T S => RouteP (E.map Prod.swap) T S ℓ) = Lift.conv (fun S T => RouteP E S T ℓ) := by
  funext T S; exact propext routeP_swap_iff

end Routes

/-! ## Separating examples -/

/-! **Parallel occurrences**: two occurrences with the same endpoints. -/
namespace Parallel

/-- Two parallel occurrences versus one, on the same endpoint pair. -/
theorem parallel_not_iso :
    let e₂ : Fin 2 → Unit × Unit := fun _ => ((), ())
    let e₁ : Fin 1 → Unit × Unit := fun _ => ((), ())
    (∀ a b, img e₂ a b ↔ img e₁ a b) ∧ ¬ IsoOver e₂ e₁ := by
  intro e₂ e₁
  refine ⟨fun a b => ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, rfl⟩⟩, ?_⟩
  rintro ⟨e, -⟩
  have := Fintype.card_congr e
  simp at this

/-- One of the two occurrences leaks: the property does not factor through the endpoints. -/
theorem leak_occurrence :
    ¬ ∃ φ : Unit × Unit → Prop, ∀ o : Fin 2, (o = 0) ↔ φ ((fun _ => ((), ())) o) := by
  intro h
  have := ((factors_iff (fun _ : Fin 2 => ((), ())) (fun o => o = 0)).1 h 0 1 rfl).1 rfl
  exact absurd this (by decide)

/-- Composite occurrences keep their middle witnesses: two composite occurrences on **one**
endpoint pair with different middles, which the composed image cannot tell apart. -/
theorem two_middles :
    let e₁ : Bool → Unit × Bool := fun i => ((), i)
    let e₂ : Bool → Bool × Unit := fun i => (i, ())
    ∃ p q : SpanComp e₁ e₂, p ≠ q ∧ spanEnds e₁ e₂ p = spanEnds e₁ e₂ q ∧ mid e₁ e₂ p ≠ mid e₁ e₂ q := by
  intro e₁ e₂
  refine ⟨⟨(false, false), rfl⟩, ⟨(true, true), rfl⟩, ?_, rfl, ?_⟩
  · intro h; have := congrArg (fun p => p.1.1) h; simp at this
  · simp [mid, e₁]

end Parallel

/-! **Parity**: even parity versus all triples — the same pairwise projections. -/
namespace Parity
def par (x y z : Bool) : Prop := xor x (xor y z) = false

theorem parity :
    (∀ x y, ∃ z, par x y z) ∧ (∀ x z, ∃ y, par x y z) ∧ (∀ y z, ∃ x, par x y z) ∧
      ¬ ∀ x y z, par x y z := by
  unfold par; decide

end Parity

/-! **Same occurrence, same witness, same fitting.** -/
namespace SameSite
/-- Two occurrences, both in `R`; in `A` occurrence `0` both leaks and lands; in `B` `0` leaks and
`1` lands. -/
def leaksA : Fin 2 → Prop := fun o => o = 0
def landsA : Fin 2 → Prop := fun o => o = 0
def leaksB : Fin 2 → Prop := fun o => o = 0
def landsB : Fin 2 → Prop := fun o => o = 1

theorem same_evidence_different_occurrence :
    ((∃ o, leaksA o) ∧ (∃ o, landsA o)) ∧ ((∃ o, leaksB o) ∧ (∃ o, landsB o)) ∧
      (∃ o, leaksA o ∧ landsA o) ∧ ¬ ∃ o, leaksB o ∧ landsB o := by
  refine ⟨⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨0, rfl, rfl⟩, ?_⟩
  rintro ⟨o, h1, h2⟩
  have : (0 : Fin 2) = 1 := h1.symm.trans h2
  exact absurd this (by decide)
/-! With occurrences and portions both explicit, the three notions separate.  `leak o x`: occurrence `o` leaks at portion
`x`; `land o x`: `o` lands at `x`. -/

/-- Some occurrence both leaks and lands (anywhere). -/
def SameOcc (leak land : Fin 2 → Fin 2 → Prop) : Prop := ∃ o, (∃ x, leak o x) ∧ ∃ x, land o x
/-- Some portion is both leaked at and landed on (by any occurrences). -/
def SameWit (leak land : Fin 2 → Fin 2 → Prop) : Prop := ∃ x, (∃ o, leak o x) ∧ ∃ o, land o x
/-- Some occurrence leaks and lands at the same portion. -/
def SameFit (leak land : Fin 2 → Fin 2 → Prop) : Prop := ∃ o x, leak o x ∧ land o x

/-- **Four situations separate the three notions**: same fitting; same occurrence without same
witness; same witness without same occurrence (one portion reached by different occurrences); and
neither. -/
theorem occurrence_witness_fitting :
    (SameFit (fun o x => o = 0 ∧ x = 0) (fun o x => o = 0 ∧ x = 0)) ∧
    (SameOcc (fun o x => o = 0 ∧ x = 0) (fun o x => o = 0 ∧ x = 1) ∧
      ¬ SameWit (fun o x => o = 0 ∧ x = 0) (fun o x => o = 0 ∧ x = 1)) ∧
    (SameWit (fun o x => o = 0 ∧ x = 0) (fun o x => o = 1 ∧ x = 0) ∧
      ¬ SameOcc (fun o x => o = 0 ∧ x = 0) (fun o x => o = 1 ∧ x = 0)) ∧
    (¬ SameOcc (fun o x => o = 0 ∧ x = 0) (fun o x => o = 1 ∧ x = 1) ∧
      ¬ SameWit (fun o x => o = 0 ∧ x = 0) (fun o x => o = 1 ∧ x = 1)) := by
  unfold SameFit SameOcc SameWit
  decide
end SameSite

end Organization.Occurrence
