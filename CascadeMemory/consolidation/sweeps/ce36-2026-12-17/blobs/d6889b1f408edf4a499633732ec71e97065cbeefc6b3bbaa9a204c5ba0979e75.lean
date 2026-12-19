import Cascade.Relational
import Cascade.Family
import Cascade.Listed
import Cascade.Decomposition

/-!
# Cascade.Assembly — families assembled from parts through an interface

A family `Γ : Set M` of situations has an **inside part** `ins : M → X` and an **outside part**
`out : M → Y`; an *interface* is a pair of readouts `ι : X → I`, `κ : Y → I` agreeing on every
situation of `Γ` (`PreSurgery`).

## Contents

* **Single interface values are exactly the difunctional compatibilities**
  (`eqRep_iff_difunctional`; prior art Riguet 1948).  **Shared witnesses represent every
  compatibility** (`setRep_always`).
* **Interface-indexed rectangularity** (`irect_iff`) and its one-point case, the product theorem
  (`rect_iff_product`).
* **Field locality through an interface, for every inside and outside evidence, is equivalent to
  amalgamation along matching interface values** (`fieldEq_iff_amalg`).  **Amalgamation is the
  middle exchange** of the interface value of situations for the pair (inside readout, outside
  readout) (`amalg_iff_exchange`; `Cascade.Relational.MiddleExchange`).  The local sufficient
  conditions of middle exchange do not deliver it: amalgamation can hold while neither saturation
  does, because saturation quantifies over every situation, not only over the family
  (`Unsaturated.amalg_without_saturation`).  This remains a **characterization**: whether a family
  built from actual constructors amalgamates must be proved for that family.
* Without amalgamation the field equation fails (`diag_not_fieldEq`); on a non-rectangular family
  the product guard is wrong (`ProductGuard.guard_wrong`); locally satisfiable parts may glue to
  nothing (`EmptyJoin.no_admissible`); pairwise consistency of a cycle does not give a global
  assembly (`CyclicMarginals.cyclic`).
* **Assembly order**: redescribing then assembling contains assembling then redescribing
  (`assembleThen_le`); they agree exactly under the interface back condition
  (`order_exact_iff`), which is a two-sided exchange when the coarse compatibility is the image
  of the fine one (`order_exact_iff_image`).
* **Two certified listed routes** for the inside field under outside evidence, both proved to agree
  with `Cascade.Listed.eval` on the explicit joint list:
  - single interface values (the difunctional class): `route_agree`;
  - **shared witnesses with a set-valued message** (every compatibility given by finite witness
    lists): the outside sends the set of witnesses its evidence allows, and an inside situation
    survives iff it carries one of them (`shareSurvivors_mem_iff`, `shareRoute_agree`).  The
    single-valued route is the singleton-witness case (`route_eq_shareRoute`).  The message is
    exact only for questions about one side: a question that correlates both sides needs the
    joint list (`shareMsg_loses_correlation`).
  Costs are **modelled comparison counts** (formulas), not instrumented counts
  (`ifaceCost_le`, `shareCost_le`).
* **One evidence never needs shared witnesses; reuse does.**  For one fixed outside evidence,
  Boolean single-valued readouts tailored to that evidence give the exact survivors
  (`single_evidence_single_valued`).  An interface that must serve every point evidence of the
  listed outside parts exists with single values **iff** the compatibility, restricted to the
  listed parts, is difunctional (`serves_points_iff_difunctional`); a non-difunctional
  compatibility therefore needs shared witnesses as soon as the interface is reused across
  evidences (`NonDifunctional.no_single_valued_for_points`).
-/

namespace Cascade.Assembly
open Cascade.Answer Cascade.Family

section General
variable {X Y : Type}

/-! ## Single interface value versus difunctional relations -/

/-- `K` is equality of two single-valued interface readouts. -/
def EqRep (K : X → Y → Prop) : Prop := ∃ (I : Type) (ι : X → I) (κ : Y → I), ∀ x y, K x y ↔ ι x = κ y

/-- Riguet's difunctionality. -/
def Difunctional (K : X → Y → Prop) : Prop := ∀ x x' y y', K x y → K x' y → K x' y' → K x y'

-- REUSE whole-goal probe: Cascade.Assembly.eqRep_iff_difunctional
set_option maxHeartbeats 80000 in
#time example (K : X → Y → Prop) : EqRep K ↔ Difunctional K := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Assembly.eqRep_iff_difunctional
/-- **Equality of single interface values represents exactly the difunctional relations.** -/
theorem eqRep_iff_difunctional (K : X → Y → Prop) : EqRep K ↔ Difunctional K := by
  constructor
  · rintro ⟨I, ι, κ, h⟩ x x' y y' h1 h2 h3
    rw [h] at h1 h2 h3 ⊢
    rw [h1, ← h2, h3]
  · intro hd
    classical
    refine ⟨Set Y ⊕ (X ⊕ Y),
      fun x => if ∃ y, K x y then Sum.inl {y | K x y} else Sum.inr (Sum.inl x),
      fun y => if ∃ x, K x y then Sum.inl {y' | ∃ x, K x y ∧ K x y'} else Sum.inr (Sum.inr y),
      fun x y => ?_⟩
    dsimp only
    constructor
    · intro hxy
      rw [if_pos ⟨y, hxy⟩, if_pos ⟨x, hxy⟩]
      congr 1
      ext y'
      simp only [Set.mem_setOf_eq]
      exact ⟨fun h => ⟨x, hxy, h⟩, fun ⟨x', h1, h2⟩ => hd x x' y y' hxy h1 h2⟩
    · intro he
      by_cases hx : ∃ y, K x y <;> by_cases hy : ∃ x, K x y
      · rw [if_pos hx, if_pos hy] at he
        have he' := Sum.inl.inj he
        have : y ∈ {y' | ∃ x, K x y ∧ K x y'} := by
          obtain ⟨x', hx'⟩ := hy; exact ⟨x', hx', hx'⟩
        rw [← he'] at this; exact this
      · rw [if_pos hx, if_neg hy] at he; cases he
      · rw [if_neg hx, if_pos hy] at he; cases he
      · rw [if_neg hx, if_neg hy] at he; cases he

/-- **Set-valued readouts (shared witnesses) represent every compatibility.** -/
theorem setRep_always (K : X → Y → Prop) :
    ∃ (I : Type) (ι : X → Set I) (κ : Y → Set I), ∀ x y, K x y ↔ (ι x ∩ κ y).Nonempty := by
  refine ⟨X × Y, fun x => {p | p.1 = x ∧ K p.1 p.2}, fun y => {p | p.2 = y}, fun x y => ?_⟩
  constructor
  · intro h; exact ⟨(x, y), ⟨rfl, h⟩, rfl⟩
  · rintro ⟨⟨x', y'⟩, ⟨rfl, h⟩, rfl⟩; exact h

/-- The empty and the complete relation are single-interface compatibilities. -/
theorem eqRep_empty : EqRep (fun (_ : X) (_ : Y) => False) :=
  (eqRep_iff_difunctional _).2 (fun _ _ _ _ h _ _ => h.elim)

theorem eqRep_full : EqRep (fun (_ : X) (_ : Y) => True) :=
  (eqRep_iff_difunctional _).2 (fun _ _ _ _ _ _ _ => trivial)

/-! ## Compatible joins and interface-indexed rectangularity -/

/-- The compatible join of two local families. -/
def join (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) : Set (X × Y) :=
  {p | p.1 ∈ Γ₁ ∧ p.2 ∈ Γ₂ ∧ K p.1 p.2}

/-- Closure under recombination of pairs with matching interface values. -/
def IRect {I : Type} (ι : X → I) (κ : Y → I) (Γ : Set (X × Y)) : Prop :=
  (∀ p ∈ Γ, ι p.1 = κ p.2) ∧ ∀ p ∈ Γ, ∀ p' ∈ Γ, ι p.1 = κ p'.2 → (p.1, p'.2) ∈ Γ

/-- **Interface-indexed rectangularity.** -/
theorem irect_iff {I : Type} (ι : X → I) (κ : Y → I) (Γ : Set (X × Y)) :
    IRect ι κ Γ ↔ Γ = join (Prod.fst '' Γ) (Prod.snd '' Γ) (fun x y => ι x = κ y) := by
  constructor
  · rintro ⟨hc, hr⟩; ext ⟨x, y⟩; constructor
    · intro hp; exact ⟨⟨_, hp, rfl⟩, ⟨_, hp, rfl⟩, hc _ hp⟩
    · rintro ⟨⟨p, hp, rfl⟩, ⟨p', hp', rfl⟩, he⟩; exact hr p hp p' hp' he
  · intro h
    refine ⟨fun p hp => ?_, fun p hp p' hp' he => ?_⟩
    · rw [h] at hp; exact hp.2.2
    · rw [h]; exact ⟨⟨p, hp, rfl⟩, ⟨p', hp', rfl⟩, he⟩

/-- Plain rectangularity (closure under recombination). -/
def Rect (Γ : Set (X × Y)) : Prop := ∀ p ∈ Γ, ∀ p' ∈ Γ, (p.1, p'.2) ∈ Γ

/-- **The product theorem is the one-point-interface case.** -/
theorem rect_iff_product (Γ : Set (X × Y)) :
    Rect Γ ↔ Γ = (Prod.fst '' Γ) ×ˢ (Prod.snd '' Γ) := by
  have e : Rect Γ ↔ IRect (fun _ => PUnit.unit) (fun _ => PUnit.unit) Γ :=
    ⟨fun h => ⟨fun _ _ => rfl, fun p hp p' hp' _ => h p hp p' hp'⟩,
      fun h p hp p' hp' => h.2 p hp p' hp' rfl⟩
  rw [e, irect_iff]
  constructor <;> intro h <;> rw [h] <;> ext p <;>
    simp [join, Set.mem_prod] <;> (try tauto)

/-! ## Interface surgery and the characterization -/

variable {M A I : Type}

/-- Readouts and compatible interface values. -/
structure PreSurgery (Γ : Set M) (X Y I : Type) where
  ins : M → X
  out : M → Y
  ι : X → I
  κ : Y → I
  compat : ∀ m ∈ Γ, ι (ins m) = κ (out m)

/-- The field equation for the identity question and given evidences. -/
def FieldEq {Γ : Set M} (S : PreSurgery Γ X Y I) (i : X → Prop) (o : Y → Prop) : Prop :=
  Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) S.ins =
    ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
      Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) S.ins

/-- Amalgamation along matching interface values. -/
def Amalg {Γ : Set M} (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') →
    ∃ m'' ∈ Γ, S.ins m'' = S.ins m ∧ S.out m'' = S.out m'

/-- **Interface-indexed field locality, for all evidences, is equivalent to amalgamation.** -/
theorem fieldEq_iff_amalg {Γ : Set M} (S : PreSurgery Γ X Y I) :
    (∀ i o, FieldEq S i o) ↔ Amalg S := by
  constructor
  · intro h m hm m' hm' he
    have key := h (fun x => x = S.ins m) (fun y => y = S.out m')
    have hin : S.ins m ∈ ⋃ v ∈ {v | ∃ m ∈ Γ, (S.out m = S.out m') ∧ S.κ (S.out m) = v},
        Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.ι (S.ins m₀) = v)) S.ins := by
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      exact ⟨S.κ (S.out m'), ⟨m', hm', rfl, rfl⟩, m, ⟨hm, rfl, he⟩, rfl⟩
    rw [FieldEq] at key
    rw [← key] at hin
    obtain ⟨m'', ⟨hm'', h1, h2⟩, -⟩ := hin
    exact ⟨m'', hm'', h1, h2⟩
  · intro hA i o
    ext a
    simp only [Field, Set.mem_image, Set.mem_iUnion, restrict, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨m, ⟨hm, hi, ho⟩, rfl⟩
      exact ⟨S.κ (S.out m), ⟨m, hm, ho, rfl⟩, m, ⟨hm, hi, S.compat m hm⟩, rfl⟩
    · rintro ⟨v, ⟨m', hm', ho, hv⟩, m, ⟨hm, hi, hιv⟩, rfl⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' (hιv.trans hv.symm)
      exact ⟨m'', ⟨hm'', by rw [e1]; exact hi, by rw [e2]; exact ho⟩, e1⟩

/-- The inside readout of a family, as a relation `X ⇸ M`. -/
def insRel {Γ : Set M} (S : PreSurgery Γ X Y I) (x : X) (m : M) : Prop := m ∈ Γ ∧ S.ins m = x

/-- The outside readout of a family, as a relation `M ⇸ Y`. -/
def outRel {Γ : Set M} (S : PreSurgery Γ X Y I) (m : M) (y : Y) : Prop := m ∈ Γ ∧ S.out m = y

/-- The interface value of a situation. -/
def val {Γ : Set M} (S : PreSurgery Γ X Y I) (m : M) : I := S.ι (S.ins m)

/-- **Amalgamation is the middle exchange of the interface value of situations** for the pair
(inside readout, outside readout): an inside part and an outside part that meet at a common
interface value meet in a common situation.  This places interface locality and quotient
exactness under one relational law (`Cascade.Relational.MiddleExchange`). -/
theorem amalg_iff_exchange {Γ : Set M} (S : PreSurgery Γ X Y I) :
    Amalg S ↔ Cascade.Relational.MiddleExchange (insRel S) (val S) (outRel S) := by
  constructor
  · rintro hA x y ⟨v, ⟨m, ⟨hm, rfl⟩, rfl⟩, ⟨m', hv, ⟨hm', rfl⟩⟩⟩
    have he : S.ι (S.ins m) = S.κ (S.out m') := by
      have := S.compat m' hm'; unfold val at hv; rw [hv] at this; exact this
    obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
    exact ⟨m'', ⟨hm'', e1⟩, ⟨hm'', e2⟩⟩
  · intro hx m hm m' hm' he
    have hv : val S m' = val S m := by
      unfold val; rw [S.compat m' hm']; exact he.symm
    obtain ⟨m'', ⟨hm'', e1⟩, ⟨-, e2⟩⟩ :=
      hx (S.ins m) (S.out m') ⟨val S m, ⟨m, ⟨hm, rfl⟩, rfl⟩, ⟨m', hv, ⟨hm', rfl⟩⟩⟩
    exact ⟨m'', hm'', e1, e2⟩

/-- A surgery: readouts, compatible interface values, and a gluing map that amalgamates. -/
structure ISurgery (Γ : Set M) (X Y I : Type) where
  ins : M → X
  out : M → Y
  ι : X → I
  κ : Y → I
  glue : X → Y → M
  ins_glue : ∀ x y, ins (glue x y) = x
  out_glue : ∀ x y, out (glue x y) = y
  compat : ∀ m ∈ Γ, ι (ins m) = κ (out m)
  amalg : ∀ m ∈ Γ, ∀ m' ∈ Γ, ι (ins m) = κ (out m') → glue (ins m) (out m') ∈ Γ

/-- The readouts of a surgery. -/
def ISurgery.pre {Γ : Set M} (S : ISurgery Γ X Y I) : PreSurgery Γ X Y I :=
  ⟨S.ins, S.out, S.ι, S.κ, S.compat⟩

theorem ISurgery.amalg' {Γ : Set M} (S : ISurgery Γ X Y I) : Amalg S.pre :=
  fun m hm m' hm' he => ⟨S.glue (S.ins m) (S.out m'), S.amalg m hm m' hm' he, S.ins_glue _ _,
    S.out_glue _ _⟩

/-- **The inside field under outside evidence, by interface values, for any question.** -/
theorem isurgery_field {Γ : Set M} (S : ISurgery Γ X Y I) (q : X → A) (i : X → Prop)
    (o : Y → Prop) :
    Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
      ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
        Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins) := by
  ext a; simp only [Field, Set.mem_image, Set.mem_iUnion, restrict, Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨m, ⟨hm, hi, ho⟩, rfl⟩
    exact ⟨S.κ (S.out m), ⟨m, hm, ho, rfl⟩, m, ⟨hm, hi, S.compat m hm⟩, rfl⟩
  · rintro ⟨v, ⟨m', hm', ho, hv⟩, m, ⟨hm, hi, hιv⟩, rfl⟩
    refine ⟨S.glue (S.ins m) (S.out m'), ⟨S.amalg m hm m' hm' (hιv.trans hv.symm), ?_, ?_⟩, ?_⟩
    · rw [S.ins_glue]; exact hi
    · rw [S.out_glue]; exact ho
    · simp only [Function.comp, S.ins_glue]

/-- The field equation for an arbitrary question follows from amalgamation alone (no gluing map
is needed). -/
theorem field_of_amalg {Γ : Set M} (S : PreSurgery Γ X Y I) (hA : Amalg S) (q : X → A)
    (i : X → Prop) (o : Y → Prop) :
    Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
      ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
        Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins) := by
  ext a; simp only [Field, Set.mem_image, Set.mem_iUnion, restrict, Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨m, ⟨hm, hi, ho⟩, rfl⟩
    exact ⟨S.κ (S.out m), ⟨m, hm, ho, rfl⟩, m, ⟨hm, hi, S.compat m hm⟩, rfl⟩
  · rintro ⟨v, ⟨m', hm', ho, hv⟩, m, ⟨hm, hi, hιv⟩, rfl⟩
    obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' (hιv.trans hv.symm)
    exact ⟨m'', ⟨hm'', by rw [e1]; exact hi, by rw [e2]; exact ho⟩, by
      simp only [Function.comp, e1]⟩

/-- Without amalgamation the field equation is false: the diagonal of `Bool × Bool` with a
one-point interface. -/
def diag : Set (Bool × Bool) := {p | p.1 = p.2}

def diagS : PreSurgery diag Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

theorem diag_not_fieldEq : ¬ FieldEq diagS (fun _ => True) (fun y => y = true) := by
  intro h
  have : false ∈ Field (restrict diag (fun m => True ∧ diagS.out m = true)) diagS.ins := by
    rw [h]
    refine Set.mem_iUnion.2 ⟨(), Set.mem_iUnion.2 ⟨⟨(true, true), rfl, rfl, rfl⟩, ?_⟩⟩
    exact ⟨(false, false), ⟨rfl, trivial, rfl⟩, rfl⟩
  obtain ⟨⟨a, b⟩, ⟨hab, -, hb⟩, ha⟩ := this
  simp only [diagS] at hb ha
  have : a = b := hab
  subst ha; subst hb; exact absurd this (by decide)

/-! ## Assembly order -/

/-- Chained joins associate. -/
theorem join_assoc {Z : Type} (Γ₁ : Set X) (Γ₂ : Set Y) (Γ₃ : Set Z) (K₁₂ : X → Y → Prop)
    (K₂₃ : Y → Z → Prop) (x : X) (y : Y) (z : Z) :
    ((x, y), z) ∈ join (join Γ₁ Γ₂ K₁₂) Γ₃ (fun p z => K₂₃ p.2 z) ↔
      (x, (y, z)) ∈ join Γ₁ (join Γ₂ Γ₃ K₂₃) (fun x q => K₁₂ x q.1) := by
  simp only [join, Set.mem_setOf_eq]; tauto

section Order
variable {X' Y' : Type} (f : X → X') (g : Y → Y')

/-- Assemble first, then redescribe both parts. -/
def assembleThen (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) : Set (X' × Y') :=
  Prod.map f g '' join Γ₁ Γ₂ K

/-- Redescribe each part first, then assemble under a coarse compatibility `K'`. -/
def thenAssemble (Γ₁ : Set X) (Γ₂ : Set Y) (K' : X' → Y' → Prop) : Set (X' × Y') :=
  join (f '' Γ₁) (g '' Γ₂) K'

variable {f g}

/-- **Assembling first is never larger**, if the coarse compatibility contains the image of the
fine one. -/
theorem assembleThen_le {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} {K' : X' → Y' → Prop}
    (hK : ∀ x y, K x y → K' (f x) (g y)) :
    assembleThen f g Γ₁ Γ₂ K ⊆ thenAssemble f g Γ₁ Γ₂ K' := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hk⟩, rfl⟩
  exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hK x y hk⟩

/-- **The two orders agree exactly under the interface back condition.** -/
theorem order_exact_iff {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} {K' : X' → Y' → Prop} :
    thenAssemble f g Γ₁ Γ₂ K' ⊆ assembleThen f g Γ₁ Γ₂ K ↔
      ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, K' (f x) (g y) →
        ∃ x' ∈ Γ₁, ∃ y' ∈ Γ₂, f x' = f x ∧ g y' = g y ∧ K x' y' := by
  constructor
  · intro h x hx y hy hk
    have hm : (f x, g y) ∈ thenAssemble f g Γ₁ Γ₂ K' := ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hk⟩
    obtain ⟨⟨x', y'⟩, ⟨hx', hy', hk'⟩, he⟩ := h hm
    simp only [Prod.map, Prod.mk.injEq] at he
    exact ⟨x', hx', y', hy', he.1, he.2, hk'⟩
  · rintro h ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hk⟩
    obtain ⟨x', hx', y', hy', e₁, e₂, hk'⟩ := h x hx y hy hk
    exact ⟨⟨x', y'⟩, ⟨hx', hy', hk'⟩, by simp [Prod.map, e₁, e₂]⟩

/-- **When the coarse compatibility is the image of the fine one**, the order condition is a
two-sided exchange: a fine compatible pair seen through the fibres of two realized parts can be
moved, within those fibres, onto realized parts. -/
theorem order_exact_iff_image {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    thenAssemble f g Γ₁ Γ₂ (fun x' y' => ∃ x₀ y₀, f x₀ = x' ∧ g y₀ = y' ∧ K x₀ y₀) ⊆
        assembleThen f g Γ₁ Γ₂ K ↔
      ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, ∀ x₀ y₀, f x₀ = f x → g y₀ = g y → K x₀ y₀ →
        ∃ x' ∈ Γ₁, ∃ y' ∈ Γ₂, f x' = f x ∧ g y' = g y ∧ K x' y' := by
  rw [order_exact_iff]
  constructor
  · intro h x hx y hy x₀ y₀ h1 h2 hk; exact h x hx y hy ⟨x₀, y₀, h1, h2, hk⟩
  · rintro h x hx y hy ⟨x₀, y₀, h1, h2, hk⟩; exact h x hx y hy x₀ y₀ h1 h2 hk

end Order
end General

/-! ## Certified listed routes -/

section Routes
open Cascade.Listed
variable {X Y I W A : Type} [DecidableEq I] [DecidableEq W] [DecidableEq A]

/-- The explicit joint family under single interface values. -/
def jointList (xs : List X) (ys : List Y) (ι : X → I) (κ : Y → I) (i : X → Bool) (o : Y → Bool) :
    List (X × Y) :=
  (Cascade.Decomposition.lprod xs ys).filter (fun p => decide (ι p.1 = κ p.2) && i p.1 && o p.2)

/-- Interface values the outside evidence leaves possible. -/
def ifaceVals (ys : List Y) (κ : Y → I) (o : Y → Bool) : List I := ((ys.filter o).map κ).dedup

/-- Inside situations with a compatible admitted outside. -/
def survivors (xs : List X) (ys : List Y) (ι : X → I) (κ : Y → I) (i : X → Bool) (o : Y → Bool) :
    List X :=
  let vs := ifaceVals ys κ o
  xs.filter (fun x => i x && vs.contains (ι x))

/-- **The single-interface-value route.** -/
def route (xs : List X) (ys : List Y) (ι : X → I) (κ : Y → I) (i : X → Bool) (o : Y → Bool)
    (q : X → A) : Verdict A :=
  eval (survivors xs ys ι κ i o) q

theorem mem_ifaceVals {ys : List Y} {κ : Y → I} {o : Y → Bool} {v : I} :
    v ∈ ifaceVals ys κ o ↔ ∃ y ∈ ys, o y = true ∧ κ y = v := by
  simp [ifaceVals, List.mem_dedup, List.mem_map, List.mem_filter, and_assoc]

theorem survivors_mem_iff (xs : List X) (ys : List Y) (ι : X → I) (κ : Y → I) (i : X → Bool)
    (o : Y → Bool) (x : X) :
    x ∈ survivors xs ys ι κ i o ↔ x ∈ (jointList xs ys ι κ i o).map Prod.fst := by
  simp only [survivors, jointList, List.mem_filter, List.mem_map, Bool.and_eq_true,
    List.contains_iff_mem, mem_ifaceVals, decide_eq_true_eq, Cascade.Decomposition.mem_lprod]
  constructor
  · rintro ⟨hx, hi, y, hy, ho, he⟩
    exact ⟨(x, y), ⟨⟨hx, hy⟩, ⟨he.symm, hi⟩, ho⟩, rfl⟩
  · rintro ⟨⟨x', y⟩, ⟨⟨hx, hy⟩, ⟨he, hi⟩, ho⟩, rfl⟩
    exact ⟨hx, hi, y, hy, ho, he.symm⟩

/-- **The single-value route agrees with the listed evaluator on the joint family.** -/
theorem route_agree (xs : List X) (ys : List Y) (ι : X → I) (κ : Y → I) (i : X → Bool)
    (o : Y → Bool) (q : X → A) :
    Agree (route xs ys ι κ i o q) (eval (jointList xs ys ι κ i o) (fun p => q p.1)) := by
  rw [Cascade.Decomposition.eval_proj]
  exact eval_agree_of_mem_iff (survivors_mem_iff xs ys ι κ i o) q

/-! ### Shared witnesses: set-valued messages -/

/-- Compatibility by shared witnesses: some witness of the inside is a witness of the outside. -/
def shares (ι : X → List W) (κ : Y → List W) (x : X) (y : Y) : Bool :=
  (ι x).any (fun w => (κ y).contains w)

/-- The explicit joint family under shared-witness compatibility. -/
def shareJoint (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W) (i : X → Bool)
    (o : Y → Bool) : List (X × Y) :=
  (Cascade.Decomposition.lprod xs ys).filter (fun p => shares ι κ p.1 p.2 && i p.1 && o p.2)

/-- **The set-valued message**: every witness some admitted outside carries. -/
def shareMsg (ys : List Y) (κ : Y → List W) (o : Y → Bool) : List W :=
  ((ys.filter o).flatMap κ).dedup

/-- Inside situations carrying a witness of the message. -/
def shareSurvivors (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W) (i : X → Bool)
    (o : Y → Bool) : List X :=
  let msg := shareMsg ys κ o
  xs.filter (fun x => i x && (ι x).any (fun w => msg.contains w))

/-- **The shared-witness route.** -/
def shareRoute (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W) (i : X → Bool)
    (o : Y → Bool) (q : X → A) : Verdict A :=
  eval (shareSurvivors xs ys ι κ i o) q

theorem mem_shareMsg {ys : List Y} {κ : Y → List W} {o : Y → Bool} {w : W} :
    w ∈ shareMsg ys κ o ↔ ∃ y ∈ ys, o y = true ∧ w ∈ κ y := by
  simp [shareMsg, List.mem_dedup, List.mem_flatMap, List.mem_filter, and_assoc]

theorem shares_iff {ι : X → List W} {κ : Y → List W} {x : X} {y : Y} :
    shares ι κ x y = true ↔ ∃ w ∈ ι x, w ∈ κ y := by
  simp [shares, List.any_eq_true, List.contains_iff_mem]

/-- **Exact projection for shared witnesses**: an inside situation survives iff it is the inside
part of an admitted compatible pair.  The proof is the exchange of the two existentials
"some admitted outside" and "some shared witness". -/
theorem shareSurvivors_mem_iff (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W)
    (i : X → Bool) (o : Y → Bool) (x : X) :
    x ∈ shareSurvivors xs ys ι κ i o ↔ x ∈ (shareJoint xs ys ι κ i o).map Prod.fst := by
  simp only [shareSurvivors, shareJoint, List.mem_filter, List.mem_map, Bool.and_eq_true,
    List.any_eq_true, List.contains_iff_mem, mem_shareMsg, Cascade.Decomposition.mem_lprod,
    shares_iff]
  constructor
  · rintro ⟨hx, hi, w, hw, y, hy, ho, hwy⟩
    exact ⟨(x, y), ⟨⟨hx, hy⟩, ⟨⟨w, hw, hwy⟩, hi⟩, ho⟩, rfl⟩
  · rintro ⟨⟨x', y⟩, ⟨⟨hx, hy⟩, ⟨⟨w, hw, hwy⟩, hi⟩, ho⟩, rfl⟩
    exact ⟨hx, hi, w, hw, y, hy, ho, hwy⟩

/-- **The shared-witness route agrees with the listed evaluator on the joint family**, for every
compatibility given by finite witness lists (in particular the non-difunctional ones). -/
theorem shareRoute_agree (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W)
    (i : X → Bool) (o : Y → Bool) (q : X → A) :
    Agree (shareRoute xs ys ι κ i o q) (eval (shareJoint xs ys ι κ i o) (fun p => q p.1)) := by
  rw [Cascade.Decomposition.eval_proj]
  exact eval_agree_of_mem_iff (shareSurvivors_mem_iff xs ys ι κ i o) q

/-- **The single-value route is the singleton-witness case**: the two routes have the same
survivors. -/
theorem route_eq_shareRoute (xs : List X) (ys : List Y) (ι : X → I) (κ : Y → I) (i : X → Bool)
    (o : Y → Bool) (x : X) :
    x ∈ survivors xs ys ι κ i o ↔ x ∈ shareSurvivors xs ys (fun x => [ι x]) (fun y => [κ y]) i o := by
  simp only [survivors, shareSurvivors, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
    mem_ifaceVals, List.any_eq_true, mem_shareMsg, List.mem_singleton]
  constructor
  · rintro ⟨hx, hi, y, hy, ho, he⟩; exact ⟨hx, hi, ι x, rfl, y, hy, ho, he.symm⟩
  · rintro ⟨hx, hi, w, rfl, y, hy, ho, he⟩; exact ⟨hx, hi, y, hy, ho, he.symm⟩

/-- **The message is exact only for one-sided questions.**  Two joint families with the same
inside parts, the same outside parts and the same message, one correlated and one not: the
message cannot tell them apart, while a question about both sides can. -/
theorem shareMsg_loses_correlation :
    let xs : List Bool := [false, true]
    let ys : List Bool := [false, true]
    let ιd : Bool → List Bool := fun x => [x]
    let ιa : Bool → List Bool := fun _ => [false, true]
    shareMsg ys ιd (fun _ => true) = shareMsg ys ιa (fun _ => true) ∧
      shareSurvivors xs ys ιd ιd (fun _ => true) (fun _ => true) =
        shareSurvivors xs ys ιa ιa (fun _ => true) (fun _ => true) ∧
      (shareJoint xs ys ιd ιd (fun _ => true) (fun _ => true)).length = 2 ∧
      (shareJoint xs ys ιa ιa (fun _ => true) (fun _ => true)).length = 4 := by
  decide

/-! ### Modelled costs (formulas, not instrumented counts) -/

/-- Modelled comparisons of the single-value route. -/
def ifaceCost (xs : List X) (ys : List Y) (κ : Y → I) (o : Y → Bool) : Nat :=
  ys.length + (ys.filter o).length * (ifaceVals ys κ o).length + xs.length * (ifaceVals ys κ o).length

/-- Pair tests for the joint list. -/
def jointCost (xs : List X) (ys : List Y) : Nat := xs.length * ys.length

theorem length_ifaceVals_le (ys : List Y) (κ : Y → I) (o : Y → Bool) :
    (ifaceVals ys κ o).length ≤ ys.length := by
  unfold ifaceVals
  calc _ ≤ ((ys.filter o).map κ).length := (List.dedup_sublist _).length_le
    _ = (ys.filter o).length := List.length_map _
    _ ≤ ys.length := List.length_filter_le _ _

theorem ifaceCost_le (xs : List X) (ys : List Y) (κ : Y → I) (o : Y → Bool) :
    ifaceCost xs ys κ o ≤ ys.length + ys.length * ys.length + jointCost xs ys := by
  unfold ifaceCost jointCost
  have hv := length_ifaceVals_le ys κ o
  have hf : (ys.filter o).length ≤ ys.length := List.length_filter_le _ _
  have h1 : (ys.filter o).length * (ifaceVals ys κ o).length ≤ ys.length * ys.length :=
    Nat.mul_le_mul hf hv
  have h2 : xs.length * (ifaceVals ys κ o).length ≤ xs.length * ys.length := Nat.mul_le_mul_left _ hv
  omega

/-- Modelled comparisons of the shared-witness route: evidence tests, the message (witness list
lengths of admitted outsides, then deduplication against the message), and one membership test
per inside witness against the message.  `wm` bounds the message length. -/
def shareCost (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W) (o : Y → Bool) : Nat :=
  ys.length + ((ys.filter o).flatMap κ).length * (shareMsg ys κ o).length +
    (xs.map (fun x => (ι x).length)).sum * (shareMsg ys κ o).length

/-- The message is never longer than the witnesses of the admitted outsides. -/
theorem length_shareMsg_le (ys : List Y) (κ : Y → List W) (o : Y → Bool) :
    (shareMsg ys κ o).length ≤ ((ys.filter o).flatMap κ).length :=
  (List.dedup_sublist _).length_le

/-- **The modelled cost of the shared-witness route is linear in the inside witnesses for a
fixed message**, and bounded by the square of the outside witnesses plus the inside witnesses
times the outside witnesses. -/
theorem shareCost_le (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W) (o : Y → Bool) :
    shareCost xs ys ι κ o ≤ ys.length + ((ys.filter o).flatMap κ).length * ((ys.filter o).flatMap κ).length +
      (xs.map (fun x => (ι x).length)).sum * ((ys.filter o).flatMap κ).length := by
  unfold shareCost
  have hm := length_shareMsg_le ys κ o
  have h1 := Nat.mul_le_mul_left ((ys.filter o).flatMap κ).length hm
  have h2 := Nat.mul_le_mul_left (xs.map (fun x => (ι x).length)).sum hm
  omega


/-! ### One evidence, many evidences -/

/-- **One inference never needs a set-valued interface**: for any listed family, any compatibility
and any fixed evidences, Boolean single-valued readouts give the route the exact survivors. -/
theorem single_evidence_single_valued (xs : List X) (ys : List Y) (K : X → Y → Bool)
    (i : X → Bool) (o : Y → Bool) :
    ∃ α : X → Bool, ∃ β : Y → Bool, ∀ x,
      x ∈ survivors xs ys α β i o ↔ (x ∈ xs ∧ i x = true ∧ ∃ y ∈ ys, o y = true ∧ K x y = true) := by
  refine ⟨fun x => ys.any (fun y => o y && K x y), fun _ => true, fun x => ?_⟩
  simp only [survivors, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, mem_ifaceVals,
    List.any_eq_true]
  constructor
  · rintro ⟨hx, hi, y, hy, ho, hv⟩
    have h' : ys.any (fun y => o y && K x y) = true := hv.symm
    simp only [List.any_eq_true, Bool.and_eq_true] at h'
    obtain ⟨y', hy', ho', hk'⟩ := h'
    exact ⟨hx, hi, y', hy', ho', hk'⟩
  · rintro ⟨hx, hi, y, hy, ho, hk⟩
    refine ⟨hx, hi, y, hy, ho, ?_⟩
    symm; simp only [List.any_eq_true, Bool.and_eq_true]; exact ⟨y, hy, ho, hk⟩

-- REUSE whole-goal probe: Cascade.Assembly.mem_survivors_point
set_option maxHeartbeats 80000 in
#time example [DecidableEq Y] (xs : List X) (ys : List Y) (α : X → I) (β : Y → I)
    {r : Y} (hr : r ∈ ys) (x : X) :
    x ∈ survivors xs ys α β (fun _ => true) (fun y => decide (y = r)) ↔ x ∈ xs ∧ α x = β r := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Assembly.mem_survivors_point
/-- Under the point evidence "the outside part is `r`", a single-valued route keeps exactly the
inside parts whose interface value is that of `r`. -/
theorem mem_survivors_point [DecidableEq Y] (xs : List X) (ys : List Y) (α : X → I) (β : Y → I)
    {r : Y} (hr : r ∈ ys) (x : X) :
    x ∈ survivors xs ys α β (fun _ => true) (fun y => decide (y = r)) ↔ x ∈ xs ∧ α x = β r := by
  simp only [survivors, List.mem_filter, Bool.true_and, List.contains_iff_mem, mem_ifaceVals,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hx, y, -, rfl, he⟩; exact ⟨hx, he.symm⟩
  · rintro ⟨hx, he⟩; exact ⟨hx, r, hr, rfl, he.symm⟩

end Routes

/-- **Reuse across evidences needs exactly difunctionality.**  A single-valued interface serves every
point evidence of the listed outside parts (for each listed `r`, the route keeps exactly the listed
inside parts compatible with `r`) **iff** the compatibility, restricted to the listed parts, is
difunctional.  So a non-difunctional compatibility needs shared witnesses as soon as one interface
must serve all point evidences, although each single evidence alone never does
(`single_evidence_single_valued`). -/
theorem serves_points_iff_difunctional {X Y : Type} [DecidableEq Y] (xs : List X) (ys : List Y)
    (K : X → Y → Prop) :
    (∃ (I : Type) (_ : DecidableEq I) (α : X → I) (β : Y → I), ∀ r ∈ ys, ∀ x ∈ xs,
        (x ∈ survivors xs ys α β (fun _ => true) (fun y => decide (y = r)) ↔ K x r)) ↔
      ∀ x ∈ xs, ∀ x' ∈ xs, ∀ y ∈ ys, ∀ y' ∈ ys, K x y → K x' y → K x' y' → K x y' := by
  constructor
  · rintro ⟨I, _, α, β, h⟩ x hx x' hx' y hy y' hy' h1 h2 h3
    have e1 := ((mem_survivors_point xs ys α β hy x).1 ((h y hy x hx).2 h1)).2
    have e2 := ((mem_survivors_point xs ys α β hy x').1 ((h y hy x' hx').2 h2)).2
    have e3 := ((mem_survivors_point xs ys α β hy' x').1 ((h y' hy' x' hx').2 h3)).2
    exact (h y' hy' x hx).1 ((mem_survivors_point xs ys α β hy' x).2 ⟨hx, e1.trans (e2.symm.trans e3)⟩)
  · intro hd
    classical
    let K' : {x // x ∈ xs} → {y // y ∈ ys} → Prop := fun x y => K x.1 y.1
    have hd' : Difunctional K' := fun x x' y y' h1 h2 h3 =>
      hd x.1 x.2 x'.1 x'.2 y.1 y.2 y'.1 y'.2 h1 h2 h3
    obtain ⟨J, ι, κ, hJ⟩ := (eqRep_iff_difunctional K').2 hd'
    refine ⟨Option J, inferInstance, fun x => if hx : x ∈ xs then some (ι ⟨x, hx⟩) else none,
      fun y => if hy : y ∈ ys then some (κ ⟨y, hy⟩) else none, fun r hr x hx => ?_⟩
    rw [mem_survivors_point xs ys _ _ hr x]
    simp only [dif_pos hx, dif_pos hr, Option.some.injEq]
    exact ⟨fun ⟨_, h⟩ => (hJ ⟨x, hx⟩ ⟨r, hr⟩).2 h, fun h => ⟨hx, (hJ ⟨x, hx⟩ ⟨r, hr⟩).1 h⟩⟩

/-! ## Separating examples -/

/-! `{(x₀,y₀),(x₀,y₁),(x₁,y₁)}` without `(x₁,y₀)` is not difunctional. -/
namespace NonDifunctional
def K : Bool → Bool → Prop := fun x y => ¬ (x = true ∧ y = false)

theorem not_difunctional : ¬ Difunctional K := fun h =>
  absurd (h true false true false (by simp [K]) (by simp [K]) (by simp [K])) (by simp [K])

theorem not_eqRep : ¬ EqRep K := fun h => not_difunctional ((eqRep_iff_difunctional K).1 h)

/-- The same compatibility through shared witnesses. -/
theorem setRep : ∃ (I : Type) (ι : Bool → Set I) (κ : Bool → Set I),
    ∀ x y, K x y ↔ (ι x ∩ κ y).Nonempty := setRep_always K

/-- **No single-valued interface serves every point evidence** of this compatibility on the four
listed pairs, while each single evidence can be served (`single_evidence_single_valued`). -/
theorem no_single_valued_for_points :
    ¬ ∃ (I : Type) (_ : DecidableEq I) (α : Bool → I) (β : Bool → I), ∀ r ∈ [false, true],
        ∀ x ∈ [false, true],
        (x ∈ survivors [false, true] [false, true] α β (fun _ => true) (fun y => decide (y = r)) ↔
          K x r) := by
  rw [serves_points_iff_difunctional]
  intro h
  exact not_difunctional (fun x x' y y' h1 h2 h3 => h x (by cases x <;> simp) x' (by cases x' <;> simp)
    y (by cases y <;> simp) y' (by cases y' <;> simp) h1 h2 h3)
end NonDifunctional

/-! Amalgamation without saturation: a one-situation family whose readouts identify it with a
situation outside the family. -/
namespace Unsaturated

/-- Situations `false`, `true`; the family is `{true}`; one-point parts and interface. -/
def S : PreSurgery ({true} : Set Bool) Unit Unit Unit := ⟨fun _ => (), fun _ => (), id, id, fun _ _ => rfl⟩

/-- **Amalgamation holds while neither saturation does**: the family amalgamates (its only member
recombines with itself), but right and left saturation of the triple (inside readout, interface
value, outside readout) quantify over the situation `false`, which shares the interface value and is
not in the family. -/
theorem amalg_without_saturation :
    Amalg S ∧ ¬ Cascade.Relational.RightSat (val S) (outRel S) ∧
      ¬ Cascade.Relational.LeftSat (insRel S) (val S) := by
  refine ⟨fun m hm _ _ _ => ⟨m, hm, rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
  · have := h false true () rfl ⟨rfl, rfl⟩
    exact absurd this.1 (by simp)
  · have := h () true false ⟨rfl, rfl⟩ rfl
    exact absurd this.1 (by simp)

end Unsaturated

/-! On a non-rectangular family the product guard is wrong. -/
namespace ProductGuard
abbrev Sit := Bool × Bool × Bool
def Γ : Set Sit := {m | m.1 = m.2.2 ∧ m.2.1 = m.1}

def S : ISurgery Γ (Bool × Bool) Bool Bool where
  ins m := (m.1, m.2.1)
  out m := m.2.2
  ι x := x.1
  κ y := y
  glue x y := (x.1, x.2, y)
  ins_glue _ _ := rfl
  out_glue _ _ := rfl
  compat m hm := hm.1
  amalg m hm m' hm' he := ⟨he, hm.2⟩

theorem guard_wrong :
    Field (restrict Γ (fun m => True ∧ S.out m = true)) (Prod.snd ∘ S.ins) = {true} ∧
      Field (restrict Γ (fun _ => True)) (Prod.snd ∘ S.ins) = Set.univ ∧
      (∃ m ∈ Γ, S.out m = true) := by
  refine ⟨?_, ?_, ⟨(true, true, true), ⟨rfl, rfl⟩, rfl⟩⟩
  · ext b; simp only [Field, restrict, Γ, S, Set.mem_image, Set.mem_setOf_eq, Function.comp,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b', c⟩, ⟨⟨h1, h2⟩, -, h3⟩, rfl⟩; simp_all
    · rintro rfl; exact ⟨(true, true, true), ⟨⟨rfl, rfl⟩, trivial, rfl⟩, rfl⟩
  · ext b; simp only [Field, restrict, Γ, S, Set.mem_image, Set.mem_setOf_eq, Function.comp,
      Set.mem_univ, iff_true, and_true]
    exact ⟨(b, b, b), ⟨rfl, rfl⟩, rfl⟩

/-- Through the single-value route: outside evidence restricting the
interface value restricts the inside answer, where the product guard would report `underdetermined`. -/
theorem route_determined :
    route [(false, false), (true, true)] [false, true] Prod.fst id (fun _ => true) (fun y => y)
        Prod.snd = .determined true ∧
      Cascade.Listed.eval [(false, false), (true, true)] Prod.snd = .underdetermined [false, true] := by
  decide
end ProductGuard

/-! Each side satisfiable, interfaces incompatible: the join is empty. -/
namespace EmptyJoin
-- REUSE whole-goal probe: Cascade.Assembly.EmptyJoin.no_admissible
set_option maxHeartbeats 80000 in
#time example :
    let Γ₁ : Set Bool := {true}
    let Γ₂ : Set Bool := {false}
    Γ₁.Nonempty ∧ Γ₂.Nonempty ∧ join Γ₁ Γ₂ (fun x y => x = y) = ∅ := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Assembly.EmptyJoin.no_admissible
theorem no_admissible :
    let Γ₁ : Set Bool := {true}
    let Γ₂ : Set Bool := {false}
    Γ₁.Nonempty ∧ Γ₂.Nonempty ∧ join Γ₁ Γ₂ (fun x y => x = y) = ∅ := by
  intro Γ₁ Γ₂
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  ext ⟨x, y⟩; simp only [join, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, hy, he⟩
  have hx' : x = true := hx
  have hy' : y = false := hy
  rw [hx', hy'] at he; exact absurd he (by decide)

/-- Through the route: incompatible interfaces give `noAdmissible`, never a local answer. -/
theorem route_noAdmissible :
    route [true] [false] id id (fun _ => true) (fun _ => true) id = .noAdmissible := by decide
end EmptyJoin

/-! Three Boolean pieces with cyclic pairwise inequality: pairwise satisfiable, consistent
marginals, no global assignment (Vorob'ev 1962; compare `Cascade.Decomposition.odd_cycle_not_chain`). -/
namespace CyclicMarginals
theorem cyclic :
    (∃ x y : Bool, x ≠ y) ∧
      (∀ x : Bool, ∃ y : Bool, x ≠ y) ∧ (∀ y : Bool, ∃ x : Bool, x ≠ y) ∧
      ¬ ∃ x y z : Bool, x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  decide
end CyclicMarginals

end Cascade.Assembly
