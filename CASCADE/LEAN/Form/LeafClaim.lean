import Form.Check
import Cascade.Verdict
import Mathlib.Data.List.Sublists

/-!
# Form.LeafClaim — claims that quantify over the leaves of a declared holder

## What a leaf is

In a completion `G` of a presentation, the **leaves** of a declared referent `x` are the leaves of
`G` that belong to `x` through declared containment: the leaves owned by `x` or by a declared
descendant of `x` (`Form.Pres.den`, read in `leafOf`).  A point has exactly one leaf, itself.  An
open interior may have any number of leaves, none of them named: they are anonymous numbers of one
completion.  Nothing identifies a leaf of one completion with a leaf of another, and nothing
identifies a leaf with a bearer of the reference language.

## The claim language

`PF β` extends a vocabulary `β` of **base atoms** (read by a supplied function `B : β → Prop`) with

* `reach s t ℓ` — some walk of `1 … ℓ` connections leads from the endpoint `s` to the endpoint `t`,
  where an endpoint is either **some leaf of a named referent** (`End.names xs`, exactly the
  endpoints of the route question `Form.Pres.Ans`) or **the leaf bound to a variable** (`End.var i`);
* `within i x` — the leaf bound to `i` is a leaf of `x`;
* `same i j` — the leaves bound to `i` and `j` are the same leaf of this completion;
* `ex i x φ` / `all i x φ` — some / every leaf of `x`, bound to `i`, satisfies `φ`;
* `not`, `and`, `or`.

Holder names are read through a **resolver** `res : ℕ → Option ℕ`: over a presentation the names are
the declared referents themselves (`res = some`); over a joint situation they are descriptions, and a
name resolves to the description's referent (`Form.LeafClaimJoint`).

## Binding, scope and non-denotation (`holds_congr`, `holds_ex_shadow`, `not_holds_reach_unbound_src`)

A quantifier binds its variable in its body, and only there; an inner quantifier on the same
variable shadows the outer one.  A variable may stand as an endpoint of a route atom, so one bound
leaf can be required to reach two targets (a **shared witness**), where two quantifiers give two
possibly different leaves (**independent witnesses**).  An atom about an unbound variable is false,
as an atom about a name that denotes nothing (`Cascade.Language.not_sat_rel_of_none`): no fact is
manufactured from a variable.  A name that resolves to nothing has no leaves.

## Empty holders and presuppositions (`holds_ex_of_none`, `holds_all_of_none`, `presupposing_inapplicable_iff`)

The quantifiers are classical: over a holder with no leaf, `ex` is false and `all` is true.  An
unsettled referent may have no leaf in an admissible completion; a settled one always has one
(`leafOf_of_settled`).  The *question* built from a claim carries its existence presuppositions
explicitly (`PQ.presupposing`): it is **inapplicable** in a completion where a presupposed holder has
no leaf, and answers yes or no from the claim elsewhere.  The **standard question** of a claim
(`PQ.std`) presupposes every holder its quantifiers range over.  So "every leaf of `B` reaches the
furnace" is neither yes (vacuously) nor "some leaf of `B` reaches the furnace" no where `B` has no
leaf: both are inapplicable there, and inapplicable stays apart from no.  The classical quantifier
is kept inside claims, so that compound claims ("`B` has no leaf, or every leaf of `B` drains")
remain expressible and the translation into the completion signature is the plain sorted quantifier.
Presupposing that holders have leaves is the same as settling their existence (`completes_settle_iff`).

## Transport (`holds_map_posEx`, `holds_map_positive`)

A map of completions that carries connections to connections, leaves to leaves and declared
containment forward (`LeafMap`) carries every **positive existential** claim forward (no negation, no
`all`).  If moreover every leaf of the target is the image of a leaf of the source
(`OntoLeaves`), it carries every **positive** claim forward (`all` allowed, no negation).

## Deciding possibility of yes (`possYes_posEx`, `possYes_positive`)

Every completion maps into the top (`Form.Pres.toTop`), so a positive existential claim holds in some
completion iff it holds in the top.  For positive claims with universal quantifiers the top is not
enough (`Form.LeafClaimCases`): a holder present in the top may be absent from a completion and so not
be quantified over there.  Every completion maps **onto the leaves of** the top restricted to the
holders it actually uses (`topOn`, `presentHolders`), so a positive claim holds in some completion
iff it holds in one of the finitely many restricted tops that are themselves completions
(`possYes_positive`, decided by `possYesPositiveB`).  The number of restricted tops is `2ⁿ` for `n`
holders: a finite case analysis, not a tractability claim.
-/

namespace Form
namespace LeafClaim

/-! ## Syntax -/

/-- An endpoint of a route atom. -/
inductive End where
  /-- some leaf of some referent named in the list -/
  | names (xs : List Nat)
  /-- the leaf bound to the variable -/
  | var (i : Nat)
  deriving DecidableEq, Repr

/-- **Leaf-quantified claims** over base atoms `β`. -/
inductive PF (β : Type) where
  | tt
  | ff
  /-- an atom of the underlying vocabulary, read by the supplied reading -/
  | base (b : β)
  /-- a walk of `1 … ℓ` connections from the endpoint `s` to the endpoint `t` -/
  | reach (s t : End) (ℓ : Nat)
  /-- the leaf bound to `i` is a leaf of the holder named `x` -/
  | within (i x : Nat)
  /-- the leaves bound to `i` and `j` are the same leaf -/
  | same (i j : Nat)
  /-- some leaf of the holder named `x`, bound to `i`, satisfies the body -/
  | ex (i x : Nat) (φ : PF β)
  /-- every leaf of the holder named `x`, bound to `i`, satisfies the body -/
  | all (i x : Nat) (φ : PF β)
  | not (φ : PF β)
  | and (φ ψ : PF β)
  | or (φ ψ : PF β)
  deriving DecidableEq, Repr

/-- Claims with no base atoms: the leaf language over a presentation alone. -/
abbrev Claim := PF Empty

/-- Values of leaf variables (`none`: unbound). -/
abbrev Env := Nat → Option Nat

/-- The empty environment (for sentences). -/
def Env.empty : Env := fun _ => none

/-- An environment carried along a map of leaves. -/
def Env.map (f : Nat → Nat) (ρ : Env) : Env := fun i => (ρ i).map f

theorem Env.map_update (f : Nat → Nat) (ρ : Env) (i a : Nat) :
    Env.map f (Function.update ρ i (some a)) = Function.update (Env.map f ρ) i (some (f a)) := by
  funext j
  by_cases h : j = i
  · subst h; simp [Env.map]
  · simp [Env.map, Function.update_of_ne h]

@[simp] theorem Env.map_empty (f : Nat → Nat) : Env.map f Env.empty = Env.empty := rfl

/-! ## Semantics -/

variable {β : Type}

/-- `a` is a **leaf** of the holder named `x` in `G`: a leaf of `G` that belongs, through declared
containment, to the referent `x` resolves to. -/
def leafOf (P : Pres) (G : Comp) (res : Nat → Option Nat) (x a : Nat) : Prop :=
  a ∈ G.leaves ∧ ∃ y, res x = some y ∧ P.den G y a

/-- The leaves an endpoint stands for. -/
def End.mem (P : Pres) (G : Comp) (res : Nat → Option Nat) (ρ : Env) : End → Nat → Prop
  | .names xs, a => ∃ y ∈ xs.filterMap res, P.den G y a
  | .var i, a => ρ i = some a

/-- **The meaning of a leaf claim** in one completion, under a resolver of holder names, a
reading `B` of base atoms and an environment of leaf variables. -/
def PF.holds (P : Pres) (G : Comp) (res : Nat → Option Nat) (B : β → Prop) : Env → PF β → Prop
  | _, .tt => True
  | _, .ff => False
  | _, .base b => B b
  | ρ, .reach s t ℓ => RouteP G.E (s.mem P G res ρ) (t.mem P G res ρ) ℓ
  | ρ, .within i x => ∃ a, ρ i = some a ∧ leafOf P G res x a
  | ρ, .same i j => ∃ a, ρ i = some a ∧ ρ j = some a
  | ρ, .ex i x φ => ∃ a, leafOf P G res x a ∧ PF.holds P G res B (Function.update ρ i (some a)) φ
  | ρ, .all i x φ => ∀ a, leafOf P G res x a → PF.holds P G res B (Function.update ρ i (some a)) φ
  | ρ, .not φ => ¬ PF.holds P G res B ρ φ
  | ρ, .and φ ψ => PF.holds P G res B ρ φ ∧ PF.holds P G res B ρ ψ
  | ρ, .or φ ψ => PF.holds P G res B ρ φ ∨ PF.holds P G res B ρ ψ

/-- The reading of base atoms of the leaf language over a presentation: there are none. -/
def noBase : Empty → Prop := fun e => e.elim

/-- The meaning of a claim of the leaf language over a presentation (holder names are declared
referents; there are no base atoms). -/
def Claim.holds (P : Pres) (G : Comp) (ρ : Env) (φ : Claim) : Prop :=
  PF.holds P G some noBase ρ φ

theorem End.mem_names_some (P : Pres) (G : Comp) (ρ : Env) (xs : List Nat) (a : Nat) :
    End.mem P G some ρ (.names xs) a ↔ ∃ y ∈ xs, P.den G y a := by
  simp [End.mem]

/-- The route question is the leaf claim `reach (names S) (names T) ℓ`. -/
theorem holds_reach_names (P : Pres) (G : Comp) (B : β → Prop) (ρ : Env) (S T : List Nat) (ℓ : Nat) :
    PF.holds P G some B ρ (.reach (.names S) (.names T) ℓ) ↔ P.Ans G S T ℓ := by
  have h : ∀ xs, End.mem P G some ρ (.names xs) = fun a => ∃ y ∈ xs, P.den G y a := by
    intro xs; funext a; simp [End.mem]
  simp only [PF.holds, Pres.Ans, h]

/-! ## Variables, binding and scope -/

/-- The variables of an endpoint. -/
def End.vars : End → List Nat
  | .names _ => []
  | .var i => [i]

/-- The **free** leaf variables of a claim. -/
def PF.free : PF β → List Nat
  | .tt | .ff | .base _ => []
  | .reach s t _ => s.vars ++ t.vars
  | .within i _ => [i]
  | .same i j => [i, j]
  | .ex i _ φ | .all i _ φ => (PF.free φ).filter (fun j => j != i)
  | .not φ => PF.free φ
  | .and φ ψ | .or φ ψ => PF.free φ ++ PF.free ψ

/-- Every variable occurrence, bound or free. -/
def PF.vars : PF β → List Nat
  | .tt | .ff | .base _ => []
  | .reach s t _ => s.vars ++ t.vars
  | .within i _ => [i]
  | .same i j => [i, j]
  | .ex i _ φ | .all i _ φ => i :: PF.vars φ
  | .not φ => PF.vars φ
  | .and φ ψ | .or φ ψ => PF.vars φ ++ PF.vars ψ

/-- The holder names a claim quantifies over. -/
def PF.holderNames : PF β → List Nat
  | .tt | .ff | .base _ | .reach _ _ _ | .within _ _ | .same _ _ => []
  | .ex _ x φ | .all _ x φ => x :: PF.holderNames φ
  | .not φ => PF.holderNames φ
  | .and φ ψ | .or φ ψ => PF.holderNames φ ++ PF.holderNames ψ

/-- The referents a claim names: quantified holders, `within` holders and route endpoints. -/
def PF.names : PF β → List Nat
  | .tt | .ff | .base _ | .same _ _ => []
  | .reach s t _ => (match s with | .names xs => xs | .var _ => []) ++
      (match t with | .names xs => xs | .var _ => [])
  | .within _ x => [x]
  | .ex _ x φ | .all _ x φ => x :: PF.names φ
  | .not φ => PF.names φ
  | .and φ ψ | .or φ ψ => PF.names φ ++ PF.names ψ

section Scope
variable (P : Pres) (G : Comp) (res : Nat → Option Nat) (B : β → Prop)

theorem End.mem_congr {ρ ρ' : Env} (e : End) (h : ∀ i ∈ e.vars, ρ i = ρ' i) :
    e.mem P G res ρ = e.mem P G res ρ' := by
  cases e with
  | names xs => rfl
  | var i => funext a; simp [End.mem, h i (by simp [End.vars])]

/-- **Scope.** The meaning of a claim depends on the environment only at its free variables. -/
theorem holds_congr : ∀ (φ : PF β) {ρ ρ' : Env}, (∀ i ∈ φ.free, ρ i = ρ' i) →
    (PF.holds P G res B ρ φ ↔ PF.holds P G res B ρ' φ)
  | .tt, _, _, _ => Iff.rfl
  | .ff, _, _, _ => Iff.rfl
  | .base _, _, _, _ => Iff.rfl
  | .reach s t ℓ, ρ, ρ', h => by
    simp only [PF.holds]
    rw [End.mem_congr P G res s (fun i hi => h i (by simp [PF.free, hi])),
      End.mem_congr P G res t (fun i hi => h i (by simp [PF.free, hi]))]
  | .within i x, ρ, ρ', h => by simp only [PF.holds, h i (by simp [PF.free])]
  | .same i j, ρ, ρ', h => by
    simp only [PF.holds, h i (by simp [PF.free]), h j (by simp [PF.free])]
  | .ex i x φ, ρ, ρ', h => by
    simp only [PF.holds]
    refine exists_congr (fun a => and_congr Iff.rfl (holds_congr φ (fun j hj => ?_)))
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j (by simp [PF.free, hj, hji])
  | .all i x φ, ρ, ρ', h => by
    simp only [PF.holds]
    refine forall_congr' (fun a => imp_congr Iff.rfl (holds_congr φ (fun j hj => ?_)))
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j (by simp [PF.free, hj, hji])
  | .not φ, ρ, ρ', h => by
    simp only [PF.holds]; exact not_congr (holds_congr φ (fun j hj => h j (by simp [PF.free, hj])))
  | .and φ ψ, ρ, ρ', h => by
    simp only [PF.holds]
    exact and_congr (holds_congr φ (fun j hj => h j (by simp [PF.free, hj])))
      (holds_congr ψ (fun j hj => h j (by simp [PF.free, hj])))
  | .or φ ψ, ρ, ρ', h => by
    simp only [PF.holds]
    exact or_congr (holds_congr φ (fun j hj => h j (by simp [PF.free, hj])))
      (holds_congr ψ (fun j hj => h j (by simp [PF.free, hj])))

/-- A claim with no free variable means the same under every environment. -/
theorem holds_closed {φ : PF β} (hφ : φ.free = []) (ρ ρ' : Env) :
    PF.holds P G res B ρ φ ↔ PF.holds P G res B ρ' φ :=
  holds_congr P G res B φ (fun i hi => by simp [hφ] at hi)

/-- **Shadowing.** An inner quantifier on the same variable binds it afresh: the outer one only
requires the outer holder to have a leaf. -/
theorem holds_ex_shadow (i x y : Nat) (φ : PF β) (ρ : Env) :
    PF.holds P G res B ρ (.ex i x (.ex i y φ)) ↔
      (∃ a, leafOf P G res x a) ∧ PF.holds P G res B ρ (.ex i y φ) := by
  simp only [PF.holds, Function.update_idem]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨⟨a, ha⟩, b, hb, h⟩
  · rintro ⟨⟨a, ha⟩, b, hb, h⟩; exact ⟨a, ha, b, hb, h⟩

/-- **Unbound variables denote nothing**: a route from an unbound variable is false. -/
theorem not_holds_reach_unbound_src {i : Nat} {ρ : Env} (h : ρ i = none) (t : End) (ℓ : Nat) :
    ¬ PF.holds P G res B ρ (.reach (.var i) t ℓ) := by
  rintro ⟨a, c, k, ha, -⟩; simp [End.mem, h] at ha

/-- A route to an unbound variable is false. -/
theorem not_holds_reach_unbound_dst {i : Nat} {ρ : Env} (h : ρ i = none) (s : End) (ℓ : Nat) :
    ¬ PF.holds P G res B ρ (.reach s (.var i) ℓ) := by
  rintro ⟨a, c, k, -, hc, -⟩; simp [End.mem, h] at hc

/-- `within` and `same` about an unbound variable are false. -/
theorem not_holds_within_unbound {i : Nat} {ρ : Env} (h : ρ i = none) (x : Nat) :
    ¬ PF.holds P G res B ρ (.within i x) := by
  rintro ⟨a, ha, -⟩; simp [h] at ha

/-- **Empty holders, existential.** Over a holder with no leaf, `ex` is false. -/
theorem holds_ex_of_none {x : Nat} (h : ¬ ∃ a, leafOf P G res x a) (i : Nat) (φ : PF β) (ρ : Env) :
    ¬ PF.holds P G res B ρ (.ex i x φ) := by
  rintro ⟨a, ha, -⟩; exact h ⟨a, ha⟩

/-- **Empty holders, universal.** Over a holder with no leaf, `all` is true. -/
theorem holds_all_of_none {x : Nat} (h : ¬ ∃ a, leafOf P G res x a) (i : Nat) (φ : PF β) (ρ : Env) :
    PF.holds P G res B ρ (.all i x φ) :=
  fun a ha => absurd ⟨a, ha⟩ h

/-- A name that resolves to nothing has no leaves. -/
theorem no_leafOf_of_res_none {x : Nat} (h : res x = none) : ¬ ∃ a, leafOf P G res x a := by
  rintro ⟨a, -, y, hy, -⟩; rw [h] at hy; cases hy

/-- **A shared witness gives independent witnesses**: if one leaf of `x` reaches both targets,
then some leaf reaches the first and some leaf reaches the second.  The converse fails
(`Form.LeafClaimCases.Supply.witnesses_separate`). -/
theorem holds_shared_imp_independent (i j x : Nat) (Ss Ts : List Nat) (ℓ ℓ' : Nat) (ρ : Env)
    (h : PF.holds P G res B ρ (.ex i x (.and (.reach (.var i) (.names Ss) ℓ) (.reach (.var i) (.names Ts) ℓ')))) :
    PF.holds P G res B ρ (.and (.ex i x (.reach (.var i) (.names Ss) ℓ))
      (.ex j x (.reach (.var j) (.names Ts) ℓ'))) := by
  obtain ⟨a, ha, h1, h2⟩ := h
  have hv : ∀ k, End.mem P G res (Function.update ρ k (some a)) (.var k) = fun b => b = a := by
    intro k; funext b; simp [End.mem, eq_comm]
  refine ⟨⟨a, ha, h1⟩, a, ha, ?_⟩
  simp only [PF.holds] at h2 ⊢
  rw [hv j]; rw [hv i] at h2
  exact h2

end Scope

/-- A settled declared referent has a leaf in every completion. -/
theorem leafOf_of_settled {P : Pres} {G : Comp} (hG : P.Completes G) {x : Nat} (hx : x ∈ P.refs)
    (hu : x ∉ P.unsettled) : ∃ a, leafOf P G some x a := by
  obtain ⟨a, ha, hd⟩ := hG.pres x hx hu
  exact ⟨a, ha, x, rfl, hd⟩

/-- The meaning of a claim depends on the presentation only through declared containment. -/
theorem PF.holds_den_congr {P Q : Pres} {G : Comp} (h : ∀ y a, Q.den G y a ↔ P.den G y a)
    (res : Nat → Option Nat) (B : β → Prop) :
    ∀ (φ : PF β) (ρ : Env), PF.holds Q G res B ρ φ ↔ PF.holds P G res B ρ φ := by
  have hp : ∀ x a, leafOf Q G res x a ↔ leafOf P G res x a := by
    intro x a; simp only [leafOf, h]
  have he : ∀ (ρ : Env) (e : End), e.mem Q G res ρ = e.mem P G res ρ := by
    intro ρ e; funext a; cases e <;> simp [End.mem, h]
  intro φ
  induction φ with
  | tt => intro ρ; exact Iff.rfl
  | ff => intro ρ; exact Iff.rfl
  | base b => intro ρ; exact Iff.rfl
  | reach s t ℓ => intro ρ; simp only [PF.holds, he]
  | within i x => intro ρ; simp only [PF.holds, hp]
  | same i j => intro ρ; exact Iff.rfl
  | ex i x φ ih => intro ρ; simp only [PF.holds, hp, ih]
  | all i x φ ih => intro ρ; simp only [PF.holds, hp, ih]
  | not φ ih => intro ρ; simp only [PF.holds, ih]
  | and φ ψ ih1 ih2 => intro ρ; simp only [PF.holds, ih1, ih2]
  | or φ ψ ih1 ih2 => intro ρ; simp only [PF.holds, ih1, ih2]

/-! ## Questions with existence presuppositions -/

/-- "The holder named `x` has a leaf." -/
def PF.has (x : Nat) : PF β := .ex 0 x .tt

/-- A finite conjunction. -/
def PF.conj : List (PF β) → PF β
  | [] => .tt
  | φ :: φs => .and φ (PF.conj φs)

section Questions
variable (P : Pres) (G : Comp) (res : Nat → Option Nat) (B : β → Prop)

theorem holds_has (x : Nat) (ρ : Env) :
    PF.holds P G res B ρ (PF.has x) ↔ ∃ a, leafOf P G res x a := by
  simp [PF.has, PF.holds]

theorem holds_conj (ρ : Env) : ∀ φs : List (PF β),
    PF.holds P G res B ρ (PF.conj φs) ↔ ∀ φ ∈ φs, PF.holds P G res B ρ φ
  | [] => by simp [PF.conj, PF.holds]
  | φ :: φs => by simp [PF.conj, PF.holds, holds_conj ρ φs]

theorem holds_conj_has (ρ : Env) (xs : List Nat) :
    PF.holds P G res B ρ (PF.conj (xs.map PF.has)) ↔ ∀ x ∈ xs, ∃ a, leafOf P G res x a := by
  rw [holds_conj]; simp [holds_has]

end Questions

/-- A polar question about leaves: a presupposition and a body. -/
structure PQ (β : Type) where
  pre : PF β
  body : PF β
  deriving Repr

/-- The question of a claim that **presupposes** that each listed holder has a leaf. -/
def PQ.presupposing (xs : List Nat) (φ : PF β) : PQ β := ⟨PF.conj (xs.map PF.has), φ⟩

/-- **The standard question** of a claim: it presupposes that every holder its quantifiers range over
has a leaf. -/
def PQ.std (φ : PF β) : PQ β := PQ.presupposing φ.holderNames φ

open Classical in
/-- The answer of a question in one completion (sentences: the empty environment). -/
noncomputable def PQ.answer (P : Pres) (G : Comp) (res : Nat → Option Nat) (B : β → Prop) (q : PQ β) :
    Cascade.Ans :=
  if PF.holds P G res B Env.empty q.pre then
    (if PF.holds P G res B Env.empty q.body then .yes else .no)
  else .inapplicable

section Answers
variable (P : Pres) (G : Comp) (res : Nat → Option Nat) (B : β → Prop)

theorem PQ.answer_yes_iff (q : PQ β) : q.answer P G res B = .yes ↔
    PF.holds P G res B Env.empty q.pre ∧ PF.holds P G res B Env.empty q.body := by
  unfold PQ.answer; split_ifs <;> simp_all

theorem PQ.answer_no_iff (q : PQ β) : q.answer P G res B = .no ↔
    PF.holds P G res B Env.empty q.pre ∧ ¬ PF.holds P G res B Env.empty q.body := by
  unfold PQ.answer; split_ifs <;> simp_all

theorem PQ.answer_inapplicable_iff (q : PQ β) : q.answer P G res B = .inapplicable ↔
    ¬ PF.holds P G res B Env.empty q.pre := by
  unfold PQ.answer; split_ifs <;> simp_all

/-- **Presupposition failure is inapplicability**: a presupposing question is inapplicable exactly
where some presupposed holder has no leaf. -/
theorem presupposing_inapplicable_iff (xs : List Nat) (φ : PF β) :
    (PQ.presupposing xs φ).answer P G res B = .inapplicable ↔ ∃ x ∈ xs, ¬ ∃ a, leafOf P G res x a := by
  rw [PQ.answer_inapplicable_iff]
  simp only [PQ.presupposing, holds_conj_has, not_forall, exists_prop]

open Classical in
/-- Where every presupposed holder has a leaf, the answer is the truth value of the claim. -/
theorem presupposing_answer_of_present (xs : List Nat) (φ : PF β)
    (h : ∀ x ∈ xs, ∃ a, leafOf P G res x a) :
    (PQ.presupposing xs φ).answer P G res B =
      (if PF.holds P G res B Env.empty φ then Cascade.Ans.yes else Cascade.Ans.no) := by
  have hp : PF.holds P G res B Env.empty (PQ.presupposing xs φ).pre := by
    simp only [PQ.presupposing, holds_conj_has]; exact h
  unfold PQ.answer; simp only [hp, ite_true]; rfl

end Answers

/-- Over a presentation: the standard question of a claim about settled declared holders is never
inapplicable. -/
theorem std_ne_inapplicable_of_settled {P : Pres} {G : Comp} (hG : P.Completes G) (B : β → Prop)
    (φ : PF β) (h : ∀ x ∈ φ.holderNames, x ∈ P.refs ∧ x ∉ P.unsettled) :
    (PQ.std φ).answer P G some B ≠ .inapplicable := by
  unfold PQ.std
  rw [Ne, presupposing_inapplicable_iff]
  rintro ⟨x, hx, hn⟩
  exact hn (leafOf_of_settled hG (h x hx).1 (h x hx).2)

/-! ## The family of completions of a presentation -/

/-- `a` is a possible answer of a leaf question over the completions of `P`. -/
def PQ.Possible (P : Pres) (q : PQ Empty) (a : Cascade.Ans) : Prop :=
  ∃ G, P.Completes G ∧ q.answer P G some noBase = a

open Classical in
/-- **The semantic verdict** of a leaf question over the completions of a presentation. -/
noncomputable def PQ.verdict (P : Pres) (q : PQ Empty) : Cascade.Verdict :=
  Cascade.Verdict.ofPoss ⟨decide (q.Possible P .yes), decide (q.Possible P .no),
    decide (q.Possible P .inapplicable)⟩

section Family
variable (P : Pres)

theorem PQ.possible_yes_iff (q : PQ Empty) : q.Possible P .yes ↔
    ∃ G, P.Completes G ∧ Claim.holds P G Env.empty q.pre ∧ Claim.holds P G Env.empty q.body := by
  simp only [PQ.Possible, PQ.answer_yes_iff, Claim.holds]

theorem PQ.possible_no_iff (q : PQ Empty) : q.Possible P .no ↔
    ∃ G, P.Completes G ∧ Claim.holds P G Env.empty q.pre ∧ ¬ Claim.holds P G Env.empty q.body := by
  simp only [PQ.Possible, PQ.answer_no_iff, Claim.holds]

theorem PQ.possible_inapplicable_iff (q : PQ Empty) : q.Possible P .inapplicable ↔
    ∃ G, P.Completes G ∧ ¬ Claim.holds P G Env.empty q.pre := by
  simp only [PQ.Possible, PQ.answer_inapplicable_iff, Claim.holds]

/-- The verdict is computed from any `Poss` that records the possible answers exactly. -/
theorem PQ.verdict_eq_ofPoss (q : PQ Empty) (p : Cascade.Poss)
    (hy : p.yes = true ↔ q.Possible P .yes) (hn : p.no = true ↔ q.Possible P .no)
    (hi : p.inap = true ↔ q.Possible P .inapplicable) :
    q.verdict P = Cascade.Verdict.ofPoss p := by
  unfold PQ.verdict
  congr 1
  rcases p with ⟨y, n, i⟩
  simp only at hy hn hi
  simp only [Cascade.Poss.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases y <;> simp_all
  · cases n <;> simp_all
  · cases i <;> simp_all

open Classical in
/-- A determined verdict means: some completion, and every completion gives the answer. -/
theorem PQ.verdict_determined_iff (q : PQ Empty) (a : Cascade.Ans) :
    q.verdict P = .determined a ↔
      (∃ G, P.Completes G) ∧ ∀ G, P.Completes G → q.answer P G some noBase = a := by
  unfold PQ.verdict
  rw [Cascade.Verdict.ofPoss_determined_iff]
  have hhas : ∀ b, (Cascade.Poss.mk (decide (q.Possible P .yes)) (decide (q.Possible P .no))
      (decide (q.Possible P .inapplicable))).has b = true ↔ q.Possible P b := by
    intro b; cases b <;> simp [Cascade.Poss.has]
  simp only [hhas]
  constructor
  · intro h
    obtain ⟨G, hG, _⟩ := (h a).2 rfl
    exact ⟨⟨G, hG⟩, fun G' hG' => (h _).1 ⟨G', hG', rfl⟩⟩
  · rintro ⟨⟨G0, hG0⟩, hall⟩ b
    constructor
    · rintro ⟨G, hG, rfl⟩; exact hall G hG
    · rintro rfl; exact ⟨G0, hG0, hall G0 hG0⟩

theorem ofPoss_underdetermined_eq {p0 p : Cascade.Poss}
    (h : Cascade.Verdict.ofPoss p0 = .underdetermined p) : p = p0 := by
  rcases p0 with ⟨_ | _, _ | _, _ | _⟩ <;> simp [Cascade.Verdict.ofPoss] at h <;> exact h.symm

open Classical in
/-- An underdetermined verdict records exactly the possible answers. -/
theorem PQ.verdict_underdetermined {q : PQ Empty} {p : Cascade.Poss}
    (h : q.verdict P = .underdetermined p) :
    (p.yes = true ↔ q.Possible P .yes) ∧ (p.no = true ↔ q.Possible P .no) ∧
      (p.inap = true ↔ q.Possible P .inapplicable) := by
  unfold PQ.verdict at h
  have := ofPoss_underdetermined_eq h
  subst this
  simp

end Family

/-! ## Presupposition as settled existence -/

/-- The presentation in which the listed referents are settled to exist. -/
def _root_.Form.Pres.settle (P : Pres) (xs : List Nat) : Pres :=
  { P with unsettled := P.unsettled.filter (fun x => !decide (x ∈ xs)) }

theorem settle_ups (P : Pres) (xs : List Nat) (o : Nat) : (P.settle xs).ups o = P.ups o := by
  unfold Pres.ups
  exact P.upsF_congr (P.settle xs) P.refs.length o (fun _ _ => rfl)

theorem settle_upsO (P : Pres) (xs : List Nat) (o : Option Nat) : (P.settle xs).upsO o = P.upsO o := by
  cases o <;> simp [Pres.upsO, settle_ups]

theorem settle_den (P : Pres) (xs : List Nat) (G : Comp) (y a : Nat) :
    (P.settle xs).den G y a ↔ P.den G y a := by
  simp only [Pres.den, settle_ups]

theorem settle_lic (P : Pres) (xs : List Nat) (oa oc : Option Nat) :
    (P.settle xs).lic oa oc = P.lic oa oc := by
  simp only [Pres.lic, Pres.excl, Pres.sameSide, Pres.auth, Pres.sepD, settle_upsO, settle_ups]
  rfl

theorem settle_struct (P : Pres) (xs : List Nat) : (P.settle xs).struct = P.struct := by
  simp only [Pres.struct, settle_ups]
  rfl

/-- **Settling is presupposing.** A completion of the settled presentation is exactly a completion
in which every listed declared referent has a leaf. -/
theorem completes_settle_iff {P : Pres} {G : Comp} {xs : List Nat} :
    (P.settle xs).Completes G ↔ P.Completes G ∧ ∀ x ∈ xs, x ∈ P.refs → ∃ a, leafOf P G some x a := by
  have hmem : ∀ x, x ∈ (P.settle xs).unsettled ↔ x ∈ P.unsettled ∧ x ∉ xs := by
    intro x; simp [Pres.settle]
  have hd := settle_den P xs G
  have hl := settle_lic P xs
  constructor
  · intro h
    refine ⟨⟨h.edges, h.own, fun x hx hu => ?_, fun e he => by rw [← hl]; exact h.lic e he,
      fun e he => ?_⟩, fun x hx hr => ?_⟩
    · obtain ⟨a, ha, had⟩ := h.pres x hx (fun hm => hu ((hmem x).1 hm).1)
      exact ⟨a, ha, (hd x a).1 had⟩
    · obtain ⟨f, hf, h1, h2⟩ := h.kn e he
      exact ⟨f, hf, (hd _ _).1 h1, (hd _ _).1 h2⟩
    · obtain ⟨a, ha, had⟩ := h.pres x hr (fun hm => ((hmem x).1 hm).2 hx)
      exact ⟨a, ha, x, rfl, (hd x a).1 had⟩
  · rintro ⟨h, hx⟩
    refine ⟨h.edges, h.own, fun x hr hu => ?_, fun e he => by rw [hl]; exact h.lic e he,
      fun e he => ?_⟩
    · by_cases hxs : x ∈ xs
      · obtain ⟨a, ha, y, hy, had⟩ := hx x hxs hr
        cases hy; exact ⟨a, ha, (hd x a).2 had⟩
      · obtain ⟨a, ha, had⟩ := h.pres x hr (fun hm => hu ((hmem x).2 ⟨hm, hxs⟩))
        exact ⟨a, ha, (hd x a).2 had⟩
    · obtain ⟨f, hf, h1, h2⟩ := h.kn e he
      exact ⟨f, hf, (hd _ _).2 h1, (hd _ _).2 h2⟩

theorem Claim.holds_settle (P : Pres) (xs : List Nat) (G : Comp) (ρ : Env) (φ : Claim) :
    Claim.holds (P.settle xs) G ρ φ ↔ Claim.holds P G ρ φ :=
  PF.holds_den_congr (settle_den P xs G) some noBase φ ρ

section Presupposing
variable {P : Pres} {xs : List Nat} (φ : Claim)

/-- Possible yes of a presupposing question: the claim holds in a completion of the settled
presentation. -/
theorem presupposing_yes_iff (hxs : ∀ x ∈ xs, x ∈ P.refs) :
    (PQ.presupposing xs φ).Possible P .yes ↔
      ∃ G, (P.settle xs).Completes G ∧ Claim.holds P G Env.empty φ := by
  rw [PQ.possible_yes_iff]
  simp only [Claim.holds, PQ.presupposing, holds_conj_has, completes_settle_iff]
  constructor
  · rintro ⟨G, hG, hp, hb⟩; exact ⟨G, ⟨hG, fun x hx _ => hp x hx⟩, hb⟩
  · rintro ⟨G, ⟨hG, hp⟩, hb⟩; exact ⟨G, hG, fun x hx => hp x hx (hxs x hx), hb⟩

/-- Possible no of a presupposing question: the claim fails in a completion of the settled
presentation. -/
theorem presupposing_no_iff (hxs : ∀ x ∈ xs, x ∈ P.refs) :
    (PQ.presupposing xs φ).Possible P .no ↔
      ∃ G, (P.settle xs).Completes G ∧ ¬ Claim.holds P G Env.empty φ := by
  rw [PQ.possible_no_iff]
  simp only [Claim.holds, PQ.presupposing, holds_conj_has, completes_settle_iff]
  constructor
  · rintro ⟨G, hG, hp, hb⟩; exact ⟨G, ⟨hG, fun x hx _ => hp x hx⟩, hb⟩
  · rintro ⟨G, ⟨hG, hp⟩, hb⟩; exact ⟨G, hG, fun x hx => hp x hx (hxs x hx), hb⟩

/-- Possible inapplicability of a presupposing question: some completion gives some presupposed
holder no leaf. -/
theorem presupposing_inapplicable_possible_iff :
    (PQ.presupposing xs φ).Possible P .inapplicable ↔
      ∃ x ∈ xs, ∃ G, P.Completes G ∧ ¬ ∃ a, leafOf P G some x a := by
  rw [PQ.possible_inapplicable_iff]
  simp only [Claim.holds, PQ.presupposing, holds_conj_has, not_forall, exists_prop]
  constructor
  · rintro ⟨G, hG, x, hx, hn⟩; exact ⟨x, hx, G, hG, hn⟩
  · rintro ⟨x, hx, G, hG, hn⟩; exact ⟨G, hG, x, hx, hn⟩

end Presupposing

/-! ## Evaluation in one given finite structure -/

/-- The leaves an endpoint stands for, listed. -/
def End.leavesB (P : Pres) (G : Comp) (res : Nat → Option Nat) (ρ : Env) : End → List Nat
  | .names xs => G.leaves.filter (fun a => (xs.filterMap res).any (fun y => P.denB G y a))
  | .var i => (ρ i).toList

/-- **Executable evaluation** of a claim in one given structure. -/
def PF.evalB (P : Pres) (G : Comp) (res : Nat → Option Nat) (bB : β → Bool) : Env → PF β → Bool
  | _, .tt => true
  | _, .ff => false
  | _, .base b => bB b
  | ρ, .reach s t ℓ => routeB G.E (s.leavesB P G res ρ) (t.leavesB P G res ρ) ℓ
  | ρ, .within i x => match ρ i, res x with
    | some a, some y => decide (a ∈ G.leaves) && P.denB G y a
    | _, _ => false
  | ρ, .same i j => match ρ i, ρ j with
    | some a, some b => a == b
    | _, _ => false
  | ρ, .ex i x φ => match res x with
    | some y => G.leaves.any (fun a => P.denB G y a && PF.evalB P G res bB (Function.update ρ i (some a)) φ)
    | none => false
  | ρ, .all i x φ => match res x with
    | some y => G.leaves.all (fun a => !P.denB G y a || PF.evalB P G res bB (Function.update ρ i (some a)) φ)
    | none => true
  | ρ, .not φ => !PF.evalB P G res bB ρ φ
  | ρ, .and φ ψ => PF.evalB P G res bB ρ φ && PF.evalB P G res bB ρ ψ
  | ρ, .or φ ψ => PF.evalB P G res bB ρ φ || PF.evalB P G res bB ρ ψ

/-- Executable evaluation of a claim of the leaf language. -/
def Claim.eval (P : Pres) (G : Comp) (ρ : Env) (φ : Claim) : Bool :=
  PF.evalB P G some (fun e => e.elim) ρ φ

section Eval
variable (P : Pres) (G : Comp) (res : Nat → Option Nat)

theorem End.mem_leavesB {ρ : Env} (e : End) {a : Nat} (ha : a ∈ G.leaves) :
    a ∈ e.leavesB P G res ρ ↔ e.mem P G res ρ a := by
  cases e with
  | names xs =>
    simp only [End.leavesB, End.mem, List.mem_filter, ha, true_and, List.any_eq_true, P.denB_iff]
  | var i => simp [End.leavesB, End.mem, Option.mem_toList]

/-- **Evaluation is satisfaction** in a structure whose connections join its leaves. -/
theorem PF.evalB_iff (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) {bB : β → Bool} {B : β → Prop}
    (hB : ∀ b, bB b = true ↔ B b) : ∀ (φ : PF β) (ρ : Env),
      PF.evalB P G res bB ρ φ = true ↔ PF.holds P G res B ρ φ
  | .tt, _ => by simp [PF.evalB, PF.holds]
  | .ff, _ => by simp [PF.evalB, PF.holds]
  | .base b, _ => by simp only [PF.evalB, PF.holds, hB]
  | .reach s t ℓ, ρ => by
    simp only [PF.evalB, PF.holds]
    rw [routeB_iff]
    exact RouteP.congr_on hE (fun a ha => End.mem_leavesB P G res s ha)
      (fun c hc => End.mem_leavesB P G res t hc)
  | .within i x, ρ => by
    simp only [PF.evalB, PF.holds, leafOf]
    cases h1 : ρ i with
    | none => simp
    | some a =>
      cases h2 : res x with
      | none => simp
      | some y => simp [P.denB_iff]
  | .same i j, ρ => by
    simp only [PF.evalB, PF.holds]
    cases h1 : ρ i with
    | none => simp
    | some a =>
      cases h2 : ρ j with
      | none => simp
      | some b => simp; exact eq_comm
  | .ex i x φ, ρ => by
    simp only [PF.evalB, PF.holds, leafOf]
    cases hx : res x with
    | none => simp
    | some y =>
      simp only [List.any_eq_true, Bool.and_eq_true, P.denB_iff, PF.evalB_iff hE hB φ]
      constructor
      · rintro ⟨a, ha, hd, h⟩; exact ⟨a, ⟨ha, y, rfl, hd⟩, h⟩
      · rintro ⟨a, ⟨ha, y', hy', hd⟩, h⟩
        cases hy'; exact ⟨a, ha, hd, h⟩
  | .all i x φ, ρ => by
    simp only [PF.evalB, PF.holds, leafOf]
    cases hx : res x with
    | none => simp
    | some y =>
      have hfalse : ∀ a, P.denB G y a = false ↔ ¬ P.den G y a := by
        intro a; rw [← P.denB_iff]; simp
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', hfalse, PF.evalB_iff hE hB φ]
      constructor
      · rintro h a ⟨ha, y', hy', hd⟩
        cases hy'
        exact (h a ha).resolve_left (fun hn => hn hd)
      · intro h a ha
        by_cases hd : P.den G y a
        · exact Or.inr (h a ⟨ha, y, rfl, hd⟩)
        · exact Or.inl hd
  | .not φ, ρ => by
    simp only [PF.evalB, PF.holds, Bool.not_eq_true', ← PF.evalB_iff hE hB φ ρ]
    cases PF.evalB P G res bB ρ φ <;> simp
  | .and φ ψ, ρ => by
    simp only [PF.evalB, PF.holds, Bool.and_eq_true, PF.evalB_iff hE hB φ, PF.evalB_iff hE hB ψ]
  | .or φ ψ, ρ => by
    simp only [PF.evalB, PF.holds, Bool.or_eq_true, PF.evalB_iff hE hB φ, PF.evalB_iff hE hB ψ]

theorem Claim.eval_iff (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim) (ρ : Env) :
    Claim.eval P G ρ φ = true ↔ Claim.holds P G ρ φ :=
  PF.evalB_iff P G some hE (fun e => e.elim) φ ρ

end Eval

/-! ## Transport along maps of completions -/

/-- A map of leaves carrying connections to connections, leaves to leaves and declared containment
forward. -/
structure LeafMap (P : Pres) (G H : Comp) (f : Nat → Nat) : Prop where
  edge : ∀ e ∈ G.E, (f e.1, f e.2) ∈ H.E
  leaf : ∀ a ∈ G.leaves, f a ∈ H.leaves
  den : ∀ a ∈ G.leaves, ∀ y, P.den G y a → P.den H y (f a)

/-- Every leaf of the target is the image of a leaf of the source, of the same referent. -/
def OntoLeaves (P : Pres) (G H : Comp) (f : Nat → Nat) : Prop :=
  ∀ b ∈ H.leaves, ∀ y, P.den H y b → ∃ a ∈ G.leaves, P.den G y a ∧ f a = b

/-- **Positive existential claims**: no negation and no universal quantifier. -/
def PF.PosEx : PF β → Prop
  | .tt | .ff | .base _ | .reach _ _ _ | .within _ _ | .same _ _ => True
  | .ex _ _ φ => PF.PosEx φ
  | .all _ _ _ | .not _ => False
  | .and φ ψ | .or φ ψ => PF.PosEx φ ∧ PF.PosEx ψ

/-- The executable test for positive existential claims. -/
def PF.isPosEx : PF β → Bool
  | .tt | .ff | .base _ | .reach _ _ _ | .within _ _ | .same _ _ => true
  | .ex _ _ φ => PF.isPosEx φ
  | .all _ _ _ | .not _ => false
  | .and φ ψ | .or φ ψ => PF.isPosEx φ && PF.isPosEx ψ

theorem PF.isPosEx_iff : ∀ φ : PF β, φ.isPosEx = true ↔ φ.PosEx
  | .tt | .ff | .base _ | .reach _ _ _ | .within _ _ | .same _ _ => by simp [isPosEx, PosEx]
  | .all _ _ _ | .not _ => by simp [isPosEx, PosEx]
  | .ex _ _ φ => by simp [isPosEx, PosEx, isPosEx_iff φ]
  | .and φ ψ | .or φ ψ => by simp [isPosEx, PosEx, isPosEx_iff φ, isPosEx_iff ψ]

/-- **Positive claims**: no negation (universal quantifiers allowed). -/
def PF.Positive : PF β → Prop
  | .tt | .ff | .base _ | .reach _ _ _ | .within _ _ | .same _ _ => True
  | .ex _ _ φ | .all _ _ φ => PF.Positive φ
  | .not _ => False
  | .and φ ψ | .or φ ψ => PF.Positive φ ∧ PF.Positive ψ

/-- The executable test for positive claims. -/
def PF.isPositive : PF β → Bool
  | .tt | .ff | .base _ | .reach _ _ _ | .within _ _ | .same _ _ => true
  | .ex _ _ φ | .all _ _ φ => PF.isPositive φ
  | .not _ => false
  | .and φ ψ | .or φ ψ => PF.isPositive φ && PF.isPositive ψ

theorem PF.isPositive_iff : ∀ φ : PF β, φ.isPositive = true ↔ φ.Positive
  | .tt | .ff | .base _ | .reach _ _ _ | .within _ _ | .same _ _ => by simp [isPositive, Positive]
  | .not _ => by simp [isPositive, Positive]
  | .ex _ _ φ | .all _ _ φ => by simp [isPositive, Positive, isPositive_iff φ]
  | .and φ ψ | .or φ ψ => by simp [isPositive, Positive, isPositive_iff φ, isPositive_iff ψ]

theorem PF.PosEx.positive : ∀ {φ : PF β}, φ.PosEx → φ.Positive
  | .tt, _ | .ff, _ | .base _, _ | .reach _ _ _, _ | .within _ _, _ | .same _ _, _ => trivial
  | .ex _ _ φ, h => PF.PosEx.positive (φ := φ) h
  | .and _ _, h | .or _ _, h => ⟨PF.PosEx.positive h.1, PF.PosEx.positive h.2⟩
  | .all _ _ _, h | .not _, h => h.elim

section Maps
variable {P : Pres} {G H : Comp} {f : Nat → Nat} {res : Nat → Option Nat}

theorem leafOf_map (hf : LeafMap P G H f) {x a : Nat} (h : leafOf P G res x a) :
    leafOf P H res x (f a) := by
  obtain ⟨ha, y, hy, hd⟩ := h
  exact ⟨hf.leaf a ha, y, hy, hf.den a ha y hd⟩

theorem End.mem_map (hf : LeafMap P G H f) {ρ : Env} (e : End) {a : Nat} (ha : a ∈ G.leaves)
    (h : e.mem P G res ρ a) : e.mem P H res (Env.map f ρ) (f a) := by
  cases e with
  | names xs =>
    obtain ⟨y, hy, hd⟩ := h
    exact ⟨y, hy, hf.den a ha y hd⟩
  | var i =>
    simp only [End.mem] at h ⊢
    simp [Env.map, h]

theorem holds_reach_map (hf : LeafMap P G H f) (hGE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves)
    {B : β → Prop} {B' : β → Prop} {ρ : Env} {s t : End} {ℓ : Nat}
    (h : PF.holds P G res B ρ (.reach s t ℓ)) : PF.holds P H res B' (Env.map f ρ) (.reach s t ℓ) := by
  simp only [PF.holds] at h ⊢
  rw [RouteP.restrict hGE] at h
  exact RouteP.map f hf.edge (fun a ha => End.mem_map hf s ha.2 ha.1)
    (fun c hc => End.mem_map hf t hc.2 hc.1) h

/-- **Positive existential claims are carried forward** along every map of completions. -/
theorem holds_map_posEx (hf : LeafMap P G H f) (hGE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves)
    {B B' : β → Prop} (hB : ∀ b, B b → B' b) :
    ∀ (φ : PF β) (ρ : Env), φ.PosEx → PF.holds P G res B ρ φ → PF.holds P H res B' (Env.map f ρ) φ
  | .tt, _, _, h => h
  | .ff, _, _, h => h
  | .base b, _, _, h => hB b h
  | .reach s t ℓ, ρ, _, h => holds_reach_map hf hGE h
  | .within i x, ρ, _, ⟨a, ha, hp⟩ => ⟨f a, by simp [Env.map, ha], leafOf_map hf hp⟩
  | .same i j, ρ, _, ⟨a, h1, h2⟩ => ⟨f a, by simp [Env.map, h1], by simp [Env.map, h2]⟩
  | .ex i x φ, ρ, hp, ⟨a, ha, h⟩ => ⟨f a, leafOf_map hf ha, by
      rw [← Env.map_update]; exact holds_map_posEx hf hGE hB φ _ hp h⟩
  | .and φ ψ, ρ, hp, ⟨h1, h2⟩ =>
      ⟨holds_map_posEx hf hGE hB φ ρ hp.1 h1, holds_map_posEx hf hGE hB ψ ρ hp.2 h2⟩
  | .or φ ψ, ρ, hp, h => h.elim (fun h1 => Or.inl (holds_map_posEx hf hGE hB φ ρ hp.1 h1))
      (fun h2 => Or.inr (holds_map_posEx hf hGE hB ψ ρ hp.2 h2))
  | .all _ _ _, _, hp, _ => hp.elim
  | .not _, _, hp, _ => hp.elim

/-- **Positive claims are carried forward** along every map of completions that is onto the
leaves of its target. -/
theorem holds_map_positive (hf : LeafMap P G H f) (ho : OntoLeaves P G H f)
    (hGE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) {B B' : β → Prop} (hB : ∀ b, B b → B' b) :
    ∀ (φ : PF β) (ρ : Env), φ.Positive → PF.holds P G res B ρ φ → PF.holds P H res B' (Env.map f ρ) φ
  | .tt, _, _, h => h
  | .ff, _, _, h => h
  | .base b, _, _, h => hB b h
  | .reach s t ℓ, ρ, _, h => holds_reach_map hf hGE h
  | .within i x, ρ, _, ⟨a, ha, hp⟩ => ⟨f a, by simp [Env.map, ha], leafOf_map hf hp⟩
  | .same i j, ρ, _, ⟨a, h1, h2⟩ => ⟨f a, by simp [Env.map, h1], by simp [Env.map, h2]⟩
  | .ex i x φ, ρ, hp, ⟨a, ha, h⟩ => ⟨f a, leafOf_map hf ha, by
      rw [← Env.map_update]; exact holds_map_positive hf ho hGE hB φ _ hp h⟩
  | .all i x φ, ρ, hp, h => by
      intro b ⟨hb, y, hy, hd⟩
      obtain ⟨a, ha, hda, rfl⟩ := ho b hb y hd
      rw [← Env.map_update]
      exact holds_map_positive hf ho hGE hB φ _ hp (h a ⟨ha, y, hy, hda⟩)
  | .and φ ψ, ρ, hp, ⟨h1, h2⟩ =>
      ⟨holds_map_positive hf ho hGE hB φ ρ hp.1 h1, holds_map_positive hf ho hGE hB ψ ρ hp.2 h2⟩
  | .or φ ψ, ρ, hp, h => h.elim (fun h1 => Or.inl (holds_map_positive hf ho hGE hB φ ρ hp.1 h1))
      (fun h2 => Or.inr (holds_map_positive hf ho hGE hB ψ ρ hp.2 h2))
  | .not _, _, hp, _ => hp.elim

end Maps

/-! ## Possibility of yes: the top, and the tops restricted to the holders present -/

/-- The map of a completion into the top is a map of completions. -/
theorem leafMap_toTop {P : Pres} {G : Comp} (hG : P.Completes G) : LeafMap P G P.top (P.toTop G) :=
  ⟨fun _ he => P.toTop_edge hG he, fun _ ha => (P.toTop_spec hG ha).1,
    fun _ ha _ hy => P.toTop_den hG ha hy⟩

/-- **Possible yes of a positive existential claim, by one evaluation at the top.** -/
theorem possYes_posEx (P : Pres) {φ : Claim} (hφ : φ.PosEx) :
    (∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ) ↔
      P.presOK = true ∧ P.knownOK = true ∧ Claim.holds P P.top Env.empty φ := by
  constructor
  · rintro ⟨G, hG, h⟩
    obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨G, hG⟩
    refine ⟨h1, h2, ?_⟩
    have := holds_map_posEx (B := noBase) (B' := noBase) (leafMap_toTop hG) hG.edges
      (fun b _ => b.elim) φ Env.empty hφ h
    simpa [Claim.holds] using this
  · rintro ⟨h1, h2, h⟩; exact ⟨_, P.top_completes h1 h2, h⟩

namespace RestrictedTop
variable (P : Pres)

/-- Owners in the top restricted to the holders `H`. -/
def owner (H : List Nat) (a : Nat) : Option Nat := if a ∈ H then some a else none

/-- Leaves of the restricted top: the holders of `H` and the exterior hub. -/
def leaves (H : List Nat) : List Nat := H ++ [P.hub]

/-- Connections of the restricted top: every licensed one. -/
def edges (H : List Nat) : List Edge :=
  ((leaves P H).flatMap (fun a => (leaves P H).map (fun c => (a, c)))).filter
    (fun e => P.lic (owner H e.1) (owner H e.2))

theorem mem_edges {H : List Nat} {e : Edge} :
    e ∈ edges P H ↔ e.1 ∈ leaves P H ∧ e.2 ∈ leaves P H ∧ P.lic (owner H e.1) (owner H e.2) = true := by
  obtain ⟨a, c⟩ := e
  simp [edges, List.mem_flatMap, List.mem_map, and_assoc]

/-- Every settled referent has a holder of `H` below it. -/
def presOn (H : List Nat) : Bool :=
  P.refs.all (fun x => decide (x ∈ P.unsettled) || H.any (fun h => decide (x ∈ P.ups h)))

/-- Every known connection is realized by a licensed connection between holders of `H`. -/
def knownOn (H : List Nat) : Bool :=
  P.known.all (fun e => H.any (fun h => H.any (fun h' =>
    decide (e.1 ∈ P.ups h) && decide (e.2 ∈ P.ups h') && P.lic (some h) (some h'))))

end RestrictedTop

/-- **The top restricted to the holders `H`**: one leaf per holder of `H`, the exterior hub, every
licensed connection among them. -/
def _root_.Form.Pres.topOn (P : Pres) (H : List Nat) : Comp :=
  ⟨RestrictedTop.leaves P H, RestrictedTop.owner H, RestrictedTop.edges P H⟩

/-- The holders that own some leaf of `G`. -/
def _root_.Form.Pres.presentHolders (P : Pres) (G : Comp) : List Nat :=
  P.holders.filter (fun h => G.leaves.any (fun a => G.owner a == some h))

section RestrictedTops
variable (P : Pres)
open RestrictedTop

theorem topOn_edges (H : List Nat) : ∀ e ∈ (P.topOn H).E, e.1 ∈ (P.topOn H).leaves ∧ e.2 ∈ (P.topOn H).leaves :=
  fun _ he => ⟨((mem_edges P).1 he).1, ((mem_edges P).1 he).2.1⟩

theorem hub_not_mem {H : List Nat} (hH : ∀ h ∈ H, P.isHolder h = true) : P.hub ∉ H :=
  fun h => P.hub_not_holder ((P.mem_holders).2 (hH _ h))

/-- A restricted top over holders that meets the existence and realization conditions is a
completion. -/
theorem topOn_completes {H : List Nat} (hH : ∀ h ∈ H, P.isHolder h = true) (h1 : presOn P H = true)
    (h2 : knownOn P H = true) : P.Completes (P.topOn H) where
  edges := topOn_edges P H
  own a _ o ho := by
    simp only [Pres.topOn, owner] at ho
    split at ho
    · rename_i hm
      simp only [Option.some.injEq] at ho; subst ho
      exact ⟨hH a hm, fun _ => rfl⟩
    · cases ho
  pres x hx hu := by
    simp only [presOn, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
    rcases h1 x hx with h | ⟨h, hh, hxh⟩
    · exact absurd h hu
    · exact ⟨h, List.mem_append_left _ hh, h, by simp [Pres.topOn, owner, hh], hxh⟩
  lic e he := ((mem_edges P).1 he).2.2
  kn e he := by
    simp only [knownOn, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨h, hh, h', hh', ⟨hx, hy⟩, hl⟩ := h2 e he
    refine ⟨(h, h'), (mem_edges P).2 ⟨List.mem_append_left _ hh, List.mem_append_left _ hh', ?_⟩,
      ⟨h, by simp [Pres.topOn, owner, hh], hx⟩, ⟨h', by simp [Pres.topOn, owner, hh'], hy⟩⟩
    simpa [owner, hh, hh'] using hl

theorem mem_presentHolders {G : Comp} {h : Nat} :
    h ∈ P.presentHolders G ↔ P.isHolder h = true ∧ ∃ a ∈ G.leaves, G.owner a = some h := by
  simp [Pres.presentHolders, P.mem_holders]

variable {P}

theorem owner_toTop_present {G : Comp} (hG : P.Completes G) {a : Nat} (ha : a ∈ G.leaves) :
    P.toTop G a ∈ leaves P (P.presentHolders G) ∧
      owner (P.presentHolders G) (P.toTop G a) = G.owner a := by
  have hH : ∀ h ∈ P.presentHolders G, P.isHolder h = true := fun h hh => ((mem_presentHolders P).1 hh).1
  unfold Pres.toTop
  cases ho : G.owner a with
  | none =>
    refine ⟨by simp [leaves], ?_⟩
    simp [owner, hub_not_mem P hH]
  | some o =>
    have hm : o ∈ P.presentHolders G := (mem_presentHolders P).2 ⟨(hG.own a ha o ho).1, a, ha, ho⟩
    exact ⟨List.mem_append_left _ hm, by simp [owner, hm]⟩

/-- Every completion is a completion of its restricted top's presentation conditions: the restricted
top of the holders it uses is itself a completion. -/
theorem completes_topOn_present {G : Comp} (hG : P.Completes G) : P.Completes (P.topOn (P.presentHolders G)) := by
  refine topOn_completes P (fun h hh => ((mem_presentHolders P).1 hh).1) ?_ ?_
  · simp only [presOn, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    intro x hx
    by_cases hu : x ∈ P.unsettled
    · exact Or.inl hu
    · obtain ⟨a, ha, o, ho, hxo⟩ := hG.pres x hx hu
      exact Or.inr ⟨o, (mem_presentHolders P).2 ⟨(hG.own a ha o ho).1, a, ha, ho⟩, hxo⟩
  · simp only [knownOn, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro e he
    obtain ⟨f, hf, ⟨o1, ho1, h1⟩, ⟨o2, ho2, h2⟩⟩ := hG.kn e he
    obtain ⟨l1, l2⟩ := hG.edges f hf
    refine ⟨o1, (mem_presentHolders P).2 ⟨(hG.own _ l1 o1 ho1).1, _, l1, ho1⟩,
      o2, (mem_presentHolders P).2 ⟨(hG.own _ l2 o2 ho2).1, _, l2, ho2⟩, ⟨h1, h2⟩, ?_⟩
    have := hG.lic f hf; rwa [ho1, ho2] at this

/-- The map into the restricted top of the holders a completion uses is a map of completions. -/
theorem leafMap_topOn {G : Comp} (hG : P.Completes G) :
    LeafMap P G (P.topOn (P.presentHolders G)) (P.toTop G) where
  edge e he := by
    obtain ⟨l1, l2⟩ := hG.edges e he
    obtain ⟨m1, o1⟩ := owner_toTop_present hG l1
    obtain ⟨m2, o2⟩ := owner_toTop_present hG l2
    exact (mem_edges P).2 ⟨m1, m2, by rw [o1, o2]; exact hG.lic e he⟩
  leaf a ha := (owner_toTop_present hG ha).1
  den a ha y := by
    rintro ⟨o, ho, hyo⟩
    refine ⟨o, ?_, hyo⟩
    change owner (P.presentHolders G) (P.toTop G a) = some o
    rw [(owner_toTop_present hG ha).2, ho]

/-- …and it is onto the leaves of the restricted top. -/
theorem onto_topOn {G : Comp} :
    OntoLeaves P G (P.topOn (P.presentHolders G)) (P.toTop G) := by
  rintro b - y ⟨o, ho, hyo⟩
  change owner (P.presentHolders G) b = some o at ho
  simp only [owner] at ho
  split at ho
  · rename_i hm
    simp only [Option.some.injEq] at ho; subst ho
    obtain ⟨-, a, ha, hao⟩ := (mem_presentHolders P).1 hm
    exact ⟨a, ha, ⟨b, hao, hyo⟩, by simp [Pres.toTop, hao]⟩
  · cases ho

/-- **Possible yes of a positive claim, by a finite case analysis over the holders present**: a
positive claim holds in some completion iff it holds in some restricted top that is a completion. -/
theorem possYes_positive (P : Pres) {φ : Claim} (hφ : φ.Positive) :
    (∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ) ↔
      ∃ H ∈ P.holders.sublists, P.Completes (P.topOn H) ∧ Claim.holds P (P.topOn H) Env.empty φ := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨P.presentHolders G, List.mem_sublists.2 List.filter_sublist, completes_topOn_present hG, ?_⟩
    have := holds_map_positive (B := noBase) (B' := noBase) (leafMap_topOn hG) onto_topOn
      hG.edges (fun b _ => b.elim) φ Env.empty hφ h
    simpa [Claim.holds] using this
  · rintro ⟨H, -, hc, h⟩; exact ⟨_, hc, h⟩

/-- The finite case analysis, executed. -/
def _root_.Form.Pres.possYesPositiveB (P : Pres) (φ : Claim) : Bool :=
  P.holders.sublists.any (fun H => P.completesB (P.topOn H) && Claim.eval P (P.topOn H) Env.empty φ)

theorem possYesPositiveB_iff (P : Pres) {φ : Claim} (hφ : φ.Positive) :
    P.possYesPositiveB φ = true ↔ ∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ := by
  rw [possYes_positive P hφ]
  simp only [Pres.possYesPositiveB, List.any_eq_true, Bool.and_eq_true, P.completesB_iff,
    Claim.eval_iff P _ (topOn_edges P _)]

end RestrictedTops

end LeafClaim
end Form
