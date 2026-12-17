import Cascade.Answer.Field
import Cascade.Family
import COMMISSIONS.«B3-A07».attribution.Presentations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-!
# Organization as a sourced attribution: when withdrawing a claim about parts reopens a question about state

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

Organization is usually fixed context for state questions.  Here it is itself attributed by sources and
revisable.  A candidate may have two parts.  A case records which parts it has and, for each part it has, a
condition; it uses the faithful null encoding of `Presentations` (a condition exists exactly for a present
part — `DomainLaw`), so "no condition" never means "a part with a null condition".

Claims are sourced.  An **organizational claim** says the candidate has part `p`.  A **state claim** says part
`p` is on (or off), under one of two policies: `strict` (the part exists and has that condition) or
`ifPresent` (if the part exists, it has that condition).

1. **Kinds interact through presupposition** (`strict_entails_part`).  On every lawful case a strict state claim
   about a part entails the organizational claim that the part exists.  The law is the domain law, not a
   stipulated extra coupling.
2. **Cross-kind support survives withdrawal** (`withdraw_org_strict`).  Withdraw the only organizational
   source; with a strict state report still accepted, "has the candidate part 0?" remains determined *yes*.
   Under the conditional policy the same withdrawal reopens organization (`withdraw_org_ifPresent`), and the
   state question acquires *inapplicable* as a possible answer (`withdraw_org_state_status`).
3. **A family-only summary cannot compute these withdrawals** (`no_withdraw_on_family`): the two inquiries have
   the same accepted family before withdrawal and different families after it.  Reusing and revising an
   attribution of organization needs the sourced claims and their policies, as Book I's support machinery
   (`Supply.no_withdraw_on_families`) already shows for unary attributes; here the retained information
   includes which *kind* of claim a source made and how it presupposes another kind.

*Limit, recorded after criticism.*  Organization here is only "has part `p`", and the two policies transpose Book I
§3.2's `strict` and `ifDenotes` from denotation to part presence.  Connections, interfaces and regroupings are not
modelled here; `Response.lean` takes a first step by separating a link layer from a grouping layer.
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade.Answer Cascade.Family

section Org

/-- A case: which of two parts the candidate has, and the condition of each part it has. -/
abbrev OCase := (Fin 2 → Bool) × (Fin 2 → Option Bool)

/-- The domain law: a condition is recorded exactly for a present part. -/
def OLaw (x : OCase) : Prop := ∀ p, (x.2 p).isSome = true ↔ x.1 p = true

/-- Policies for state claims. -/
inductive SPolicy where
  | strict
  | ifPresent
  deriving DecidableEq

/-- Sourced claims. -/
inductive OClaim where
  | hasPart (src : Nat) (p : Fin 2)
  | stateIs (src : Nat) (pol : SPolicy) (p : Fin 2) (v : Bool)
  deriving DecidableEq

/-- The source of a claim. -/
def OClaim.src : OClaim → Nat
  | .hasPart s _ => s
  | .stateIs s _ _ _ => s

/-- What a claim requires of a case. -/
def OClaim.holds : OClaim → OCase → Prop
  | .hasPart _ p, x => x.1 p = true
  | .stateIs _ .strict p v, x => x.2 p = some v
  | .stateIs _ .ifPresent p v, x => x.1 p = true → x.2 p = some v

/-- The accepted family of a list of claims. -/
def ofam (cs : List OClaim) : Set OCase := {x | OLaw x ∧ ∀ c ∈ cs, c.holds x}

/-- Withdraw a source. -/
def owithdraw (cs : List OClaim) (s : Nat) : List OClaim := cs.filter fun c => c.src != s

/-- "Has the candidate part `p`?" -/
def hasPartQ (p : Fin 2) (x : OCase) : Bool := x.1 p

/-- "Is part `p` on?", with presupposition that the part exists. -/
def stateQ (p : Fin 2) (x : OCase) : Status Bool :=
  match x.2 p with
  | none => .inapplicable
  | some v => .value v

/-- **A strict state claim entails the organizational claim.** -/
theorem strict_entails_part {x : OCase} (hx : OLaw x) {s : Nat} {p : Fin 2} {v : Bool}
    (h : (OClaim.stateIs s .strict p v).holds x) : x.1 p = true :=
  (hx p).1 (by simp [OClaim.holds] at h; simp [h])

/-- The two inquiries: source 0 says the candidate has part 0; source 1 reports part 0 on, strictly or
conditionally. -/
def withStrict : List OClaim := [.hasPart 0 0, .stateIs 1 .strict 0 true]
def withIf : List OClaim := [.hasPart 0 0, .stateIs 1 .ifPresent 0 true]

/-- A lawful case with part 0 on and part 1 absent. -/
def cOn : OCase := (![true, false], ![some true, none])
/-- A lawful case with neither part. -/
def cNone : OCase := (![false, false], ![none, none])

theorem cOn_law : OLaw cOn := by unfold OLaw; decide
theorem cNone_law : OLaw cNone := by unfold OLaw; decide

/-- **Before withdrawal the two inquiries admit the same cases.** -/
theorem same_family_before : ofam withStrict = ofam withIf := by
  ext x
  simp only [ofam, withStrict, withIf, Set.mem_ofPred_eq, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, OClaim.holds]
  constructor
  · rintro ⟨hl, h0, h1⟩; exact ⟨hl, h0, fun _ => h1⟩
  · rintro ⟨hl, h0, h1⟩; exact ⟨hl, h0, h1 h0⟩

/-- **Cross-kind support survives withdrawal of the organizational source.** -/
theorem withdraw_org_strict : Field.Determined (ofam (owithdraw withStrict 0)) (hasPartQ 0) true := by
  refine ⟨⟨cOn, cOn_law, ?_⟩, ?_⟩
  · intro c hc
    simp [owithdraw, withStrict, OClaim.src] at hc
    rw [hc]; rfl
  · rintro x ⟨hl, hc⟩
    have h := hc (.stateIs 1 .strict 0 true) (by simp [owithdraw, withStrict, OClaim.src])
    exact strict_entails_part hl h

/-- **Under the conditional policy the same withdrawal reopens organization.** -/
theorem withdraw_org_ifPresent : Field.Underdetermined (ofam (owithdraw withIf 0)) (hasPartQ 0) := by
  have hsub : ∀ c ∈ owithdraw withIf 0, c = .stateIs 1 .ifPresent 0 true := by
    intro c hc; simp [owithdraw, withIf, OClaim.src] at hc; exact hc
  refine ⟨cOn, ⟨cOn_law, fun c hc => ?_⟩, cNone, ⟨cNone_law, fun c hc => ?_⟩, by decide⟩
  · rw [hsub c hc]; intro _; rfl
  · rw [hsub c hc]; intro h; exact absurd h (by decide)

/-- **The state question acquires *inapplicable*.** -/
theorem withdraw_org_state_status :
    Field (ofam withIf) (stateQ 0) = {.value true} ∧
      Status.inapplicable ∈ Field (ofam (owithdraw withIf 0)) (stateQ 0) := by
  refine ⟨?_, cNone, ⟨cNone_law, fun c hc => ?_⟩, rfl⟩
  · ext s
    constructor
    · rintro ⟨x, ⟨hl, hc⟩, rfl⟩
      have h0 := hc (.hasPart 0 0) (by simp [withIf])
      have h1 := hc (.stateIs 1 .ifPresent 0 true) (by simp [withIf])
      simp only [OClaim.holds] at h0 h1
      simp [stateQ, h1 h0]
    · intro hs; rw [Set.mem_singleton_iff] at hs; subst hs
      refine ⟨cOn, ⟨cOn_law, fun c hc => ?_⟩, rfl⟩
      simp only [withIf, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · rfl
      · intro _; rfl
  · simp [owithdraw, withIf, OClaim.src] at hc; subst hc
    intro h; exact absurd h (by decide)

/-- **No function of the accepted family computes withdrawal.** -/
theorem no_withdraw_on_family :
    ¬ ∃ W : Set OCase → Set OCase,
        W (ofam withStrict) = ofam (owithdraw withStrict 0) ∧ W (ofam withIf) = ofam (owithdraw withIf 0) := by
  rintro ⟨W, h1, h2⟩
  rw [same_family_before, h2] at h1
  have hn : cNone ∈ ofam (owithdraw withIf 0) := by
    refine ⟨cNone_law, fun c hc => ?_⟩
    simp [owithdraw, withIf, OClaim.src] at hc; subst hc
    intro h; exact absurd h (by decide)
  rw [h1] at hn
  have := withdraw_org_strict.2 cNone hn
  exact absurd this (by decide)

end Org

end CascadeResearch.A07
