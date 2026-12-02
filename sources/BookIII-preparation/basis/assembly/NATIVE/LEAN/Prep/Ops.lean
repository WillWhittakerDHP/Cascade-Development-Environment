import Prep.Prepare

/-!
# Prep.Ops — preparation operations and what each one changes

A preparation `State` is (catalogue of supplied meanings, input, request).  Five operations act
on it.  They are **different kinds of act**, distinguished by theorems, not by labels:

| operation | what it touches | proved effect on the admissible family | effect on the request |
|---|---|---|---|
| `supply n s` — give slot `n` a meaning | catalogue | none: the input is untouched (`run_meaning_scope_input`) | text unchanged; supplies already in the catalogue keep their meaning (`Prep.keeps_append`); **a second supply for an already supplied name is ignored** (`resupply_ignored`) |
| `rescope κ` — qualify the question | request | none | a **different question**: `rescope_answer` (the unqualified answer where `κ` holds, `inapplicable` elsewhere) |
| `accept φ` — admit evidence as accurate | input (constraints) | can only shrink (`family_narrow`) | text unchanged |
| `addCandidate d o` — an added candidate referent | input (candidates) | can only grow (`family_widen`) | text unchanged |
| `retract src` — withdraw trust in a source | input (policy) | can only grow (`family_widen`) | text unchanged |

`family_exact`, `family_narrow`, `family_widen` are the three composition laws for traces; they
are list-lifts of the `Inquiry` lemmas (`admissible_cond_iff`, `addCandidate_superset`,
`retractSource_superset`).  For a trace that mixes narrowing and widening operations **no**
monotone relation holds in general (`Inquiry.Examples.revision_reopens` is the countermodel);
none is claimed.

**Not proved, and not true in general:** that an operation preserves *readiness*.  `accept φ`
with an out-of-scope `φ` makes the input fail validation, so a request that was `ready` becomes
`blocked [inputMalformed]`.  **Not available:** replacing or withdrawing a supplied meaning;
evidence that mentions a slot (`accept` takes a core formula); extending the organization.

Three kinds of change are distinct here: changing the *question* with the situation fixed
(`supply`, `rescope`: the family is literally unchanged), changing the *evidence* with both fixed
(`accept`, `retract`), and changing the *candidates* (`addCandidate`).  Changing the *situation*
(a state change) is **not** an operation of this file: the theory has no transition structure.
-/

namespace Prep
open Cascade Inquiry

structure State where
  S : Catalogue
  I : Input
  r : Request

inductive Op where
  | supply (name : Nat) (s : Supply)
  | rescope (κ : RFml)
  | accept (φ : Fml)
  | addCandidate (d : Nat) (o : Option Nat)
  | retract (src : Nat)
  deriving Repr, Inhabited

/-- The kind of act an operation is. -/
inductive Kind where
  | meaning
  | scope
  /-- narrows the admissible family -/
  | evidence
  /-- can only widen the admissible family (an added candidate; a retracted source) -/
  | widening
  deriving Repr, DecidableEq, Inhabited

def Op.kind : Op → Kind
  | .supply _ _ => .meaning
  | .rescope _ => .scope
  | .accept _ => .evidence
  | .addCandidate _ _ => .widening
  | .retract _ => .widening

/-- Qualify a request: the added condition becomes part of the presupposition. -/
def Request.rescope (r : Request) (κ : RFml) : Request := ⟨.and r.presup κ, r.body⟩

def Op.apply (st : State) : Op → State
  | .supply n s => { st with S := st.S ++ [(n, s)] }
  | .rescope κ => { st with r := st.r.rescope κ }
  | .accept φ => { st with I := Inquiry.cond st.I φ }
  | .addCandidate d o => { st with I := Inquiry.addCandidate st.I d o }
  | .retract src => { st with I := Inquiry.retractSource st.I src }

/-- Apply a trace of operations, left to right. -/
def applyAll (ops : List Op) (st : State) : State := ops.foldl Op.apply st

theorem applyAll_cons (o : Op) (ops : List Op) (st : State) :
    applyAll (o :: ops) st = applyAll ops (o.apply st) := rfl

/-- Meaning and scope operations never touch the input (so never the admissible family). -/
theorem run_meaning_scope_input :
    ∀ (ops : List Op) (st : State),
      (∀ o ∈ ops, o.kind = .meaning ∨ o.kind = .scope) → (applyAll ops st).I = st.I
  | [], _, _ => rfl
  | o :: ops, st, h => by
    rw [applyAll_cons, run_meaning_scope_input ops (o.apply st)
      (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    have := h o List.mem_cons_self
    cases o <;> simp_all [Op.apply, Op.kind]

/-- **Exact traces.** Supplying meanings and qualifying the question leave the family exactly
as it was. -/
theorem family_exact (ops : List Op) (st : State)
    (h : ∀ o ∈ ops, o.kind = .meaning ∨ o.kind = .scope) (W : World) :
    Admissible (applyAll ops st).I W ↔ Admissible st.I W := by
  rw [run_meaning_scope_input ops st h]

/-- **Narrowing traces.** With no widening operation, every interpretation admissible after
the trace was admissible before it. -/
theorem family_narrow :
    ∀ (ops : List Op) (st : State), (∀ o ∈ ops, o.kind ≠ .widening) →
      ∀ W, Admissible (applyAll ops st).I W → Admissible st.I W
  | [], _, _, _, hW => hW
  | o :: ops, st, h, W, hW => by
    rw [applyAll_cons] at hW
    have ih := family_narrow ops (o.apply st) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) W hW
    have hk := h o List.mem_cons_self
    cases o with
    | supply n s => exact ih
    | rescope κ => exact ih
    | accept φ => exact ((admissible_cond_iff st.I φ W).mp ih).1
    | addCandidate d o => exact absurd rfl hk
    | retract src => exact absurd rfl hk

/-- **Widening traces.** With no evidence operation, every interpretation admissible before
the trace is still admissible after it (possibilities can only reopen). -/
theorem family_widen :
    ∀ (ops : List Op) (st : State), (∀ o ∈ ops, o.kind ≠ .evidence) →
      ∀ W, Admissible st.I W → Admissible (applyAll ops st).I W
  | [], _, _, _, hW => hW
  | o :: ops, st, h, W, hW => by
    rw [applyAll_cons]
    refine family_widen ops (o.apply st) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) W ?_
    have hk := h o List.mem_cons_self
    cases o with
    | supply n s => exact hW
    | rescope κ => exact hW
    | accept φ => exact absurd rfl hk
    | addCandidate d o => exact addCandidate_superset st.I d o W hW
    | retract src => exact retractSource_superset st.I src W hW

/-- **A scope restriction is a different question, in an exactly stated way.**  Where the
qualification holds the qualified request answers as the unqualified one; where it fails the
qualified request is `inapplicable`.  It is not an exact answer to the unqualified request. -/
theorem rescope_answer (σ : SlotInterp) (I : Input) (r : Request) (κ : RFml) (W : World) :
    rAnswerOf σ I (r.rescope κ) W =
      (open Classical in if rsem σ I W I.laws [] κ then rAnswerOf σ I r W else .inapplicable) := by
  unfold rAnswerOf Request.rescope
  simp only [rsem]
  by_cases a : rsem σ I W I.laws [] r.presup <;> by_cases k : rsem σ I W I.laws [] κ <;>
    simp [a, k]

/-- A supply already in the catalogue keeps its meaning under any further `supply` operation. -/
theorem supply_keeps (st : State) (n : Nat) (s : Supply) :
    Keeps st.S ((Op.supply n s).apply st).S := keeps_append st.S [(n, s)]

/-- **A re-supply is ignored.**  If slot `n` already has a supply, `supply n s` leaves its
interpretation exactly as it was (first match wins).  There is no replace or withdraw-meaning
operation; this theorem states the behavior explicitly. -/
theorem resupply_ignored (st : State) (n : Nat) (s s' : Supply) (h : lookup st.S n = some s') :
    lookup ((Op.supply n s).apply st).S n = some s' := supply_keeps st n s n s' h

end Prep
