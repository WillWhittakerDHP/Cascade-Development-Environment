import CascadeMemory.Language.GapCodes.PairCode
import CascadeMemory.Correspondence.Presentations.Repertoires
import Cascade.Language.Polarity

open Cascade.Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons runOps_append)


/-!
# Exact conditions for the gap codes and for transfer along a translation

* `or_eq_nogood_iff_sOr_defined`: on codes, `R ∨ S` and the Horn nogood `¬(R̄ ∧ S̄)` agree
  iff the strong Kleene disjunction is defined (≠ inapplicable).  That both pairs are bivalent is sufficient and not
  necessary (`agree_not_bivalent`: inapplicable with yes).
* `compositional_of_injective`: any injective code is compositional for any binary operation.
* `code_eq_collapse_pair`, `collapse_neg_orbit_iff`: the pair code is (collapse, collapse ∘ neg),
  and two answers whose collapses agree after every number of negations are equal.
* `answer_eq_gate`: the answer `Cascade.Language.Question.answer` is the `gate` of the
  presupposition and the body.
* `transfer_iff`: the conclusion of `obs_transfer`, for all states, is equivalent to `HObs` and `HWeak` together.
* `futFull_transfer_iff`: the conclusion of `futFull_transfer` is equivalent to `HWeakFull`.
-/

namespace Cascade.Language.GapCodes.Exactness

open GapCodes
open Cascade.Ans (yes no inapplicable)

/-! ## The code and the collapse -/

theorem or_eq_nogood_iff_sOr_defined (a b : Ans) :
    ((code a).1 || (code b).1) = !((code a).2 && (code b).2) ↔ sOr a b ≠ inapplicable := by
  cases a <;> cases b <;> decide

theorem agree_not_bivalent :
    ((code inapplicable).1 || (code yes).1) = !((code inapplicable).2 && (code yes).2) ∧
      ¬ Bivalent (code inapplicable) := by decide

theorem compositional_of_injective {α β : Type*} [Nonempty α] (c : α → β)
    (hc : Function.Injective c) (f : α → α → α) :
    ∃ F : β → β → β, ∀ a b, c (f a b) = F (c a) (c b) :=
  ⟨fun x y => c (f (Function.invFun c x) (Function.invFun c y)), fun a b => by
    simp [Function.leftInverse_invFun hc a, Function.leftInverse_invFun hc b]⟩

theorem code_eq_collapse_pair (a : Ans) : code a = (collapse a, collapse (neg a)) := by
  cases a <;> rfl

theorem collapse_neg_orbit_iff (a b : Ans) :
    (∀ n : ℕ, collapse (neg^[n] a) = collapse (neg^[n] b)) ↔ a = b := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    cases a <;> cases b <;> simp_all [collapse, neg]
  · rintro rfl _; rfl

/-! The answer of a polar question is a gate. -/

open Classical in
theorem answer_eq_gate {σ : Cascade.Language.Signature} {E : Type}
    (q : Cascade.Language.Question σ) (I : Cascade.Language.Interp σ E) :
    q.answer I = gate (decide (Cascade.Language.sat I Cascade.Language.Assign.empty q.presup))
      (decide (Cascade.Language.sat I Cascade.Language.Assign.empty q.body)) := by
  unfold Cascade.Language.Question.answer
  by_cases hp : Cascade.Language.sat I Cascade.Language.Assign.empty q.presup <;>
    by_cases hb : Cascade.Language.sat I Cascade.Language.Assign.empty q.body <;>
    simp [hp, hb, gate]

/-! ## Transfer -/

section
open Correspondence.Presentations.Transfer
variable {S₁ S₂ Op₁ Op₂ Q₁ Q₂ A₁ A₂ : Type*}
  (act₁ : S₁ → Op₁ → S₁) (act₂ : S₂ → Op₂ → S₂)
  (obs₁ : S₁ → Q₁ → A₁) (obs₂ : S₂ → Q₂ → A₂)
  (σ : Q₁ → Q₂) (ρ : A₁ → A₂) (ω : Op₁ → List Op₂) (τ : S₁ → S₂)

theorem transfer_iff :
    (∀ (s : S₁) (w : List Op₁) (q : Q₁),
      obs₂ (runOps act₂ (τ s) (w.flatMap ω)) (σ q) = ρ (obs₁ (runOps act₁ s w) q)) ↔
    (HObs obs₁ obs₂ σ ρ τ ∧ HWeak act₁ act₂ obs₂ σ ω τ) := by
  constructor
  · intro T
    refine ⟨fun s q => T s [] q, fun s o w q => ?_⟩
    have h1 := T (act₁ s o) w q
    have h2 := T s (o :: w) q
    rw [List.flatMap_cons, runOps_append, runOps_cons] at h2
    rw [h1, h2]
  · rintro ⟨ho, hw⟩ s w q
    exact obs_transfer act₁ act₂ obs₁ obs₂ σ ρ ω τ ho hw w s q

theorem futFull_transfer_iff :
    (∀ (s : S₁) (w : List Op₁),
      Withdrawal.Ledgers.EntryLedger.Fut act₂ obs₂ Set.univ (runOps act₂ (τ s) (w.flatMap ω)) (τ (runOps act₁ s w))) ↔
    HWeakFull act₁ act₂ obs₂ ω τ :=
  fut_transfer_iff act₁ act₂ obs₂ ω τ fun _ _ _ => trivial

end

end Cascade.Language.GapCodes.Exactness
