import Research.GapCodes.PairCode
import Research.GapCodes.PresentationTransfer
import Cascade.Language.Polarity

open EntryLedger (runOps runOps_nil runOps_cons runOps_append)


/-!
# Critic-2 (B015): exact conditions and converses for the gap-code and transfer findings

Part A (s73gkmrj):
* `or_eq_nogood_iff_sOr_defined`: on codes, `R ∨ S` and the Horn nogood `¬(R̄ ∧ S̄)` agree
  exactly when the strong-Kleene disjunction is defined (≠ inap). This is the exact region;
  "exactly on bivalent pairs" is only the sufficient half (`agree_not_bivalent`: inap with yes).
* `compositional_of_injective`: any injective code is compositional for any binary operation;
  so `code_eval`'s content is the explicit Boolean formulas, not compositionality as such.
* `code_eq_collapse_pair`, `collapse_neg_orbit_iff`: the pair code is (collapse, collapse ∘ neg),
  and the {neg}-future-equivalence of the collapse is equality on answers.
* `answer_eq_gate`: the release's `Cascade.Language.Question.answer` is the `gate` of the
  presupposition and the body.

Part B (k4rby2at):
* `transfer_iff`: the conclusion of `obs_transfer` (for all states) is EQUIVALENT to HObs ∧ HWeak.
* `futFull_transfer_iff`: the conclusion of `futFull_transfer` is EQUIVALENT to HWeakFull.
-/

namespace CascadeResearch.B015.Critic2

open CascadeResearch.B015.GapCode
open CascadeResearch.B015.GapCode.Ans

/-! ## Part A -/

/-- Exact region where the complement-token disjunction and the Horn nogood agree. -/
theorem or_eq_nogood_iff_sOr_defined (a b : Ans) :
    ((code a).1 || (code b).1) = !((code a).2 && (code b).2) ↔ sOr a b ≠ inap := by
  cases a <;> cases b <;> decide

/-- Agreement does not require bivalence: `inap` paired with `yes`. -/
theorem agree_not_bivalent :
    ((code inap).1 || (code yes).1) = !((code inap).2 && (code yes).2) ∧
      ¬ Bivalent (code inap) := by decide

/-- Every injective code is compositional for every binary operation. -/
theorem compositional_of_injective {α β : Type*} [Nonempty α] (c : α → β)
    (hc : Function.Injective c) (f : α → α → α) :
    ∃ F : β → β → β, ∀ a b, c (f a b) = F (c a) (c b) :=
  ⟨fun x y => c (f (Function.invFun c x) (Function.invFun c y)), fun a b => by
    simp [Function.leftInverse_invFun hc a, Function.leftInverse_invFun hc b]⟩

theorem code_eq_collapse_pair (a : Ans) : code a = (collapse a, collapse (neg a)) := by
  cases a <;> rfl

/-- The coarsest {neg}-stable refinement of the collapse is equality. -/
theorem collapse_neg_orbit_iff (a b : Ans) :
    (∀ n : ℕ, collapse (neg^[n] a) = collapse (neg^[n] b)) ↔ a = b := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    cases a <;> cases b <;> simp_all [collapse, neg]
  · rintro rfl _; rfl

/-! Bridge to the release: a polar question's answer is a gate. -/

/-- Embed the local answers into the release's answers. -/
def toCascade : Ans → Cascade.Ans
  | yes => .yes
  | no => .no
  | inap => .inapplicable

open Classical in
theorem answer_eq_gate {σ : Cascade.Language.Signature} {E : Type}
    (q : Cascade.Language.Question σ) (I : Cascade.Language.Interp σ E) :
    q.answer I = toCascade (gate (decide (Cascade.Language.sat I Cascade.Language.Assign.empty q.presup))
      (decide (Cascade.Language.sat I Cascade.Language.Assign.empty q.body))) := by
  unfold Cascade.Language.Question.answer
  by_cases hp : Cascade.Language.sat I Cascade.Language.Assign.empty q.presup <;>
    by_cases hb : Cascade.Language.sat I Cascade.Language.Assign.empty q.body <;>
    simp [hp, hb, gate, toCascade]

/-! ## Part B -/

section
open CascadeResearch.B015.Transfer
variable {S₁ S₂ Op₁ Op₂ Q₁ Q₂ A₁ A₂ : Type*}
  (act₁ : S₁ → Op₁ → S₁) (act₂ : S₂ → Op₂ → S₂)
  (obs₁ : S₁ → Q₁ → A₁) (obs₂ : S₂ → Q₂ → A₂)
  (σ : Q₁ → Q₂) (ρ : A₁ → A₂) (ω : Op₁ → List Op₂) (τ : S₁ → S₂)

/-- The conclusion of `obs_transfer`, for all states, is equivalent to its hypotheses. -/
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

/-- The conclusion of `futFull_transfer` is equivalent to `HWeakFull`. -/
theorem futFull_transfer_iff :
    (∀ (s : S₁) (w : List Op₁),
      EntryLedger.Fut act₂ obs₂ Set.univ (runOps act₂ (τ s) (w.flatMap ω)) (τ (runOps act₁ s w))) ↔
    HWeakFull act₁ act₂ obs₂ ω τ := by
  constructor
  · intro C s o u hu
    have := C s [o] u hu
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, runOps_cons,
      runOps_nil] at this
    exact this.symm
  · intro h s w
    exact futFull_transfer act₁ act₂ obs₂ ω τ h w s

end

#print axioms or_eq_nogood_iff_sOr_defined
#print axioms compositional_of_injective
#print axioms collapse_neg_orbit_iff
#print axioms answer_eq_gate
#print axioms transfer_iff
#print axioms futFull_transfer_iff

end CascadeResearch.B015.Critic2
