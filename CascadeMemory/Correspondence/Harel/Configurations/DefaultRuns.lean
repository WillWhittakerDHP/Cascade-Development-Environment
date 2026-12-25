import CascadeMemory.Correspondence.Harel.Configurations
import CascadeMemory.Correspondence.Harel.LegalConfigurations

/-!
# Which legal configurations the default entry reaches

Legality on `Y19` is the general notion at its root (`legal_iff_legalAt`).  With the transitions of `FragmentStep`,
which are those stated in the source text, `(C, F)` is the one mode pair whose legal configuration no run from the
default entry `(B, F)` reaches (`reachable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel.Configurations

set_option maxRecDepth 20000 in
theorem legal_iff_legalAt : ∀ S : CSet, Legal S ↔
    LegalConfigurations.LegalAt Y19 0 (Finset.univ.filter fun x => cmem x S = true) := by
  decide +kernel

/-- One step on some set of occurring events: each component takes a transition enabled at the start of the step, if it
has one, and otherwise stays.  `α` moves `B` to `C` and `F` to `G`, `μ` moves `F` to `E`, and `β` moves `C` to `B`
in `G`. -/
def FragmentStep (c c' : Cfg) : Prop :=
  ∃ α μ β : Bool,
    (c'.1 = match c with
      | (.B, _) => if α then .C else .B
      | (.C, .G) => if β then .B else .C
      | (.C, _) => .C) ∧
    match c.2 with
      | .F => (α = true ∧ c'.2 = .G) ∨ (μ = true ∧ c'.2 = .E) ∨ (α = false ∧ μ = false ∧ c'.2 = .F)
      | d => c'.2 = d

instance (c c' : Cfg) : Decidable (FragmentStep c c') := by
  unfold FragmentStep
  rcases c with ⟨a, d⟩; cases d <;> infer_instance

theorem reachable_iff (c : Cfg) : Relation.ReflTransGen FragmentStep (.B, .F) c ↔ c ≠ (.C, .F) := by
  constructor
  · have key : ∀ a b, FragmentStep a b → a ≠ (.C, .F) → b ≠ (.C, .F) := by decide
    intro h
    induction h with
    | refl => decide
    | tail _ hs ih => exact key _ _ hs ih
  · have h₁ : Relation.ReflTransGen FragmentStep (.B, .F) (.C, .G) := .single (by decide)
    have h₂ : Relation.ReflTransGen FragmentStep (.B, .F) (.B, .E) := .single (by decide)
    have h₃ : FragmentStep (.C, .G) (.B, .G) := by decide
    have h₄ : FragmentStep (.B, .E) (.C, .E) := by decide
    rcases c with ⟨_ | _, _ | _ | _⟩ <;> intro h
    exacts [h₂, .refl, h₁.tail h₃, h₂.tail h₄, absurd rfl h, h₁]

end Cascade.Correspondence.Harel.Configurations
