import ASIDyn.Dynamics18.Math.Pair

/-!
# Cascade.Port.BookIV — the Book IV chapter-7 substitution into the historical joint dynamics

Checked against the unchanged historical Dynamics18 tree.  No `sorry`, no new axiom.

The Book IV outline (chapter 7, "Exact reuse [A]") proposes to reuse first-draft Book III §17.2
(`pairDyn`, `pair_adm_iff`, `pair_visit_conn`) with the substitution: keys := the port pair
(potential, flow) of each participant at the shared junction; connector := equal potentials
and opposite flows.  The outline built no Lean.  Here the substitution is made and the two
historical theorems are applied to it unchanged.  Nothing is claimed about satisfiability of
the connector along a segment (the outline's stated gap).
-/

namespace Cascade.Port.BookIV
open ASIMath ASIMath.TimedInput ASIMath.Inquiry

/-- The junction condition on two port pairs (potential, flow into the junction):
one potential, flows summing to zero. -/
def junctionConn : ℝ × ℝ → ℝ × ℝ → Prop := fun a b => a.1 = b.1 ∧ a.2 + b.2 = 0

variable {V₁ V₂ : Type}

/-- **`pair_adm_iff` at the junction connector.**  A joint profile is admissible for the pair
dynamics iff each component profile is admissible for its own law and, at every instant of the
interval, the two port readings have one potential and flows summing to zero. -/
theorem junction_pair_adm_iff (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → ℝ × ℝ) (π₂ : V₂ → ℝ × ℝ)
    {a b : ℝ} {q : ℝ → V₁ × V₂} :
    (pairDyn D₁ D₂ π₁ π₂ junctionConn).L.Adm a b q ↔
      D₁.L.Adm a b (fun t => (q t).1) ∧ D₂.L.Adm a b (fun t => (q t).2) ∧
        ∀ t, a ≤ t → t ≤ b →
          (π₁ (q t).1).1 = (π₂ (q t).2).1 ∧ (π₁ (q t).1).2 + (π₂ (q t).2).2 = 0 :=
  pair_adm_iff

/-- **`pair_visit_conn` at the junction connector.**  Every present a joint history visits
balances at the junction: equal potentials, flows summing to zero. -/
theorem junction_visit_balanced {O : Type} (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → ℝ × ℝ)
    (π₂ : V₂ → ℝ × ℝ) {Ev : O → V₁ × V₂ → V₁ × V₂ → Prop}
    (hΦ : ∀ o x z, Ev o x z →
      (pairDyn D₁ D₂ π₁ π₂ junctionConn).Φ x ∧ (pairDyn D₁ D₂ π₁ π₂ junctionConn).Φ z)
    {a c : ℝ} {x y : V₁ × V₂} (H : Hist (pairDyn D₁ D₂ π₁ π₂ junctionConn) Ev a c x y) {t : ℝ}
    {v : V₁ × V₂} (hv : H.Visits t v) :
    (π₁ v.1).1 = (π₂ v.2).1 ∧ (π₁ v.1).2 + (π₂ v.2).2 = 0 :=
  pair_visit_conn hΦ H hv

end Cascade.Port.BookIV

section AxiomAudit
open Cascade.Port.BookIV
#print axioms junction_pair_adm_iff
#print axioms junction_visit_balanced
end AxiomAudit
