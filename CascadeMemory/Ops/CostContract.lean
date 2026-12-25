import Combined.Public

/-!
# Answers with a proved bound on their whole count

A `CostContract` is a run whose answers are correct, with a proved bound on one counter.  The allowance-bounded direct
route satisfies it (`publicContract`).

Given the two extreme masks, of any length, the extremes plan returns the semantic answer of a request in the class
whose gates are unate, with no factor `2 ^ g` in the bound on its count (`extremes_answers`).  One tested bit is one
step there (`Ops.cgEvalC` on `.var`).  That count leaves out the preparation, the building of the masks and the
selection of the plan.
-/

set_option autoImplicit false

namespace Cascade.Ops.CostContract

open Prep Reduce Combined Combined.Public
open _root_.Ops

/-- Correct answers to the questions `Q` within a proved bound on the counted work.  `run` returns `none` on a question
it refuses, `bound` covers refusals, and no field says which questions are answered.  The work is what the code is
annotated with (`Ops.Costed`). -/
structure _root_.Cascade.Ops.CostContract {Q A : Type} (Correct : Q → A → Prop) where
  run : Q → Costed (Option A)
  bound : Q → ℕ
  sound : ∀ q a, (run q).val = some a → Correct q a
  work_le : ∀ q, (run q).work ≤ bound q

/-- The direct route under the allowance `B`, from recognition of the request to its outcome.

Sizes are sums in `ℕ` whose fit in one word is assumed and not checked. -/
def publicContract (B : ℕ) : CostContract fun (q : Catalogue × Input × Request) (v : Verdict) =>
    ∀ σ, ExtendsAt σ q.1 q.2.1 → v = rSemanticAnswer σ q.2.1 q.2.2 where
  run q := let x := publicT q.1 q.2.1 q.2.2 B
    ⟨match x.val with | .answered v _ _ => some v | _ => none, x.work⟩
  bound q := max B (prefixBound q.1 q.2.1 q.2.2)
  sound q v h := by
    dsimp only at h
    split at h
    · rename_i hx
      cases h
      exact (publicT_answered hx).1
    · cases h
  work_le q := publicT_work_le B

theorem extremes_answers {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {CT : ℕ}
    (hs : shapeOf S r = some sh) (hc : classB (rdTOf I sh CT) = true) (hu : (rdTOf I sh CT).unate = true) :
    let rd := rdTOf I sh CT
    let g := rd.U.length
    let x := solveC (shR I.org.n sh) rd I.org.n .extremes (maskTop rd.occ g) (maskBot rd.occ g)
    (∀ σ, ExtendsAt σ S I → Verdict.ofPoss x.val = rSemanticAnswer σ I r) ∧
      ∀ cgM, (∀ q ∈ rd.ces, q.2.size ≤ cgM) →
        x.work ≤ 3 * (rd.chs.length * (sh.ds.length + 2 +
          routeW I.org.n (shR I.org.n sh).ℓ rd.regs.length rd.ces.length cgM + 1) + 1) + 1 := by
  refine ⟨fun σ hσ => ?_, fun cgM h => solveC_work_le (shR I.org.n sh) _ _ .extremes _ _ cgM h⟩
  rw [rdT_occ, rdT_U, solveCT_val]
  exact evalPossT_correct (classBT_sound I sh CT hs hc) .extremes (rdT_unate I sh CT hu) _ (rdT_feas I sh CT) σ hσ

end Cascade.Ops.CostContract
