import Combined.Public

/-!
# Combined.CostAudit — a derived bound for the admission check, and the charges of the direct path

## 1. Atomic disjointness in model P

`atomSortC_disjointMemberOrg_bound` (kernel-checked): the table-based check `atomSortC` of
`Combined.OrgCheck` (the member pairs sorted by bearer), on 20 atomic blobs with pairwise disjoint
member lists of length 3 (`disjointMemberOrg`), computes the atomic-disjointness conjunct `atomB`
of `Org.wellFormed` and stays within its derived bound; `atomSortC_work_le` holds for every
table.

## 2. Which charges of the direct path's whole-run bound are derived

`runT_answered` bounds the counted work of the whole run by the certificate `C ≤ B`.  That
statement is a theorem about the counter; what the counter *means* depends on each stage's charge.
Charges by stage (model P = `Combined.CostP`):

| stage | charge | standing in model P |
|---|---|---|
| `orderedC`, `heightsUntilC`, `passC`, `descLevelsC`, `unpartedC`, `disjOwnC`, `atomSortC` (organization admission, `Combined.OrgCheck`) | derived | model P (`*_work_le`; combined in `wfC_work_le_height`) |
| `fmlOKP`, `lawsP`, report / candidate checks (formula admission) | derived | model P |
| `compTabC` (component labels), `Ops.tabC` (sub/atomic/μ tables) | input reading | annotation (I1), stated |
| `tconeP` (combined cone in `prepT`) | derived | model P (`tconeP_work_le`; each `Option` dispatch of the per-edge test `okDistP` is charged, `okDistP_work_some_some`; tight on the one-vertex cone, `tconeP_selfEdge`) |
| `gsat` (guarded certificate evaluation) | `4 · nodes` | proved against its own recursion (`gsat_work`) with unit node cost; not re-expressed in model P |
| `shapeT` / `findIdxC`, `paramsT` (+ top-up), `admPC` | annotations | not derived in model P (top-ups for uncharged traversals, by inspection) |
| `supplyProblemsC` (+ `supplyTopUp`), need-list append | annotations | not derived in model P |
| `prepT` stages other than the cone: `rankC`, `rankOKC`, `litConjC`, `knownC`, `edgesOfC`, `ctxEdgesC`, `cbT` reads, `regEntryC` (`regC`, `closureC`, `seedsC`, `bOfC`), `unionC`, and the inline charges `fx`, `gd`, `ld`, `sl`, `slok`, `fbs`, `iso`, `ax`, `ay`, `fe`, `vs`, `U`, `oc`, `cm`, `ch`, `compileC`, `unateC`, `cgOcc` | annotations | **not derived in model P** |
| `traceC`, `selectT` (masks), `solveC` (`routeC`, `reachWithinC`, `bMeetC`, `cgEvalC`, `presupC`) | annotations | **not derived in model P** |

One annotation of the non-derived part is known not to be a model-P upper bound: `Ops.bOrC`
charges `n + 1` for an `n`-cell union that performs `4n + 1` model-P primitives
(`Combined.CostP.bOrP_work`); it is used inside `Ops.closureC` / `Ops.reachWithinC` (regions,
routes, solving).  Those charges are therefore not upper bounds under model P either (at most a
factor 4 on the union term); the whole-run bound of `runT_answered` is a model-P theorem **only
for the stages marked derived**.
-/

set_option linter.unusedSimpArgs false

namespace Combined.CostAudit
open Cascade Prep Reduce Ops Costed Combined Combined.CostP Combined.Public Cascade.FinHigraph

/-- Pairwise disjoint member lists of length `M` on `n` atomic blobs (`x ↦ [xM, …, xM + M - 1]`). -/
def disjointMemberOrg (n M : Nat) : Org :=
  ⟨n, ⟨fun _ => [], fun _ _ => 0, []⟩, fun x => (List.range M).map (fun i => x.val * M + i)⟩

/-- The table-based check `atomSortC` on the 20-blob instance: same Boolean as `atomB`, and
within its derived bound (`T` the total member count). -/
theorem atomSortC_disjointMemberOrg_bound :
    (atomSortC 20 (tabC (disjointMemberOrg 20 3)).val).val = atomB (disjointMemberOrg 20 3) ∧
      (atomSortC 20 (tabC (disjointMemberOrg 20 3)).val).work ≤
        5 * 20 + 3 + (3 * Nat.log2 (muTOf 20 (tabC (disjointMemberOrg 20 3)).val) + 12) *
          muTOf 20 (tabC (disjointMemberOrg 20 3)).val :=
  ⟨atomSort_eq (disjointMemberOrg 20 3), atomSortC_work_le 20 _⟩

end Combined.CostAudit
