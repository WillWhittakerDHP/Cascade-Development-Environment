import Combined.Semantics
import Ops.Catalogue

/-!
# Combined.Op — `T` against the consuming interfaces, compositions and discriminating cases

* `gwalk_tcone_iff` — `T` preserves **every gated walk of length `≤ ℓ`** between a source and a
  target, in **every** interpretation (no admissibility premise), by the same induction as
  `gwalk_cone_aux` for the route cone `C`, carrying the joint budget instead of splitting it.
* `tconeOp : Ops.EdgeOp` — the operation against the `LinkQ` contract of `Ops.EdgeOp`, with the
  preservation proof supplied (not assumed by the record).
* Composition laws on the `EdgeOp` interface: `C;T = T`, `T;C = T`, `T;T = T`, and
  `T;settle;T = settle;T`; and `settle;T` preserves `LinkQ` in admissible worlds.
* Kernel-checked discriminating cases (`decide`): a four-vertex chain on which `C` is not
  idempotent while `T` removes every edge at once (`cone_not_idem_chain4`, `chain4_tcone`), the
  `C`-stable diamond with a cross edge and the smaller cyclic separator, the `2n-2`/`2n-1`
  back-edge threshold, an irrelevant branch whose distance disappears, `ℓ = 0` / `ℓ = 1` loops,
  empty sources/targets, `n = 0`, unreachable endpoints at a large bound, overlapping endpoints,
  parallel/duplicate edges with invalid endpoints, a `g`/`¬g` route showing that ungated support
  is not joint gated feasibility, and settlement non-commutation.
-/

namespace Combined
open Cascade Prep Reduce Ops

/-! ## Gated walks -/

theorem gwalk_tcone_aux {W : World} {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat} :
    ∀ {k : Nat} {m z : Fin n}, GWalk W n es k m z → z ∈ T →
      ∀ i, ReachF n es S i m → i + k ≤ ℓ → GWalk W n (tcone n es S T ℓ) k m z := by
  intro k m z h
  induction h with
  | nil a => intro _ _ _ _; exact GWalk.nil a
  | @cons k' a m' z' e he hs hd hg hw ih =>
    intro hz i hpre hik
    have hsupp : Supported n es S T ℓ e :=
      ⟨a, m', hs, hd, i, k', by omega, hpre, ⟨z', hz, gwalk_toU hw⟩⟩
    have hin : e ∈ tcone n es S T ℓ := mem_tcone.mpr ⟨he, hsupp⟩
    obtain ⟨s, hsS, hp⟩ := hpre
    exact GWalk.cons e hin hs hd hg (ih hz (i + 1) ⟨s, hsS, UWalk.snoc he hd hp hs⟩ (by omega))

/-- **`T` preserves bounded gated walks between sources and targets, in every interpretation.** -/
theorem gwalk_tcone_iff {W : World} {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ k : Nat}
    {a z : Fin n} (ha : a ∈ S) (hz : z ∈ T) (hk : k ≤ ℓ) :
    GWalk W n (tcone n es S T ℓ) k a z ↔ GWalk W n es k a z :=
  ⟨gwalk_mono (tcone_sub S T ℓ es),
   fun h => gwalk_tcone_aux h hz 0 ⟨a, ha, UWalk.nil a⟩ (by omega)⟩

/-! ## The edge-operation interface -/

/-- The combined-distance cone `T` (`Combined.tcone`) between the endpoint lists. -/
def tconeOp : EdgeOp where
  id := "combined cone"
  run _ n ℓ S T es := tcone n es S T ℓ
  Premise _ _ := True
  preserves I W _ n ℓ S T es := by
    unfold LinkQ
    constructor
    · rintro ⟨a, ha, z, hz, k, h1, h2, hw⟩
      exact ⟨a, ha, z, hz, k, h1, h2, (gwalk_tcone_iff ha hz h2).mp hw⟩
    · rintro ⟨a, ha, z, hz, k, h1, h2, hw⟩
      exact ⟨a, ha, z, hz, k, h1, h2, (gwalk_tcone_iff ha hz h2).mpr hw⟩

/-- Settlement, then the combined cone **of the settled graph**. -/
def settleThenTcone : EdgeOp := settleOp.seq tconeOp

/-! ### Composition laws on runs (list equalities) -/

theorem seq_cone_tcone_run (I : Input) (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) :
    (coneOp.seq tconeOp).run I n ℓ S T es = tconeOp.run I n ℓ S T es :=
  tcone_cone S T ℓ es

theorem seq_tcone_cone_run (I : Input) (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) :
    (tconeOp.seq coneOp).run I n ℓ S T es = tconeOp.run I n ℓ S T es :=
  cone_tcone S T ℓ es

theorem seq_tcone_tcone_run (I : Input) (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) :
    (tconeOp.seq tconeOp).run I n ℓ S T es = tconeOp.run I n ℓ S T es :=
  tcone_idem S T ℓ es

/-- `T ; settle ; T = settle ; T` (settlement is endpoint-preserving). -/
theorem seq_tcone_settle_tcone_run (I : Input) (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) :
    (tconeOp.seq settleThenTcone).run I n ℓ S T es = settleThenTcone.run I n ℓ S T es :=
  tcone_settle_absorb (known I) es S T ℓ

/-! ## Discriminating cases (kernel `decide`) -/

def ge (a b : Nat) : GEdge := ⟨a, b, .always⟩

/-- **A chain on which `C` is not idempotent**: `0 → 1 → 2 → 3`, `S = {0}`, `T = {3}`, `ℓ = 2`.
One pass of `C` keeps `1 → 2`; a second pass removes it; `T` removes every edge at once. -/
def chain4 : List GEdge := [ge 0 1, ge 1 2, ge 2 3]

theorem chain4_cone_once : cone 4 chain4 [0] [3] 2 = [ge 1 2] := by decide
theorem chain4_cone_twice : cone 4 (cone 4 chain4 [0] [3] 2) [0] [3] 2 = [] := by decide
theorem cone_not_idem_chain4 : cone 4 (cone 4 chain4 [0] [3] 2) [0] [3] 2 ≠ cone 4 chain4 [0] [3] 2 := by decide
theorem chain4_tcone : tcone 4 chain4 [0] [3] 2 = [] := by decide

/-- The chain has no route of length `≤ 2` in any interpretation (so both passes of `C` preserve
the answer). -/
theorem chain4_no_route (I : Input) (W : World) : ¬ LinkQ W 4 2 [0] [3] chain4 := by
  intro h
  have h' := (coneOp_preserves I W 4 2 [0] [3] (cone 4 chain4 [0] [3] 2)).mpr
    ((coneOp_preserves I W 4 2 [0] [3] chain4).mpr h)
  simp only [coneOp, chain4_cone_twice] at h'
  obtain ⟨_, _, _, _, k, hk, _, hw⟩ := h'
  cases hw with
  | nil => omega
  | cons e he => simp at he

/-- The diamond with a cross edge (stable under `C`, separated by `T`). -/
def diamond : List GEdge := [ge 0 1, ge 1 3, ge 0 2, ge 2 3, ge 1 2]

theorem diamond_cone_stable : cone 4 diamond [0] [3] 2 = diamond := by decide
theorem diamond_tcone : tcone 4 diamond [0] [3] 2 = [ge 0 1, ge 1 3, ge 0 2, ge 2 3] := by decide

/-- The smaller cyclic separator: `0 → 1 → 0`, `S = {0}`, `T = {1}`. -/
def cyc : List GEdge := [ge 0 1, ge 1 0]

theorem cyc_cone_stable : cone 2 cyc [0] [1] 2 = cyc := by decide
theorem cyc_tcone : tcone 2 cyc [0] [1] 2 = [ge 0 1] := by decide

/-- **Strict separation**: the back edge survives every iterate of `C`, yet is unsupported. -/
theorem cyc_backedge_all_iterates (k : Nat) :
    ge 1 0 ∈ (fun X => cone 2 X [0] [1] 2)^[k] cyc := by
  rw [Function.iterate_fixed cyc_cone_stable]; decide

theorem cyc_backedge_unsupported : ¬ Supported 2 cyc [0] [1] 2 (ge 1 0) := by
  rw [← tPred_iff]; decide

/-- Back-edge threshold, `n = 2`: excluded at `ℓ = 2n-2 = 2`, retained at `ℓ = 2n-1 = 3`. -/
theorem cyc_threshold : ge 1 0 ∉ tcone 2 cyc [0] [1] 2 ∧ ge 1 0 ∈ tcone 2 cyc [0] [1] 3 := by
  decide

/-- Back-edge threshold, `n = 4`: chain `0→1→2→3` plus `3→0`; first support at `ℓ = 7 = 2n-1`. -/
def chainBack4 : List GEdge := [ge 0 1, ge 1 2, ge 2 3, ge 3 0]

theorem chainBack4_threshold :
    ge 3 0 ∉ tcone 4 chainBack4 [0] [3] 6 ∧ ge 3 0 ∈ tcone 4 chainBack4 [0] [3] 7 := by
  decide

/-- Shortest distances along the threshold witness: `dS(3) = 3 = n-1`, `dT(0) = 3 = n-1`. -/
theorem chainBack4_dists :
    dFwd 4 chainBack4 [0] 3 = some 3 ∧ dBack 4 chainBack4 [3] 0 = some 3 := by decide

/-- **Global distance invariance is false**: an irrelevant branch loses its distance. -/
def branch : List GEdge := [ge 0 1, ge 1 2, ge 0 3]

theorem branch_tcone : tcone 4 branch [0] [2] 2 = [ge 0 1, ge 1 2] := by decide
theorem branch_distance_disappears :
    dFwd 4 branch [0] 3 = some 1 ∧ dFwd 4 (tcone 4 branch [0] [2] 2) [0] 3 = none := by decide

/-- Single-node loop: no edge at `ℓ = 0`; the loop at `ℓ = 1`.  The route cone `C` keeps the
loop at `ℓ = 0` (truncated `ℓ - 1 = 0`), which is harmless for `LinkQ` (it needs `1 ≤ k ≤ 0`). -/
def loop1 : List GEdge := [ge 0 0]

theorem loop_bounds :
    tcone 1 loop1 [0] [0] 0 = [] ∧ tcone 1 loop1 [0] [0] 1 = loop1 ∧
      cone 1 loop1 [0] [0] 0 = loop1 := by decide

example : tcone 2 [ge 0 1] [] [1] 2 = [] := by decide
example : tcone 2 [ge 0 1] [0] [] 2 = [] := by decide
example : tcone 0 [ge 0 1] [] [] 2 = [] := by decide
example : tcone 3 [ge 0 1] [0] [2] 100 = [] := by decide

/-- Overlapping sources and targets: `S = T = {0}`; the 2-cycle is a walk of length 2. -/
theorem overlap :
    tcone 2 cyc [0] [0] 2 = cyc ∧ tcone 2 cyc [0] [0] 1 = [] := by decide

/-- Parallel edges with different gates and a duplicate are all retained with their own gates
and order; edges naming a blob `≥ n` are dropped (admission must catch them first). -/
def gG' : Gate := .attr 0 0 true
def parallel : List GEdge :=
  [⟨0, 1, gG'⟩, ⟨0, 1, .not gG'⟩, ⟨0, 1, gG'⟩, ⟨0, 5, .always⟩, ⟨5, 1, .always⟩]

theorem parallel_tcone :
    tcone 2 parallel [0] [1] 1 = [⟨0, 1, gG'⟩, ⟨0, 1, .not gG'⟩, ⟨0, 1, gG'⟩] := by decide

/-- **Ungated support is not joint gated feasibility.** -/
theorem gated_support_not_feasible :
    tcone 4 triGatedNoAC [tA] [tC] 2 = triGatedNoAC ∧
      ∀ W, ¬ LinkQ W 4 2 [tA] [tC] triGatedNoAC :=
  ⟨by decide, triGatedNoAC_no_route⟩

/-- **Settlement and `T` do not commute**; `T ∘ D ∘ T = T ∘ D` still holds. -/
def kFalse : List Lit := [⟨0, 0, true, false⟩]
def settleChain : List GEdge := [⟨0, 1, gG'⟩, ge 1 2]

theorem settle_noncommute :
    tcone 3 (ctxEdges kFalse settleChain) [0] [2] 2 = [] ∧
      ctxEdges kFalse (tcone 3 settleChain [0] [2] 2) = [ge 1 2] ∧
      tcone 3 (ctxEdges kFalse (tcone 3 settleChain [0] [2] 2)) [0] [2] 2 = [] := by decide

end Combined
