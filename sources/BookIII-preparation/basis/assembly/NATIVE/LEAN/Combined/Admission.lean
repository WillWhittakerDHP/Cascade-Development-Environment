import Combined.Reach
import Prep.Prepare

/-!
# Combined.Admission — original-supply admission before pruning

The preparation route `Prep.prepare` checks a link supply with `Prep.Supply.problems` on the
**original** supplied edges: organization edges, descent admission, gate-description scope and
vacuity.  The direct route's class check (`ClassOK.fixed`, `fixOK`) instead inspects gate
descriptions only on the **retained** view (`classFixed_view_dependence`).

Here, at the scope of one link supply and the route stage:

* `supplyProblemsC` — a counted computation of `Supply.problems` for a link supply, proved
  **equal** to it (`supplyProblemsC_val`), with work exactly
  `|E|·(|H.edge| + 7) + Σ gate sizes + 2|E| + 4` (`supplyProblemsC_work`).  The per-edge
  charge (organization-edge scan, descent test, gate traversal) is a declared annotation, like the
  primitive charges of `Ops`.
* `gateDesc_problem` — an undeclared description on **any** supplied edge is reported, whatever
  any view retains (for the cross edge of `diamond99`: `desc99_reported`).
* `admittedRoute` — check the original supply first; only an admitted supply reaches the route
  stage on the combined-cone view with capped reach.  `admittedRoute_answered_admitted` (answered
  ⇒ admitted) and `admittedRoute_correct` (admitted ⇒ the answer is the original `LinkSem`, under
  the bridge's premises).
* `empty_view_no_route` — an admitted supply whose combined-cone view is **empty** has no route
  in any admissible world (under the rank premises): a semantic "no", not `vacuousLink`, which is
  decided on the original admitted edges.  Non-denotation, inapplicability and the global
  `noAdmissible` guard are decided above this stage (`Ops.runC`) and are unaffected by it.

This module treats one link supply at the route stage.  Organization-level admission (`checkWF`,
the rank certificate) and request-level outcome precedence are treated in `Combined.Public`
(`wfC_val`, `admT`, `runT`).
-/

namespace Combined
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph

/-- Number of gate nodes (the traversal charged when reading a gate's descriptions). -/
def gSize : Gate → Nat
  | .always => 1
  | .attr _ _ _ => 1
  | .not g => gSize g + 1
  | .and g h => gSize g + gSize h + 1
  | .or g h => gSize g + gSize h + 1

/-- Problems of one supplied edge (the per-edge clause of `Supply.problems`). -/
def edgeProblems (I : Input) (name : Nat) (dm : Descent) (e : GEdge) : List PNeed :=
  (if Org.hasEdge I.org e.src e.dst then [] else [PNeed.edgeNotInOrg name e.src e.dst]) ++
    (if dm.edgeOK I.org e then [] else [PNeed.edgeNotAdmitted name e.src e.dst]) ++
    ((e.gate.descs.filter (fun d => !decide (d < I.nDesc))).map (PNeed.gateDesc name))

/-- Counted per-edge check: scan the organization's edges, test descent, traverse the gate. -/
def edgeProblemsC (I : Input) (name : Nat) (dm : Descent) (e : GEdge) : Costed (List PNeed) :=
  ⟨edgeProblems I name dm e, I.org.H.edge.length + 3 + gSize e.gate + 3⟩

def edgesProblemsC (I : Input) (name : Nat) (dm : Descent) : List GEdge → Costed (List PNeed)
  | [] => ⟨[], 1⟩
  | e :: rest =>
    let a := edgeProblemsC I name dm e
    let r := edgesProblemsC I name dm rest
    ⟨a.val ++ r.val, a.work + r.work + 1⟩

/-- Vacuity on the **original** supplied edges (filter charged `2|E| + 1`, test `1`). -/
def vacuityC (I : Input) (name : Nat) (edges : List GEdge) (ℓ : Nat) (dm : Descent) :
    Costed (List PNeed) :=
  ⟨if ℓ = 0 ∨ (dm.edgesOf I.org edges).isEmpty then [PNeed.vacuousLink name] else [],
    2 * edges.length + 2⟩

def supplyProblemsC (I : Input) (name : Nat) (edges : List GEdge) (ℓ : Nat) (dm : Descent) :
    Costed (List PNeed) :=
  let a := edgesProblemsC I name dm edges
  let v := vacuityC I name edges ℓ dm
  ⟨a.val ++ v.val, a.work + v.work + 1⟩

theorem edgesProblemsC_val (I : Input) (name : Nat) (dm : Descent) :
    ∀ edges : List GEdge, (edgesProblemsC I name dm edges).val =
      edges.flatMap (edgeProblems I name dm)
  | [] => rfl
  | e :: rest => by
    simp only [edgesProblemsC, val_mk, List.flatMap_cons]
    rw [edgesProblemsC_val I name dm rest]
    rfl

/-- **Equal to the supply check `Supply.problems`.** -/
theorem supplyProblemsC_val (I : Input) (name : Nat) (edges : List GEdge) (ℓ : Nat) (dm : Descent) :
    (supplyProblemsC I name edges ℓ dm).val = Supply.problems I name (.link edges ℓ dm) := by
  simp only [supplyProblemsC, val_mk, edgesProblemsC_val, vacuityC, Supply.problems]
  rfl

def totalGate : List GEdge → Nat
  | [] => 0
  | e :: rest => gSize e.gate + totalGate rest

theorem edgesProblemsC_work (I : Input) (name : Nat) (dm : Descent) :
    ∀ edges : List GEdge, (edgesProblemsC I name dm edges).work =
      edges.length * (I.org.H.edge.length + 7) + totalGate edges + 1
  | [] => by simp [edgesProblemsC, totalGate]
  | e :: rest => by
    simp only [edgesProblemsC, work_mk, edgeProblemsC, List.length_cons, totalGate]
    rw [edgesProblemsC_work I name dm rest, Nat.succ_mul]
    omega

/-- **Counted work of original-supply admission** (exact under the declared charges). -/
theorem supplyProblemsC_work (I : Input) (name : Nat) (edges : List GEdge) (ℓ : Nat) (dm : Descent) :
    (supplyProblemsC I name edges ℓ dm).work =
      edges.length * (I.org.H.edge.length + 7) + totalGate edges + 2 * edges.length + 4 := by
  simp only [supplyProblemsC, work_mk, edgesProblemsC_work, vacuityC]
  omega

/-- **An undeclared description on any supplied edge is reported**, independently of any view. -/
theorem gateDesc_problem (I : Input) (name : Nat) (edges : List GEdge) (ℓ : Nat) (dm : Descent)
    {e : GEdge} (he : e ∈ edges) {d : Nat} (hd : d ∈ e.gate.descs) (hnd : ¬ d < I.nDesc) :
    PNeed.gateDesc name d ∈ Supply.problems I name (.link edges ℓ dm) := by
  simp only [Supply.problems, List.mem_append, List.mem_flatMap]
  refine Or.inl ⟨e, he, ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr ⟨d, ⟨hd, by simp [hnd]⟩, rfl⟩

/-- The cross-edge description `99` of `diamond99` at the admission stage: reported whatever `C`
or `T` keep. -/
theorem desc99_reported (I : Input) (name : Nat) (ℓ : Nat) (dm : Descent) (h : I.nDesc ≤ 99) :
    PNeed.gateDesc name 99 ∈ Supply.problems I name (.link diamond99 ℓ dm) :=
  gateDesc_problem I name diamond99 ℓ dm (e := ⟨1, 2, .attr 0 99 true⟩) (by simp [diamond99])
    (by simp [Gate.descs]) (by omega)

/-! ## Admission, then the route stage -/

inductive AOut where
  | defective (ps : List PNeed)
  | answered (route : Bool)
  deriving Repr

/-- Original-supply admission first; the route stage runs only on an admitted supply. -/
def admittedRoute (I : Input) (sh : Shape) (name : Nat) (cg : Gate → CGate) (b c m : Nat) : AOut :=
  match Supply.problems I name (.link sh.edges sh.ℓ sh.dm) with
  | [] => .answered (routeGCap I sh (es2T I sh) cg b c m)
  | ps => .defective ps

theorem admittedRoute_answered_admitted {I : Input} {sh : Shape} {name : Nat} {cg : Gate → CGate}
    {b c m : Nat} {r : Bool} (h : admittedRoute I sh name cg b c m = .answered r) :
    Supply.problems I name (.link sh.edges sh.ℓ sh.dm) = [] := by
  unfold admittedRoute at h
  split at h
  · assumption
  · cases h

theorem admittedRoute_of_admitted {I : Input} {sh : Shape} {name : Nat} (cg : Gate → CGate)
    (b c m : Nat) (h : Supply.problems I name (.link sh.edges sh.ℓ sh.dm) = []) :
    admittedRoute I sh name cg b c m = .answered (routeGCap I sh (es2T I sh) cg b c m) := by
  unfold admittedRoute; rw [h]

/-- **Admitted ⇒ the answer is the original link relation** (under the premises of
`linkSem_iff_routeG_cap`). -/
theorem admittedRoute_correct {I : Input} {sh : Shape} {h : Array Nat} {W : World} {name : Nat}
    (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat) (cg : Gate → CGate)
    (hg : ∀ e ∈ es2T I sh, (e.gate.Holds W ↔ cgEval m (cg e.gate) = true))
    (hadm : Supply.problems I name (.link sh.edges sh.ℓ sh.dm) = []) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧
        admittedRoute I sh name cg b c m = .answered true := by
  rw [linkSem_iff_routeG_cap hW hr1 hr2 m cg hg]
  simp only [admittedRoute_of_admitted cg _ _ m hadm, AOut.answered.injEq]

/-! ## Valid empty views -/

theorem routeGCap_nil (I : Input) (sh : Shape) (cg : Gate → CGate) (b c m : Nat) :
    routeGCap I sh [] cg b c m = false := by
  unfold routeGCap
  cases hb : (bMeetC I.org.n _ (Reg I sh c)).val with
  | false => rfl
  | true =>
    rw [bMeetC_val] at hb
    obtain ⟨i, _, hr, _⟩ := hb
    rw [reachWithinC_get] at hr
    obtain ⟨k, hk, _, s, _, hw⟩ := hr
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨_, _, hstep⟩ := CWalk.unsnoc k' hw
    obtain ⟨_, e, he, _⟩ := hstep
    simp at he

/-- **A valid empty internal view is a semantic "no"** in every admissible world (rank premises
as in the bridge).  The vacuity check stays on the original admitted edges. -/
theorem empty_view_no_route {I : Input} {sh : Shape} {h : Array Nat} {W : World}
    (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (hE : es2T I sh = []) :
    ¬ LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y := by
  intro hl
  have := (linkSem_iff_routeG_cap hW hr1 hr2 0 (fun _ => default)
    (by rw [hE]; intro e he; cases he)).mp hl
  obtain ⟨b, c, _, _, hr⟩ := this
  rw [hE, routeGCap_nil] at hr
  cases hr

end Combined
