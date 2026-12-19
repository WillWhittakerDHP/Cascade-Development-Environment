import Combined.Op

/-!
# Combined.Request — the combined cone against the original link request

The request bridge `Ops.linkSem_iff_route` connects the **original** supplied link meaning
`LinkSem` to a counted route evaluation on the reduced view `Ops.es2` (settlement, then the route
cone `C` between the two candidate regions).  Its proof uses the cone only through
`gwalk_cone_iff`.

Here the same bridge is proved for the view `es2T` (settlement, then the combined cone `T`) and
for **any** gate compilation that agrees with the interpretation on the retained edges
(`linkSem_iff_routeG`).  Because `es2T ⊆ es2` (`es2T_sub_es2`), the compiled gates `cgOf I sh` of
`Ops` satisfy the hypothesis whenever they satisfy the one stated on `es2`
(`linkSem_iff_route_es2T`): the stronger reduction fits the same request bridge with a weaker
gate-agreement obligation, and the two routes agree (`route_iff_routeT`).

Not proved in this module: that `es2T` can replace `es2` inside the certified pipeline of `Ops`
(`Ops.prepC`, `Ops.runC`, the class decision `classB` and the preparation certificate with
`pbCone`); the combined-cone route `runT`, with its own class `ClassT` and its own certificate,
is built in `Combined.Public`.  In particular `ClassOK.fixed` is checked on the **pruned** view
`es2`, so substituting `es2T` also changes which inputs fall in the class
(`classFixed_view_dependence` below makes the effect concrete).
-/

namespace Combined
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph

section View
variable (I : Input) (sh : Shape)

/-- Retained edges: settlement, then the combined cone between the two candidate regions. -/
def es2T : List GEdge := tcone I.org.n (es1 I sh) (regList I sh sh.x) (regList I sh sh.y) sh.ℓ

/-- Route evaluation on a given retained edge list with a given gate compilation (the body of
`Ops.route`, with its two inputs made explicit). -/
def routeG (es : List GEdge) (cg : Gate → CGate) (b c m : Nat) : Bool :=
  (bMeetC I.org.n
    ((reachWithinC I.org.n (fun p : GEdge × CGate => p.1.src) (fun p => p.1.dst) (onM m)
      (es.map (fun e => (e, cg e.gate))) sh.ℓ (Reg I sh b)).val) (Reg I sh c)).val

/-- `Ops.route` is the instance on `es2` with the compilation `cgOf I sh`. -/
theorem route_eq_routeG (b c m : Nat) : route I sh b c m = routeG I sh (es2 I sh) (cgOf I sh) b c m := rfl

theorem es2T_sub_es2 : ∀ e ∈ es2T I sh, e ∈ es2 I sh := tcone_sub_cone _ _ _ _

end View

section Transport
variable {I : Input} {sh : Shape} {h : Array Nat}

-- REUSE whole-goal probe: Combined.linkSem_iff_routeG
set_option maxHeartbeats 80000 in
#time example {W : World} (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat) (cg : Gate → CGate)
    (hg : ∀ e ∈ es2T I sh, (e.gate.Holds W ↔ cgEval m (cg e.gate) = true)) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧ routeG I sh (es2T I sh) cg b c m = true := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Combined.linkSem_iff_routeG
/-- **The original link relation equals the route on the combined-cone view**, in an admissible
world, for any mask and compilation under which the retained gates agree with the world. -/
theorem linkSem_iff_routeG {W : World} (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat) (cg : Gate → CGate)
    (hg : ∀ e ∈ es2T I sh, (e.gate.Holds W ↔ cgEval m (cg e.gate) = true)) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧ routeG I sh (es2T I sh) cg b c m = true := by
  have hK := known_sound hW
  constructor
  · rintro ⟨b, c, hb, hc, a, z, ha, hz, hcb, hcc, k, hk1, hk2, hw⟩
    refine ⟨b, c, hb, hc, ?_⟩
    have hRa := (reg_iff (sh := sh) hr1 hr2 b a).mpr ⟨ha, hcb⟩
    have hRz := (reg_iff (sh := sh) hr1 hr2 c z).mpr ⟨hz, hcc⟩
    have haS : a ∈ regList I sh sh.x := (mem_regList _ a).mpr ⟨b, cb_of_ref hW hb, hRa⟩
    have hzT : z ∈ regList I sh sh.y := (mem_regList _ z).mpr ⟨c, cb_of_ref hW hc, hRz⟩
    have hw1 : GWalk W I.org.n (es1 I sh) k a z := (gwalk_ctx_iff hK).mpr hw
    have hw2 : GWalk W I.org.n (es2T I sh) k a z := (gwalk_tcone_iff haS hzT hk2).mpr hw1
    have hcw := gwalk_cwalk_ces (cg := fun e => cg e.gate) (m := m)
      (fun e he hh => (hg e he).mp hh) hw2
    unfold routeG
    rw [bMeetC_val]
    refine ⟨z.val, z.isLt, ?_, hRz⟩
    rw [reachWithinC_get]
    exact ⟨k, hk1, hk2, a.val, hRa, hcw⟩
  · rintro ⟨b, c, hb, hc, hroute⟩
    unfold routeG at hroute
    rw [bMeetC_val] at hroute
    obtain ⟨i, hi, hreach, hRi⟩ := hroute
    rw [reachWithinC_get] at hreach
    obtain ⟨k, hk1, hk2, s, hRs, hcw⟩ := hreach
    have hs : s < I.org.n := by
      have := bget_lt hRs; unfold Reg at this; rwa [regC_size] at this
    obtain ⟨_, hw2⟩ := cwalk_gwalk_ces (W := W) (cg := fun e => cg e.gate) (m := m)
      (fun e he hh => (hg e he).mpr hh) hcw hs
    have hRs' := (reg_iff (sh := sh) hr1 hr2 b ⟨s, hs⟩).mp hRs
    have hRi' := (reg_iff (sh := sh) hr1 hr2 c ⟨i, hi⟩).mp hRi
    have haS : (⟨s, hs⟩ : Fin I.org.n) ∈ regList I sh sh.x :=
      (mem_regList _ _).mpr ⟨b, cb_of_ref hW hb, hRs⟩
    have hzT : (⟨i, hi⟩ : Fin I.org.n) ∈ regList I sh sh.y :=
      (mem_regList _ _).mpr ⟨c, cb_of_ref hW hc, hRi⟩
    have hw1 := (gwalk_tcone_iff haS hzT hk2).mp hw2
    have hw0 := (gwalk_ctx_iff hK).mp hw1
    exact ⟨b, c, hb, hc, ⟨s, hs⟩, ⟨i, hi⟩, hRs'.1, hRi'.1, hRs'.2, hRi'.2, k, hk1, hk2, hw0⟩

-- REUSE whole-goal probe: Combined.linkSem_iff_route_es2T
set_option maxHeartbeats 80000 in
#time example {W : World} (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat)
    (hg : ∀ e ∈ es2 I sh, (e.gate.Holds W ↔ cgEval m (cgOf I sh e.gate) = true)) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧
        routeG I sh (es2T I sh) (cgOf I sh) b c m = true := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Combined.linkSem_iff_route_es2T
/-- **Drop-in form**: under the gate-agreement hypothesis of `Ops.linkSem_iff_route` (stated on
`es2`), the original link relation equals the route on the smaller view `es2T` with the same
compilation `cgOf I sh`. -/
theorem linkSem_iff_route_es2T {W : World} (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat)
    (hg : ∀ e ∈ es2 I sh, (e.gate.Holds W ↔ cgEval m (cgOf I sh e.gate) = true)) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧
        routeG I sh (es2T I sh) (cgOf I sh) b c m = true :=
  linkSem_iff_routeG hW hr1 hr2 m (cgOf I sh) (fun e he => hg e (es2T_sub_es2 I sh e he))

-- REUSE whole-goal probe: Combined.route_iff_routeT
set_option maxHeartbeats 80000 in
#time example {W : World} (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat)
    (hg : ∀ e ∈ es2 I sh, (e.gate.Holds W ↔ cgEval m (cgOf I sh e.gate) = true)) :
    (∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧ route I sh b c m = true) ↔
      (∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧
        routeG I sh (es2T I sh) (cgOf I sh) b c m = true) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Combined.route_iff_routeT
/-- Under the same hypotheses `Ops.route` and the combined-cone route agree. -/
theorem route_iff_routeT {W : World} (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat)
    (hg : ∀ e ∈ es2 I sh, (e.gate.Holds W ↔ cgEval m (cgOf I sh e.gate) = true)) :
    (∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧ route I sh b c m = true) ↔
      (∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧
        routeG I sh (es2T I sh) (cgOf I sh) b c m = true) :=
  (linkSem_iff_route hW hr1 hr2 m hg).symm.trans (linkSem_iff_route_es2T hW hr1 hr2 m hg)

end Transport

/-! ## The class decision depends on the view

`ClassOK.fixed` (and `classB`'s `fixOK`) require fixed referents only for gate descriptions on the
**retained** edges.  Changing the view changes the scope of that check.  The diamond with a cross
edge whose gate names description `99` (absent from any candidate list in a typical input) is
retained by `C` and removed by `T`, so the descriptions inspected differ. -/

def diamond99 : List GEdge := [ge 0 1, ge 1 3, ge 0 2, ge 2 3, ⟨1, 2, .attr 0 99 true⟩]

theorem classFixed_view_dependence :
    (cone 4 diamond99 [0] [3] 2).flatMap (fun e => e.gate.descs) = [99] ∧
      (tcone 4 diamond99 [0] [3] 2).flatMap (fun e => e.gate.descs) = [] := by decide

end Combined
