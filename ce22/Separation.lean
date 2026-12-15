import Combined.Public

/-! # CE-22 — the two direct routes separate on an admitted input

A four-blob organization carrying the diamond with a cross edge; the cross edge's gate reads a
**declared but unfixed** description (`d2`, two candidates).  The request asks whether `d0`
(bearer 0, blob 0) is linked to `d1` (bearer 3, blob 3) within two edges.

* the input is well formed and the request is admitted by `Prep.prepare` (no needs);
* the route cone `C` keeps the cross edge, the combined cone `T` removes it
  (`es2 ≠ es2T` on an actual input; compare `Combined.classFixed_view_dependence`, which
  works on raw edge lists with an undeclared description);
* hence `ClassT` holds and `ClassOK` fails for every rank array: **the inclusion
  `Combined.Public.classT_of_classOK` is strict on admitted inputs**;
* operationally: `runT` answers (determined *yes*), `runC` refuses (`outOfClass`).
-/

namespace CE22.Sep
open Cascade Prep Reduce Ops Combined Combined.Public

def f4 (i : Nat) (h : i < 4 := by decide) : Fin 4 := ⟨i, h⟩
def org4 : Org := ⟨4, ⟨fun _ => [], fun _ _ => 0,
  [(f4 0, f4 1), (f4 1, f4 3), (f4 0, f4 2), (f4 2, f4 3), (f4 1, f4 2)]⟩, fun x => [x.val]⟩
def dia : List GEdge := [ge 0 1, ge 1 3, ge 0 2, ge 2 3, ⟨1, 2, .attr 0 2 true⟩]
def Iw : Input := ⟨3, [[some 0], [some 3], [some 1, some 2]], org4, [], [], [], []⟩
def Sw : Catalogue := [(0, .link dia 2 .all)]
def rw : Request := ⟨.base .tt, .slot 0 [.d 0, .d 1]⟩
def shw : Shape := ⟨.tt, [], 0, 1, 0, dia, 2, .all⟩

def isReady : Prep.Result → Bool | .ready _ => true | _ => false
def isYes : TOut → Bool | .answered (.determined .yes) _ _ => true | _ => false
def isOutC : RunResult → Bool | .outOfClass _ => true | _ => false

theorem wf : Iw.checkWF = true := by decide
theorem admitted : isReady (prepare Sw Iw rw) = true := by decide
theorem shape : shapeOf Sw rw = some shw := rfl

theorem views : (es2 Iw shw).length = 5 ∧ (es2T Iw shw).length = 4 := by decide
theorem gds_views : gds Iw shw = [2] ∧ gdsT Iw shw = [] := by decide
theorem d2_unfixed : (fb Iw 2).isSome = false := by decide
theorem known_nil : known Iw = [] := by decide
theorem subPairs_nil : subPairs Iw.org = [] := by decide

theorem not_classOK (h : Array Nat) : ¬ ClassOK Sw Iw rw shw h := by
  intro hc
  have h2 : (2 : Nat) ∈ gds Iw shw := by rw [gds_views.1]; simp
  obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp h2
  have := hc.fixed e he 2 hd
  rw [d2_unfixed] at this
  cases this

theorem classT : ClassT Sw Iw rw shw #[] where
  shape := shape
  cons := by intro c hc; simp [Iw] at hc
  rank1 := by intro p hp; rw [subPairs_nil] at hp; simp at hp
  rank2 := by intro a _; simp
  fixed := by
    intro e he d hd
    have : d ∈ gdsT Iw shw := List.mem_flatMap.mpr ⟨e, he, hd⟩
    rw [gds_views.2] at this; simp at this
  iso := by
    intro d hd
    simp [isFreeLit, litDs, known_nil] at hd

/-- **Strictness of `classT_of_classOK` on an admitted input.** -/
theorem classT_strict : isReady (prepare Sw Iw rw) = true ∧
    ClassT Sw Iw rw shw #[] ∧ ∀ h, ¬ ClassOK Sw Iw rw shw h :=
  ⟨admitted, classT, not_classOK⟩

end CE22.Sep
