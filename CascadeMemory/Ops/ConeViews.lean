import Combined.PublicClass

/-!
# The route cone and the combined cone as edge filters

An edge list between the supported edges and all of them has the same bounded gated walks from sources to targets in
every world (`gwalk_iff_of_supported`).  The route cone and the combined cone are both such lists.  They can retain
different edges of an admitted input: `input` lies in the class of the direct route on the combined cone, which answers,
and not in the class of the direct route on the route cone, which refuses (`classT_not_classOK`).
-/

set_option autoImplicit false

namespace Cascade.Ops.ConeViews

open Prep Combined Combined.Public

theorem gwalk_iff_of_supported {W : World} {n : ℕ} {es es' : List GEdge} {S T : List (Fin n)} {ℓ k : ℕ}
    {a z : Fin n} (hsub : ∀ e ∈ es', e ∈ es) (hsup : ∀ e ∈ es, Supported n es S T ℓ e → e ∈ es')
    (ha : a ∈ S) (hz : z ∈ T) (hk : k ≤ ℓ) : GWalk W n es' k a z ↔ GWalk W n es k a z :=
  ⟨Reduce.gwalk_mono hsub, fun h => Reduce.gwalk_mono
    (fun e he => hsup e (mem_tcone.1 he).1 (mem_tcone.1 he).2) ((gwalk_tcone_iff ha hz hk).2 h)⟩

/-- Four atomic blobs, each holding the bearer of its number.  Descriptions `0` and `1` name bearers `0` and `3`;
description `2` is declared and may name `7` or `8`. -/
def input : Input :=
  ⟨3, [[some 0], [some 3], [some 7, some 8]],
    ⟨4, FinHigraph.mk' 4 [[], [], [], []] [] [(0, 1), (1, 3), (0, 2), (2, 3), (1, 2)], fun x => [x.val]⟩,
     [], [], [], []⟩

/-- Two routes of two edges from `0` to `3`, and a cross edge `1 → 2` gated on description `2`. -/
def edges : List GEdge := [⟨0, 1, .always⟩, ⟨1, 3, .always⟩, ⟨0, 2, .always⟩, ⟨2, 3, .always⟩, ⟨1, 2, .attr 0 2 true⟩]

def supply : Catalogue := [(0, .link edges 2 .all)]

def request : Request := ⟨.base .tt, .slot 0 [.d 0, .d 1]⟩

def shape : _root_.Ops.Shape := ⟨.tt, [], 0, 1, 0, edges, 2, .all⟩

theorem classT_not_classOK :
    (∃ q, prepare supply input request = .ready q) ∧ es2T input shape ≠ _root_.Ops.es2 input shape ∧
      (∃ h, ClassT supply input request shape h) ∧ (∀ h, ¬ _root_.Ops.ClassOK supply input request shape h) ∧
      (∃ p c, (runT supply input request (2 ^ 40)).val.1 = .answered (.determined .yes) p c) ∧
      ∃ s, (_root_.Ops.runC supply input request (2 ^ 40)).val.1 = .outOfClass s := by
  refine ⟨⟨_, rfl⟩, by decide, ⟨#[], rfl, by simp [input], by decide, by simp, by decide, fun d hd => ?_⟩,
    fun h hc => ?_, ⟨.extremes, 7909, by with_unfolding_all rfl⟩, ⟨_, rfl⟩⟩
  · simp [_root_.Ops.isFreeLit, show Reduce.known input = [] from rfl, _root_.Ops.litDs] at hd
  · exact absurd (hc.fixed ⟨1, 2, .attr 0 2 true⟩ (by decide) 2 (by decide)) (by decide)

end Cascade.Ops.ConeViews
