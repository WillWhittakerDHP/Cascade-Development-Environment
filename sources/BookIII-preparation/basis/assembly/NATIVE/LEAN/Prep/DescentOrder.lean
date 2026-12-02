import Mathlib.Data.List.Find
import Combined.Provenance
import Ops.Direct
import Inquiry.Revision
import Inquiry.Countermodels
import Prep.Prepare
import Reduce.Prepare

/-!
# Prep.DescentOrder — the descent rule is an ordered supply parameter

A link under atomic descent is a link under all-to-all descent for the same edges and bound
(`linkSem_atomic_all`), not conversely (`descent_converse_fails`).
-/

namespace Prep.Descent
open Cascade Prep Reduce Ops

section DescentOrder
open Cascade.FinHigraph

/-- **Coarsening the descent rule preserves links** (`atomic` ⊑ `all`): a link under atomic
descent is a link under all-to-all descent, for the same edges and bound. -/
theorem linkSem_atomic_all (edges : List GEdge) (ℓ : Nat) (I : Input) (W : World) (x y : Nat)
    (h : LinkSem edges ℓ .atomic I W x y) : LinkSem edges ℓ .all I W x y := by
  obtain ⟨b, c, hb, hc, a, z, _, _, hab, hzc, k, hk1, hk2, hw⟩ := h
  refine ⟨b, c, hb, hc, a, z, trivial, trivial, hab, hzc, k, hk1, hk2, ?_⟩
  refine Reduce.gwalk_mono (fun e he => ?_) hw
  rw [mem_edgesOf] at he ⊢
  exact ⟨he.1, Or.inl rfl⟩

/-- A whole blob 0 containing atomic blob 1 (bearer 0); atomic blob 2 (bearer 1). -/
def H3 : FinHigraph 3 := ⟨fun x => if x.val = 0 then [1] else [], fun _ _ => 0, []⟩
def O3 : Org := ⟨3, H3, fun x => if x.val = 1 then [0] else if x.val = 2 then [1] else []⟩
def I3 : Input := ⟨2, [[some 0], [some 1]], O3, [], [], [], []⟩
def W3 : World := ⟨fun d => if d = 0 then some 0 else if d = 1 then some 1 else none,
  fun _ => true, fun _ _ => true⟩
/-- One edge drawn at the whole: 0 → 2. -/
def eWhole : List GEdge := [⟨0, 2, .always⟩]

/-- **The converse transfer fails**: the whole-level edge links the two descriptions under `all`
and relates nothing under `atomic` (it is not admitted; the supply is vacuous there). -/
theorem descent_converse_fails :
    LinkSem eWhole 1 .all I3 W3 0 1 ∧ ¬ LinkSem eWhole 1 .atomic I3 W3 0 1 := by
  refine ⟨⟨0, 1, rfl, rfl, ⟨0, by decide⟩, ⟨2, by decide⟩, trivial, trivial, ?_, ?_, 1, le_refl _,
    le_refl _, ?_⟩, not_linkSem_vacuous _ _ _ _ _ _ _ (Or.inr (by decide))⟩
  · exact ⟨⟨1, by decide⟩, Relation.ReflTransGen.single (show (⟨1, by decide⟩ : Fin 3) ∈ H3.sub ⟨0, by decide⟩
      by decide), by decide, by decide⟩
  · exact ⟨⟨2, by decide⟩, Relation.ReflTransGen.refl, by decide, by decide⟩
  · exact GWalk.cons ⟨0, 2, .always⟩ (by decide) rfl rfl trivial (GWalk.nil _)

end DescentOrder

end Prep.Descent
