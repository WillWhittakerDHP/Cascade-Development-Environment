import Cascade.Standin.Presence
import CascadeMemory.Standin.HiddenRoutes.ExactCap

/-!
# The exact hidden-slot cap for gated routes

When the admissible worlds do not depend on the completion, a gated route is possible within a cap on hidden slots
exactly when the declared facts are consistent and, in some admissible world, a route through the edges of the upper
graph whose gates hold there has, with the forced slots, hidden count at most the cap (`capped_gated_yes_iff`).  A no
is possible within the cap exactly when the facts are consistent, the known edges give no route in some admissible
world, and the forced slots alone meet the cap (`capped_gated_no_iff`).  For a union of stand-ins, each with its own
admissible worlds, an answer is possible exactly when one of the alternatives makes it possible
(`union_capped_gated_yes_iff`, `union_capped_gated_no_iff`).
-/

set_option autoImplicit false

namespace Cascade.Standin.HiddenRoutes.ExactCap

open Cascade.Standin Prep Reduce

variable {n ℓ : ℕ} {S T : List (Fin n)}

open Classical in
/-- The edges whose gates hold in `W`. -/
noncomputable def openEdges (W : World) (es : List GEdge) : List GEdge := es.filter fun e => e.gate.Holds W

theorem mem_openEdges {W : World} {es : List GEdge} {e : GEdge} : e ∈ openEdges W es ↔ e ∈ es ∧ e.gate.Holds W := by
  simp [openEdges]

theorem linkQ_iff_openEdges {W : World} {es : List GEdge} :
    Ops.LinkQ W n ℓ S T es ↔ ULinkQ n ℓ S T (openEdges W es) := by
  suffices ∀ k a z, GWalk W n es k a z ↔ UWalk n (openEdges W es) k a z by simp only [Ops.LinkQ, ULinkQ, this]
  refine fun k a z => ⟨fun w => ?_, fun w => ?_⟩
  · induction w with
    | nil a => exact .nil a
    | cons e he hs hd hg _ ih => exact .cons e (mem_openEdges.2 ⟨he, hg⟩) hs hd ih
  · induction w with
    | nil a => exact .nil a
    | cons e he hs hd _ ih => exact .cons e (mem_openEdges.1 he).1 hs hd (mem_openEdges.1 he).2 ih

variable (p : Standin n) (hidden : Finset (Fin n)) (cap : ℕ) (Adm : World → Prop)

theorem capped_gated_yes_iff :
    (∃ c ∈ capped p hidden cap, ∃ W, Adm W ∧ Ops.LinkQ W n ℓ S T c.2) ↔
      p.loOK = true ∧ ∃ W, Adm W ∧ ∃ V, RouteSlots n ℓ S T (openEdges W p.hiN) V ∧
        hiddenCount hidden (p.minSlots ++ V) ≤ cap := by
  classical
  have h W := capped_yes_open_iff p hidden cap ℓ S T fun e => decide (e.gate.Holds W)
  simp only [linkQ_iff_openEdges, openEdges]
  constructor
  · rintro ⟨c, hc, W, hW, hq⟩
    obtain ⟨hok, hV⟩ := (h W).1 ⟨c, hc, by convert hq⟩
    exact ⟨hok, W, hW, by convert hV⟩
  · rintro ⟨hok, W, hW, hV⟩
    obtain ⟨c, hc, hq⟩ := (h W).2 ⟨hok, by convert hV⟩
    exact ⟨c, hc, W, hW, by convert hq⟩

theorem capped_gated_no_iff :
    (∃ c ∈ capped p hidden cap, ∃ W, Adm W ∧ ¬ Ops.LinkQ W n ℓ S T c.2) ↔
      p.loOK = true ∧ (∃ W, Adm W ∧ ¬ Ops.LinkQ W n ℓ S T p.known) ∧ hiddenCount hidden p.minSlots ≤ cap := by
  constructor
  · rintro ⟨c, ⟨hc, hcap⟩, W, hW, hq⟩
    obtain ⟨hok, hkn, -⟩ := (edges_family p c.2).1 ⟨c.1, hc⟩
    exact ⟨hok, ⟨W, hW, fun h => hq (linkQ_mono hkn h)⟩, (hiddenCount_mono hidden (minSlots_sub hc)).trans hcap⟩
  · rintro ⟨hok, ⟨W, hW, hq⟩, hcap⟩
    exact ⟨_, ⟨bot_mem p hok, hcap⟩, W, hW, hq⟩

theorem union_capped_gated_yes_iff (ps : List (Standin n)) (w : Option Worlds) :
    (∃ x ∈ unionFamily ps w, hiddenCount hidden x.1.1 ≤ cap ∧ Ops.LinkQ x.2 n ℓ S T x.1.2) ↔
      ∃ k p, ps[k]? = some p ∧ p.loOK = true ∧ ∃ W, worldOK w k W ∧
        ∃ V, RouteSlots n ℓ S T (openEdges W p.hiN) V ∧ hiddenCount hidden (p.minSlots ++ V) ≤ cap := by
  simp only [← capped_gated_yes_iff]
  constructor
  · rintro ⟨⟨c, W⟩, ⟨k, p, hk, hc, hW⟩, hcap, hq⟩
    exact ⟨k, p, hk, c, ⟨hc, hcap⟩, W, hW, hq⟩
  · rintro ⟨k, p, hk, c, ⟨hc, hcap⟩, W, hW, hq⟩
    exact ⟨(c, W), ⟨k, p, hk, hc, hW⟩, hcap, hq⟩

theorem union_capped_gated_no_iff (ps : List (Standin n)) (w : Option Worlds) :
    (∃ x ∈ unionFamily ps w, hiddenCount hidden x.1.1 ≤ cap ∧ ¬ Ops.LinkQ x.2 n ℓ S T x.1.2) ↔
      ∃ k p, ps[k]? = some p ∧ p.loOK = true ∧ (∃ W, worldOK w k W ∧ ¬ Ops.LinkQ W n ℓ S T p.known) ∧
        hiddenCount hidden p.minSlots ≤ cap := by
  simp only [← capped_gated_no_iff]
  constructor
  · rintro ⟨⟨c, W⟩, ⟨k, p, hk, hc, hW⟩, hcap, hq⟩
    exact ⟨k, p, hk, c, ⟨hc, hcap⟩, W, hW, hq⟩
  · rintro ⟨k, p, hk, c, ⟨hc, hcap⟩, W, hW, hq⟩
    exact ⟨(c, W), ⟨k, p, hk, hc, hW⟩, hcap, hq⟩

end Cascade.Standin.HiddenRoutes.ExactCap
