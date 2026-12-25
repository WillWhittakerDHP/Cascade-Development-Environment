import CascadeMemory.Standin.HiddenRoutes.ExactCapExamples

/-!
# The exact hidden-slot cap: forced slots and joint noes

* `forced_exact`: with consistent facts, a slot is in every completion iff it is in `p.minSlots`.
* `ConsistencyNeeded.witness`: the conjunct `p.loOK` of `capped_yes_iff` cannot be dropped.
* `no_served_jointly`: if each of finitely many questions, at least one, can be answered no within the cap, the
  completion `(p.minSlots, p.known)` is within the cap and answers no to all of them.
* `leastCap_le`, `leastCap_attained`: `leastCap` is the minimum over the walks.
-/

namespace Cascade.Standin.HiddenRoutes.ExactCap.Limits
open Cascade Cascade.Standin Prep Reduce HiddenRoutes ExactCap
variable {n : Nat}

theorem forced_exact (p : Standin n) (hok : p.loOK = true) (u : Fin n) :
    (∀ c ∈ p.Γ, u ∈ c.1) ↔ u ∈ p.minSlots :=
  ⟨fun h => h _ (bot_mem p hok), fun hu _ hc => minSlots_sub hc u hu⟩

theorem no_served_jointly (p : Standin n) (hidden : Finset (Fin n)) (cap : Nat) {m : Nat}
    (Q : Fin m → RouteQ n)
    (h : ∀ i, ∃ c ∈ capped p hidden cap, ¬ ULinkQ n (Q i).ℓ (Q i).S (Q i).T c.2)
    (i0 : Fin m) :
    (p.minSlots, p.known) ∈ capped p hidden cap ∧
      ∀ i, ¬ ULinkQ n (Q i).ℓ (Q i).S (Q i).T p.known := by
  obtain ⟨hok, -, hcap⟩ := (capped_no_iff p hidden cap _ _ _).mp (h i0)
  exact ⟨⟨bot_mem p hok, hcap⟩,
    fun i => ((capped_no_iff p hidden cap _ _ _).mp (h i)).2.1⟩

theorem leastCap_le (p : Standin n) (hidden : Finset (Fin n)) {ℓ : Nat} {S T : List (Fin n)}
    (h : ULinkQ n ℓ S T p.hiN) {V : List (Fin n)} (hV : RouteSlots n ℓ S T p.hiN V) :
    leastCap p hidden ℓ S T h ≤ hiddenCount hidden (p.minSlots ++ V) := by
  classical
  unfold leastCap
  exact Nat.find_min' _ ⟨V, hV, le_rfl⟩

theorem leastCap_attained (p : Standin n) (hidden : Finset (Fin n)) {ℓ : Nat}
    {S T : List (Fin n)} (h : ULinkQ n ℓ S T p.hiN) :
    ∃ V, RouteSlots n ℓ S T p.hiN V ∧
      hiddenCount hidden (p.minSlots ++ V) = leastCap p hidden ℓ S T h := by
  classical
  obtain ⟨V, hV, hle⟩ := Nat.find_spec (exists_cost p hidden h)
  exact ⟨V, hV, le_antisymm hle (leastCap_le p hidden h hV)⟩

namespace ConsistencyNeeded
open ExactCap.Examples

/-- A known edge that is also excluded: `loOK` fails, yet `hiN` keeps the possible edge 0 → 1. -/
def p : Standin 2 :=
  { ports := [0, 1], named := [], presentLo := [0, 1], maybe := [], known := [ge 1 0],
    possible := [ge 0 1], excluded := [ge 1 0] }

theorem route : RouteSlots 2 1 [0] [1] p.hiN [0, 1] :=
  ⟨0, by simp, 1, by simp, [1], rfl, by decide, by decide,
    VWalk.cons (ge 0 1) (by decide) rfl rfl (VWalk.nil 1)⟩

theorem witness :
    (∃ V, RouteSlots 2 1 [0] [1] p.hiN V ∧ hiddenCount ∅ (p.minSlots ++ V) ≤ 0) ∧
      ¬ ∃ c ∈ capped p ∅ 0, ULinkQ 2 1 [0] [1] c.2 := by
  refine ⟨⟨_, route, by decide⟩, ?_⟩
  rintro ⟨c, ⟨hc, -⟩, -⟩
  have := (family_empty_iff p).2 (by decide)
  rw [this] at hc
  exact hc

end ConsistencyNeeded

end Cascade.Standin.HiddenRoutes.ExactCap.Limits
