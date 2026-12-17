import Research.HiddenRouteCapExamples

/-! # Critic checks for the exact hidden-slot cap (card bgd864mq)

Edge cases and the prose-only claims of the card:
* `forced_exact` — with consistent facts, a slot is in every completion iff it is in `forced p`
  ("no other slot is forced"), and `Γ_empty_of_not_loOK` — without them every slot is vacuously
  forced;
* `LoOKNeeded.witness` — the `p.loOK` conjunct of `capped_yes_iff` cannot be dropped;
* `no_served_jointly` — one completion `(forced p, p.known)` serves every question whose no is
  possible under the cap;
* `leastCap_le`, `leastCap_attained` — `leastCap` is the minimum over walks;
* `zero_length` — at ℓ = 0 both sides of `capped_yes_iff` are false.
-/

namespace HiddenRoute.Exact.Critique
open Cascade Cascade.Standin Prep Reduce HiddenRoute HiddenRoute.Exact
variable {n : Nat}

theorem Γ_empty_of_not_loOK (p : Standin n) (h : p.loOK = false) : p.Γ = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have := ((edges_family p c.2).mp ⟨c.1, hc⟩).1
  rw [h] at this
  exact Bool.false_ne_true this

/-- "No other slot is forced", as a theorem: with consistent facts, `forced p` is exactly the set
of slots present in every completion. -/
theorem forced_exact (p : Standin n) (hok : p.loOK = true) (u : Fin n) :
    (∀ c ∈ p.Γ, u ∈ c.1) ↔ u ∈ forced p :=
  ⟨fun h => h _ (forced_completion p hok), fun hu _ hc => forced_mem p hc u hu⟩

/-- Possible no answers under a cap are all served by `(forced p, p.known)`. -/
theorem no_served_jointly (p : Standin n) (hidden : Finset (Fin n)) (cap : Nat) {m : Nat}
    (Q : Fin m → RouteQ n)
    (h : ∀ i, ∃ c ∈ capped p hidden cap, ¬ ULinkQ n (Q i).ℓ (Q i).S (Q i).T c.2)
    (i0 : Fin m) :
    (forced p, p.known) ∈ capped p hidden cap ∧
      ∀ i, ¬ ULinkQ n (Q i).ℓ (Q i).S (Q i).T p.known := by
  obtain ⟨hok, -, hcap⟩ := (capped_no_iff p hidden cap _ _ _).mp (h i0)
  exact ⟨⟨forced_completion p hok, hcap⟩,
    fun i => ((capped_no_iff p hidden cap _ _ _).mp (h i)).2.1⟩

theorem leastCap_le (p : Standin n) (hidden : Finset (Fin n)) {ℓ : Nat} {S T : List (Fin n)}
    (h : ULinkQ n ℓ S T p.hiN) {V : List (Fin n)} (hV : RouteSlots n ℓ S T p.hiN V) :
    leastCap p hidden ℓ S T h ≤ hiddenCount hidden (forced p ++ V) := by
  classical
  unfold leastCap
  exact Nat.find_min' _ ⟨V, hV, le_rfl⟩

theorem leastCap_attained (p : Standin n) (hidden : Finset (Fin n)) {ℓ : Nat}
    {S T : List (Fin n)} (h : ULinkQ n ℓ S T p.hiN) :
    ∃ V, RouteSlots n ℓ S T p.hiN V ∧
      hiddenCount hidden (forced p ++ V) = leastCap p hidden ℓ S T h := by
  classical
  obtain ⟨V, hV, hle⟩ := Nat.find_spec (exists_cost p hidden h)
  exact ⟨V, hV, le_antisymm hle (leastCap_le p hidden h hV)⟩

theorem zero_length (p : Standin n) (hidden : Finset (Fin n)) (cap : Nat) (S T : List (Fin n)) :
    ¬ ∃ c ∈ capped p hidden cap, ULinkQ n 0 S T c.2 := by
  rintro ⟨c, -, a, -, z, -, k, h1, h2, -⟩
  omega

namespace LoOKNeeded
open HiddenRoute.Exact.Examples

/-- A known edge that is also excluded: `loOK` fails, yet `hiN` keeps the possible edge 0 → 1. -/
def p : Standin 2 :=
  { ports := [0, 1], named := [], presentLo := [0, 1], maybe := [], known := [ge 1 0],
    possible := [ge 0 1], excluded := [ge 1 0] }

theorem route : RouteSlots 2 1 [0] [1] p.hiN [0, 1] :=
  ⟨0, by simp, 1, by simp, [1], rfl, by decide, by decide,
    VWalk.cons (ge 0 1) (by decide) rfl rfl (VWalk.nil 1)⟩

/-- The right side of `capped_yes_iff` without its `p.loOK` conjunct holds at cap 0, but no
capped (indeed no admissible) completion exists. -/
theorem witness :
    (∃ V, RouteSlots 2 1 [0] [1] p.hiN V ∧ hiddenCount ∅ (forced p ++ V) ≤ 0) ∧
      ¬ ∃ c ∈ capped p ∅ 0, ULinkQ 2 1 [0] [1] c.2 := by
  refine ⟨⟨_, route, by decide⟩, ?_⟩
  rintro ⟨c, ⟨hc, -⟩, -⟩
  have := Γ_empty_of_not_loOK p (by decide)
  rw [this] at hc
  exact hc

end LoOKNeeded

end HiddenRoute.Exact.Critique
