import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Choice.Transversal.ExactConverses

open Cascade.Choice.Transversal.ExactConverses (PairCriterion)

/-!
# Sufficiency and settling with finite access, and boundary examples

* `exists_settleable_iff_sufficient`: with finite access, some allowance settles iff the access is sufficient
  (`Cascade.Settling.settleable_iff_no_obstruction` composed with `sufficient_iff_no_obstruction`); needs
  `[Nonempty Y]` (`nonempty_response_needed`).  For tests added to an access already held see
  `Allowance.settleable_union_iff_hits`.
* `pairCriterion_empty_issue`: for the empty issue the pair criterion is sufficiency, though the issue is not pairwise
  witnessed; compare `ExactConverses.pairwiseWitnessed_iff_forall_empty`, where `∅ ∈ I`.
* `cantor_sufficient`: all coordinates together settle whether a Boolean sequence is false throughout.  No finite
  part of them does, although outcomes are finite and the profile image is closed (`Compactness.cantor_boundary`).
* The tests "is it `i`?" on `ℕ` (`Settling.Limits.InfiniteFamily.t`) are together sufficient for naming the number
  (`Compactness.nat_locallyCertified`), yet no allowance settles it (`Settling.Limits.InfiniteFamily.never`).
-/

namespace Cascade.Choice.Transversal.BoundaryWitnesses

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

/-! ## Access -/

section Access

variable {X Y ι O : Type}

theorem exists_settleable_iff_sufficient [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑A : Set ι) n Γ) ↔ Sufficient (mentionSome R) t (↑A : Set ι) Γ := by
  rw [settleable_iff_no_obstruction, sufficient_iff_no_obstruction (mentionSome_down R)]
  constructor
  · rintro h S ⟨hS, hne, hnI, hins⟩
    exact hnI (h S hS hne hins)
  · intro h Δ hΔ hne hins
    by_contra hc
    exact h Δ ⟨hΔ, hne, hc, hins⟩

theorem strat_empty : Tree Unit Unit Empty → False
  | .done e => e.elim
  | .ask _ k => strat_empty (k ())

theorem nonempty_response_needed :
    Sufficient (mentionSome (fun (_ : Unit) (_ : Empty) => True)) (fun (_ : Unit) (_ : Unit) => ())
        (↑(∅ : Finset Unit) : Set Unit) (∅ : Set Unit) ∧
    ¬ ∃ n, Settleable (fun (_ : Unit) (_ : Empty) => True) (fun (_ : Unit) (_ : Unit) => ())
        (↑(∅ : Finset Unit) : Set Unit) n (∅ : Set Unit) :=
  ⟨fun _ hx => hx.elim, fun ⟨_, σ, _, _⟩ => strat_empty σ⟩

end Access

/-! ## The pair criterion for the empty issue -/

section Pairs

variable {X ι O : Type}

theorem pairCriterion_empty_issue :
    IsLowerSet (∅ : Issue X) ∧ ¬ PairwiseWitnessed (∅ : Issue X) ∧
    ∀ (t : ι → X → O) (J : Set ι) (Γ : Set X),
      (Sufficient (∅ : Issue X) t J Γ ↔ PairCriterion (∅ : Issue X) t J Γ) := by
  refine ⟨fun _ _ _ h => absurd h (Set.notMem_empty _),
    fun h => Set.notMem_empty _ (h ∅ fun _ hx => hx.elim), fun t J Γ => ⟨?_, ?_⟩⟩
  · intro h x hx
    exact absurd (h x hx) (Set.notMem_empty _)
  · intro h x hx
    obtain ⟨i, -, hne⟩ := h x hx x hx (Set.notMem_empty _)
    exact absurd rfl hne

end Pairs

/-! ## Naming whether a Boolean sequence is false throughout -/

section Cantor

def cT (i : ℕ) (x : ℕ → Bool) : Bool := x i

/-- Two responses: `true` exactly at the all-`false` sequence. -/
def cR (x : ℕ → Bool) (b : Bool) : Prop := (b = true ↔ ∀ n, x n = false)

theorem cantor_sufficient : Sufficient (mentionSome cR) cT Set.univ Set.univ := by
  intro x _
  by_cases hx : ∀ n, x n = false
  · refine ⟨true, fun x' hx' => ?_⟩
    have : x' = x := funext fun i => hx'.2 i trivial
    subst this
    simpa [cR] using hx
  · refine ⟨false, fun x' hx' => ?_⟩
    have : x' = x := funext fun i => hx'.2 i trivial
    subst this
    simpa [cR] using hx

end Cantor

end Cascade.Choice.Transversal.BoundaryWitnesses
