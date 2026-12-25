import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Function
import Cascade.Answer.Field
import Cascade.Observation
import CascadeMemory.DutyAssignment.Services.WarrantedComparison
import CascadeMemory.DutyAssignment.Services.Location

open Cascade.DutyAssignment.Services.WarrantedComparison (PathState PathState.filter PathState.inlet allFilter allValve
  endpoints reversedOutlet crossed)

/-!
# Limits of the comparison of attributions

* `restates_iff_injective_correspondence`: `p` restates `q` on `Γ` iff some relabelling that is injective on the
  realized labels of `q` carries `q` to `p`.  A relabelling that is not injective can exist while the partitions
  differ (`correspondence_without_restates`).
* `crossed_eq_reversed`: the evidence that two outlets differ is the permission set of the reversed correspondence, so
  under that correspondence it conforms.
* `locatedTo_mono`: locating sets are upward closed.
* `filter_share_open_after_mid`: the intermediate reading leaves the filter's share open.
  `valve_open_across_occasions`: with the intermediate reading taken on another occasion, the valve's share stays open.
-/

namespace Cascade.DutyAssignment.Services.WarrantedComparison.Limits

open Cascade Cascade.Answer Cascade.Observation
open Services.Division (LocatedTo)

/-! ## Relabellings and partitions -/

section Correspondence
variable {M A B : Type}

theorem correspondence_without_restates :
    (∃ σ : Bool → Unit, ∀ m ∈ (Set.univ : Set Bool), (fun _ => ()) m = σ (id m)) ∧
    ¬ Restates (Set.univ : Set Bool) (fun _ : Bool => ()) (id : Bool → Bool) := by
  refine ⟨⟨fun _ => (), fun _ _ => rfl⟩, ?_⟩
  intro h
  have := h.1 true trivial false trivial rfl
  exact Bool.noConfusion this

theorem restates_iff_injective_correspondence [Nonempty A] (Γ : Set M) (p : M → A) (q : M → B) :
    Restates Γ p q ↔ ∃ σ : B → A, Set.InjOn σ (q '' Γ) ∧ ∀ m ∈ Γ, p m = σ (q m) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := resolves_iff_factor.mp h.2
    refine ⟨σ, ?_, hσ⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
    exact h.1 m hm m' hm' (by rw [hσ m hm, hσ m' hm', he])
  · rintro ⟨σ, hinj, hσ⟩
    refine ⟨fun m hm m' hm' he => hinj ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩ ?_,
      fun m hm m' hm' he => by rw [hσ m hm, hσ m' hm', he]⟩
    rw [← hσ m hm, ← hσ m' hm', he]

end Correspondence

/-! ## The crossed evidence is the reversed permission set -/

theorem crossed_eq_reversed : crossed = reversedOutlet := by
  ext ⟨a, b⟩; cases a <;> cases b <;> simp [crossed, reversedOutlet]

/-! ## Location to a set of components -/

section Location
variable {H ι : Type}

theorem locatedTo_mono {J : Set H} {P : ι → Set H} {K K' : Set ι}
    (h : LocatedTo J P K) (hk : K ⊆ K') : LocatedTo J P K' := fun v hv =>
  let ⟨i, hi, hn⟩ := h v hv; ⟨i, hk hi, hn⟩

end Location

/-! ## The intermediate reading, on the same occasion and on another -/

def withMid (m : ℚ) : Set PathState := {x | x ∈ endpoints ∧ x.s - x.line - x.filter = m}

def a20 : PathState := ⟨60, 0, 40, 12, le_refl _, by norm_num, by norm_num⟩
def b20 : PathState := ⟨60, 40, 0, 12, by norm_num, le_refl _, by norm_num⟩

theorem filter_share_open_after_mid : Field.Underdetermined (withMid 20) PathState.filter :=
  ⟨a20, ⟨⟨rfl, by norm_num [PathState.inlet, a20]⟩, by norm_num [a20]⟩,
   b20, ⟨⟨rfl, by norm_num [PathState.inlet, b20]⟩, by norm_num [b20]⟩, by norm_num [a20, b20]⟩

/-- Two occasions: the endpoints are read on the first, the intermediate reading on the second. -/
def twoOcc (m : ℚ) : Set (PathState × PathState) :=
  {p | p.1 ∈ endpoints ∧ p.2.s - p.2.line - p.2.filter = m}

def y20 : PathState := ⟨60, 0, 40, 0, le_refl _, by norm_num, le_refl _⟩

theorem valve_open_across_occasions :
    Field.Underdetermined (twoOcc 20) (fun p => p.1.valve) :=
  ⟨(allFilter, y20), ⟨⟨rfl, by norm_num [PathState.inlet, allFilter]⟩, by norm_num [y20]⟩,
   (allValve, y20), ⟨⟨rfl, by norm_num [PathState.inlet, allValve]⟩, by norm_num [y20]⟩,
   by norm_num [allFilter, allValve]⟩

end Cascade.DutyAssignment.Services.WarrantedComparison.Limits
