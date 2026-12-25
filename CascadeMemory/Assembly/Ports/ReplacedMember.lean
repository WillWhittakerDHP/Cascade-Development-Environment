import CascadeMemory.Assembly.Ports.Junctions

/-!
# When the shared value survives the replacement of a member

One member `k₀` of a junction gets another law `L`.  The junction has a state with the value `v` afterwards exactly when
`L` admits at `v` one of the flows that the supply and the other members leave to `k₀` there (`remainingFlows`,
`exists_state_update_iff`).

If the supply fixes the total flow at `v` and each other member its own flow, at most one flow is left
(`remainingFlows_subsingleton`).  So from a state with the value `v` the value can be kept exactly when the new law
admits the old flow of the member (`value_kept_iff`), and then the state is the old one (`state_eq_of_value_kept`).
The criterion is right for all new laws only if no other flow is left (`value_kept_iff_all_laws`): if the other member
may take any flow, the value can be kept where the new law refuses the old flow (`value_kept_flow_refused`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {V I κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The flows of `k₀` that the supply and the other members admit at the value `v`. -/
def remainingFlows [AddCommMonoid I] (W : Set (V × I)) (S : κ → Set (V × I)) (k₀ : κ) (v : V) : Set I :=
  {i | ∃ j : κ → I, j k₀ = i ∧ (v, ∑ k, j k) ∈ W ∧ ∀ k ≠ k₀, (v, j k) ∈ S k}

section Monoid
variable [AddCommMonoid I] {W : Set (V × I)} {S : κ → Set (V × I)} {k₀ : κ} {v : V} {j : κ → I} {L : Set (V × I)}

theorem mem_junction_update_iff :
    (v, j) ∈ Junction W (Function.update S k₀ L) ↔
      (v, ∑ k, j k) ∈ W ∧ (∀ k ≠ k₀, (v, j k) ∈ S k) ∧ (v, j k₀) ∈ L := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun k hk => ?_, ?_⟩, fun ⟨h1, h2⟩ k => ?_⟩
  · simpa [hk] using h k
  · simpa using h k₀
  · rcases eq_or_ne k k₀ with rfl | hk
    · simpa using h2
    · simpa [hk] using h1 k hk

theorem exists_state_update_iff :
    (∃ j, (v, j) ∈ Junction W (Function.update S k₀ L)) ↔ ∃ i ∈ remainingFlows W S k₀ v, (v, i) ∈ L := by
  simp only [mem_junction_update_iff]
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨_, ⟨j, rfl, h1, h2⟩, h3⟩
  · rintro ⟨_, ⟨j, rfl, h1, h2⟩, h3⟩
    exact ⟨j, h1, h2, h3⟩

theorem value_kept_iff_all_laws (h : (v, j) ∈ Junction W S) :
    (∀ L, (∃ j', (v, j') ∈ Junction W (Function.update S k₀ L)) ↔ (v, j k₀) ∈ L) ↔
      (remainingFlows W S k₀ v).Subsingleton := by
  have hj : j k₀ ∈ remainingFlows W S k₀ v := ⟨j, rfl, h.1, fun k _ => h.2 k⟩
  simp only [exists_state_update_iff]
  constructor
  · intro H
    have key i (hi : i ∈ remainingFlows W S k₀ v) : j k₀ = i :=
      congrArg Prod.snd ((H {(v, i)}).1 ⟨i, hi, rfl⟩)
    exact fun a ha b hb => (key a ha).symm.trans (key b hb)
  · exact fun H L => ⟨fun ⟨i, hi, hL⟩ => H hi hj ▸ hL, fun hL => ⟨_, hj, hL⟩⟩

end Monoid

section Cancel
variable [AddCancelCommMonoid I] {W : Set (V × I)} {S : κ → Set (V × I)} {k₀ : κ} {v : V} {j : κ → I}
  {L : Set (V × I)}

theorem remainingFlows_subsingleton (hW : {i | (v, i) ∈ W}.Subsingleton)
    (hS : ∀ k ≠ k₀, {i | (v, i) ∈ S k}.Subsingleton) : (remainingFlows W S k₀ v).Subsingleton := by
  have h := flows_subsingleton (S := Function.update S k₀ Set.univ) k₀ hW fun k hk => by simpa [hk] using hS k hk
  rintro _ ⟨a, rfl, h1, h2⟩ _ ⟨b, rfl, h3, h4⟩
  exact congrFun (h (mem_junction_update_iff.2 ⟨h1, h2, trivial⟩) (mem_junction_update_iff.2 ⟨h3, h4, trivial⟩)) k₀

theorem value_kept_iff (hW : {i | (v, i) ∈ W}.Subsingleton) (hS : ∀ k ≠ k₀, {i | (v, i) ∈ S k}.Subsingleton)
    (h : (v, j) ∈ Junction W S) :
    (∃ j', (v, j') ∈ Junction W (Function.update S k₀ L)) ↔ (v, j k₀) ∈ L :=
  (value_kept_iff_all_laws h).2 (remainingFlows_subsingleton hW hS) L

theorem state_eq_of_value_kept (hW : {i | (v, i) ∈ W}.Subsingleton) (hS : ∀ k ≠ k₀, {i | (v, i) ∈ S k}.Subsingleton)
    (h : (v, j) ∈ Junction W S) {j' : κ → I} (h' : (v, j') ∈ Junction W (Function.update S k₀ L)) : j' = j := by
  have h1 := mem_junction_update_iff.1 h'
  exact flows_subsingleton (S := Function.update S k₀ Set.univ) k₀ hW (fun k hk => by simpa [hk] using hS k hk)
    (mem_junction_update_iff.2 ⟨h1.1, h1.2.1, trivial⟩) (mem_junction_update_iff.2 ⟨h.1, fun k _ => h.2 k, trivial⟩)

end Cancel

theorem value_kept_flow_refused :
    let W : Set (Unit × ℤ) := {p | p.2 = 0}
    let S : Fin 2 → Set (Unit × ℤ) := fun _ => Set.univ
    ((), 0) ∈ Junction W S ∧ ((), (0 : Fin 2 → ℤ) 0) ∉ ({((), 1)} : Set (Unit × ℤ)) ∧
      ∃ j, ((), j) ∈ Junction W (Function.update S 0 {((), 1)}) := by
  refine ⟨by simp [Junction], by simp, ![1, -1], by simp, fun k => ?_⟩
  fin_cases k <;> simp

end Cascade.Assembly.Ports
