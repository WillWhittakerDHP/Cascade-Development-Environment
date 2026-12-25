import CascadeMemory.Form.Glue.CommutingInterfaces
import CascadeMemory.Form.Glue.ConditionalIndependence
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Independence of the ear conditions

Neither ear condition implies the other (`conditions_independent`).  Two carriers can have the same co-occurrence for
each pair of readings while one can be eliminated and the other does not glue (`same_pairs_differ_in_gluing`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Examples.EarConditions

open JoinInterface Setoid

theorem conditions_independent :
    -- on `00, 01, 10`: the two coordinates, and the point itself
    let v : ∀ _ : Fin 3, Fin 3 → Fin 3 := ![![0, 0, 1], ![0, 1, 0], id]
    (ker (v 0) ⊔ kerOn v {1} = ker (v 0) ⊔ ker (v 1) ∧ ¬ Permute (ker (v 0)) (kerOn v {1})) ∧
      Permute (ker (v 0)) (kerOn v {1, 2}) ∧ ker (v 0) ⊔ kerOn v {1, 2} ≠ ker (v 0) ⊔ ker (v 1) := by
  intro v
  have h1 : kerOn v {1} = ker (v 1) := by simp [kerOn]
  have h2 : kerOn v {1, 2} = ⊥ := by
    ext s t
    rw [kerOn_rel]
    exact ⟨fun h => h 2 (by simp), fun h _ _ => congrArg _ h⟩
  refine ⟨⟨by rw [h1], fun h => ?_⟩, ?_, fun h => ?_⟩
  · rw [h1] at h
    have := (permute_iff.1 h 1 2).1 ⟨0, rfl, rfl⟩
    simp only [ker_def, v] at this
    revert this
    decide
  · rw [h2, permute_iff]
    exact fun s u => ⟨fun ⟨_, h, e⟩ => ⟨s, rfl, (e : _ = u) ▸ h⟩, fun ⟨_, e, h⟩ => ⟨u, (e : s = _) ▸ h, rfl⟩⟩
  · rw [h2, sup_bot_eq] at h
    have : ker (v 1) ≤ ker (v 0) := h ▸ le_sup_right
    exact absurd (le_def.1 this (x := 0) (y := 2) rfl) (by simp [v, ker_def])

/-- The three coordinates on all Boolean triples. -/
def cube (i : Fin 3) (s : Fin 3 → Bool) : Bool := s i

/-- The three coordinates on the even triples. -/
def even (i : Fin 3) (s : Bool × Bool) : Bool := ![s.1, s.2, s.1 ^^ s.2] i

theorem same_pairs_differ_in_gluing :
    (∀ i j, i ≠ j → K (L := fun _ => Bool) cube i j = K (L := fun _ => Bool) even i j) ∧
      Eliminable (L := fun _ => Bool) cube Set.univ ∧
      ∃ e : Fin 3 → Set Bool, Attainable (L := fun _ => Bool) even Set.univ e ∧
        JoinConsistent (L := fun _ => Bool) even Set.univ e ∧ ¬ RealizedOn (L := fun _ => Bool) even Set.univ e := by
  have hc : ∀ i j, i ≠ j → ∀ a b, K (L := fun _ => Bool) cube i j a b := by unfold K cube; decide
  have he : ∀ i j, i ≠ j → ∀ a b, K (L := fun _ => Bool) even i j a b := by unfold K even; decide
  refine ⟨fun i j h => funext₂ fun a b => propext ⟨fun _ => he i j h a b, fun _ => hc i j h a b⟩, ?_,
    ![{false}, {false}, {true}], ?_, ?_, fun h => ?_⟩
  · have step : ∀ {R : Set (Fin 3)} {i j}, i ∉ R → j ∈ R → Eliminable (L := fun _ => Bool) cube R →
        Eliminable (L := fun _ => Bool) cube (insert i R) := fun {R i j} hi hj hR => by
      obtain ⟨ha, hb⟩ := (ConditionalIndependence.ear_conditions_iff_condIndep (L := fun _ => Bool) (v := cube)
        (i := i) hj).2 fun s t _ => ⟨Function.update t i (s i), by simp [cube], fun k hk => by
          simp [cube, show k ≠ i from fun e => hi (e ▸ hk)]⟩
      exact .step hi hj ha hb hR
    convert step (i := 0) (j := 1) (by simp) (by simp) (step (i := 1) (j := 2) (by simp) rfl (.single 2)) using 1
    ext i; fin_cases i <;> simp
  · exact fun i _ a _ => (by unfold even; decide : ∀ i a, ∃ s, even i s = a) i a
  · intro i _ j _ hij
    rw [jimg_eq_iff_Kσ (v := even) (L := fun _ => Bool)]
    · have : ∀ i : Fin 3, ∃ a, a ∈ (![{false}, {false}, {true}] : Fin 3 → Set Bool) i := by
        intro i; fin_cases i <;> simp
      exact ⟨fun a _ => (this j).imp fun b hb => ⟨hb, K_le_Kσ _ _ _ _ (he i j hij a b)⟩,
        fun b _ => (this i).imp fun a ha => ⟨ha, K_le_Kσ _ _ _ _ (he i j hij a b)⟩⟩
    all_goals exact fun a _ => (by unfold even; decide : ∀ i a, ∃ s, even i s = a) _ a
  · obtain ⟨s, hs, -⟩ := (h 0 trivial).superset (show false ∈ _ from rfl)
    have h0 : s.1 = false := hs 0 trivial
    have h1 : s.2 = false := hs 1 trivial
    have h2 : (s.1 ^^ s.2) = true := hs 2 trivial
    simp [h0, h1] at h2

end Cascade.Form.Glue.Examples.EarConditions
