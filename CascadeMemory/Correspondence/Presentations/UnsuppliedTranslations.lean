import CascadeMemory.Correspondence.Presentations.StateDependentWords

/-!
# State-dependent translations of the operations for a given map of states

If the words chosen for the operations use only letters of `Ω`, every translated run is equivalent, up to the later
answers after words in `Ω`, to the image of the source run iff this holds for one operation at each state
(`fut_translateFrom_iff`). So words for the operations exist, for a given map of states and up to all later answers of
the target, exactly when the image of each result of one operation is reachable in the target, up to future
equivalence, from the image of the state operated on (`exists_translateFrom_iff`). With two switches that can be set
independently, words exist for every map of states (`exists_translateFrom_switches`; the letter `(true, b)` sets the
first switch to `b` and `(false, b)` the second). One word for each operation need not exist
(`no_fixed_word_for_press`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Presentations.Transfer

open Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons runOps_append Fut fut_equivalence)

variable {S₁ S₂ Op₁ Op₂ O : Type*}

theorem fut_translateFrom_iff {act₁ : S₁ → Op₁ → S₁} {act₂ : S₂ → Op₂ → S₂} {obs : S₂ → O} {τ : S₁ → S₂}
    {ω : S₁ → Op₁ → List Op₂} {Ω : Set Op₂} (hΩ : ∀ s o, ∀ a ∈ ω s o, a ∈ Ω) :
    (∀ s w, Fut act₂ obs Ω (runOps act₂ (τ s) (translateFrom act₁ ω s w)) (τ (runOps act₁ s w))) ↔
      ∀ s o, Fut act₂ obs Ω (runOps act₂ (τ s) (ω s o)) (τ (act₁ s o)) := by
  refine ⟨fun h s o => by simpa [translateFrom] using h s [o], fun h s w => ?_⟩
  have mem : ∀ w s, ∀ a ∈ translateFrom act₁ ω s w, a ∈ Ω := by
    intro w
    induction w with
    | nil => simp [translateFrom]
    | cons o w ih => exact fun s a ha => (List.mem_append.1 ha).elim (hΩ s o a) (ih _ a)
  induction w generalizing s with
  | nil => exact fun _ _ => rfl
  | cons o w ih =>
    refine (fut_equivalence Ω).trans (fun u hu => ?_) (ih (act₁ s o))
    rw [translateFrom, runOps_append, ← runOps_append, ← runOps_append _ _ u]
    exact h s o _ fun a ha => (List.mem_append.1 ha).elim (mem w _ a) (hu a)

theorem exists_translateFrom_iff (act₁ : S₁ → Op₁ → S₁) (act₂ : S₂ → Op₂ → S₂) (obs : S₂ → O) (τ : S₁ → S₂) :
    (∃ ω : S₁ → Op₁ → List Op₂, ∀ s w,
      Fut act₂ obs Set.univ (runOps act₂ (τ s) (translateFrom act₁ ω s w)) (τ (runOps act₁ s w))) ↔
      ∀ s o, ∃ u, Fut act₂ obs Set.univ (runOps act₂ (τ s) u) (τ (act₁ s o)) := by
  simp only [fut_translateFrom_iff (Ω := Set.univ) fun _ _ _ _ => trivial, Classical.skolem]

open Agreement.CommonQuestion in
theorem exists_translateFrom_switches (τ : Pos → Bool × Bool) :
    ∃ ω : Pos → Unit → List (Bool × Bool), ∀ s w,
      runOps (fun p l => bif l.1 then setX l.2 p else setY l.2 p) (τ s)
        (translateFrom (fun s _ => press s) ω s w) = τ (runOps (fun s _ => press s) s w) :=
  let ⟨ω, h⟩ := (exists_translateFrom_iff _ _ id τ).2 fun s _ =>
    ⟨[(true, (τ (press s)).1), (false, (τ (press s)).2)], fun _ _ => rfl⟩
  ⟨ω, fun s w => h s w [] (by simp)⟩

end Cascade.Correspondence.Presentations.Transfer
