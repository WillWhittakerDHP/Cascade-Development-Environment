import CascadeMemory.Correspondence.Presentations.Transfer

/-!
# Transfer for a chosen target repertoire, and native operations between translated ones

After a translated word the target may go on with any operations from a set `Ω` containing the letters of the
translations.  Agreement with the translated source run is then a condition on single source operations, for every such
`Ω` and every observation of the target (`fut_transfer_iff`).  For the whole repertoire the condition is `HWeakFull`.
Allowing single letters of the translations asks more than allowing only whole translations: in
`single_letters_ask_more` the source operation is two turns through four positions, `HObs` and `HWeak` hold, and
`HWeakFull` fails.

Native operations between source operations need, besides, a source state for each native result
(`exists_interleaved_transfer_iff`).  Such a state can be missing (`Examples.WeakNotStrong.swap_no_counterpart`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Presentations.Transfer

open Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons runOps_append Fut)

variable {S₁ S₂ Op₁ Op₂ O : Type*} (act₁ : S₁ → Op₁ → S₁) (act₂ : S₂ → Op₂ → S₂) (obs : S₂ → O)
  (ω : Op₁ → List Op₂) (τ : S₁ → S₂)

theorem fut_transfer_iff {Ω : Set Op₂} (hΩ : ∀ o, ∀ a ∈ ω o, a ∈ Ω) :
    (∀ s w, Fut act₂ obs Ω (runOps act₂ (τ s) (w.flatMap ω)) (τ (runOps act₁ s w))) ↔
      ∀ s o, Fut act₂ obs Ω (τ (act₁ s o)) (runOps act₂ (τ s) (ω o)) := by
  refine ⟨fun h s o u hu => by simpa using (h s [o] u hu).symm, fun h s w => ?_⟩
  induction w generalizing s with
  | nil => exact fun _ _ => rfl
  | cons o w ih =>
    intro u hu
    have hwu : ∀ a ∈ w.flatMap ω ++ u, a ∈ Ω := fun a ha => (List.mem_append.1 ha).elim
      (fun ha => let ⟨o', _, ha⟩ := List.mem_flatMap.1 ha; hΩ o' a ha) (hu a)
    rw [runOps_cons, ← ih (act₁ s o) u hu, List.flatMap_cons, runOps_append, ← runOps_append,
      ← h s o _ hwu, runOps_append]

theorem exists_interleaved_transfer_iff {N : Type*} (ν : N → Op₂) {Ω : Set Op₂}
    (hΩ : ∀ o, ∀ a ∈ ω o, a ∈ Ω) (hν : ∀ n, ν n ∈ Ω) :
    (∃ g : S₁ → N → S₁, ∀ s (w : List (Op₁ ⊕ N)),
      Fut act₂ obs Ω (runOps act₂ (τ s) (w.flatMap (Sum.elim ω fun n => [ν n])))
        (τ (runOps (fun s => Sum.elim (act₁ s) (g s)) s w))) ↔
      (∀ s o, Fut act₂ obs Ω (τ (act₁ s o)) (runOps act₂ (τ s) (ω o))) ∧
        ∀ s n, ∃ s', Fut act₂ obs Ω (τ s') (act₂ (τ s) (ν n)) := by
  have hΩ' : ∀ o, ∀ a ∈ Sum.elim ω (fun n => [ν n]) o, a ∈ Ω := by
    rintro (o | n) a ha
    · exact hΩ o a ha
    · exact List.mem_singleton.1 ha ▸ hν n
  simp only [fut_transfer_iff _ act₂ obs _ τ hΩ', Sum.forall, Sum.elim_inl, Sum.elim_inr, runOps_cons,
    runOps_nil, forall_and, exists_and_left]
  exact and_congr_right fun _ => ⟨fun ⟨g, hg⟩ s n => ⟨g s n, hg s n⟩, fun h => by
    choose g hg using h
    exact ⟨g, hg⟩⟩

theorem Examples.WeakNotStrong.swap_no_counterpart :
    ¬ ∃ s', Fut Examples.WeakNotStrong.act₂ Examples.WeakNotStrong.obs₂ Set.univ (Examples.WeakNotStrong.τ s')
      (Examples.WeakNotStrong.act₂ (Examples.WeakNotStrong.τ true) .swap) := by
  rintro ⟨s', h⟩
  have := congrFun (h [] fun _ _ => trivial) .hidden
  revert this
  cases s' <;> decide

theorem single_letters_ask_more :
    let turn : Fin 4 → Unit → Fin 4 := fun t _ => t + 1
    let atOne : Fin 4 → Unit → Bool := fun t _ => decide (t = 1)
    let twice : Unit → List Unit := fun _ => [(), ()]
    HObs (fun (_ : Unit) (_ : Unit) => «false») atOne id id (fun _ => 0) ∧
      HWeak (fun _ _ => ()) turn atOne id twice (fun _ => 0) ∧
      ¬ HWeakFull (fun _ _ => ()) turn atOne twice (fun _ => 0) := by
  intro turn atOne twice
  have even : ∀ (w : List Unit) (t : Fin 4), t = 0 ∨ t = 2 →
      atOne (runOps turn t (w.flatMap twice)) () = «false» := by
    intro w
    induction w with
    | nil => rintro t (rfl | rfl) <;> rfl
    | cons _ w ih => rintro t (rfl | rfl); exacts [ih 2 (.inr rfl), ih 0 (.inl rfl)]
  exact ⟨fun _ _ => rfl, fun _ _ w _ => (even w 0 (.inl rfl)).trans (even w 2 (.inr rfl)).symm,
    fun h => absurd (congrFun (h () () [()] fun _ _ => trivial) ()) (by decide)⟩

end Cascade.Correspondence.Presentations.Transfer
