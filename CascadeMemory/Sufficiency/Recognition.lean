import CascadeMemory.Observation.Filtering.SetMembership
import CascadeMemory.Sufficiency.PointDetermination.FixedImageLadder

/-!
# Evidence recognized from a view

For a yes/no question the decoder can be written down: answer yes at `v` when some admitted situation with view `v`
does (`recognizes_iff_exists`).  Recognition also says that, given the view, knowing the situation does not narrow the
possible verdicts, and that the view is lumpable for the partial step that keeps the situations with `e` where they are
and stops the others (`recognizes_tfae`).  The update by evidence is that step (`post_keep`).

At one retained image the updated answers can be determined when the survivors' image is not, even if the question
takes two values on the survivors of every family with that image (`two_answers_not_survivors`).
-/

set_option autoImplicit false

namespace Cascade.Sufficiency

open Cascade.Family Cascade.Answer Cascade.Observation.Filtering Cascade.Sufficiency.PointDetermination.Ladder
open _root_.Organization.Incidence (exImg)

variable {M V : Type} {D : Set M} {α : M → V} {e : M → Prop}

theorem recognizes_iff_exists : Recognizes D α e ↔ ∀ m ∈ D, (e m ↔ ∃ n ∈ D, α n = α m ∧ e n) :=
  ⟨fun h m hm => ⟨fun he => ⟨m, hm, rfl, he⟩, fun ⟨n, hn, hα, he⟩ => (h n hn m hm hα).1 he⟩,
    fun h m hm n hn hα => by rw [h m hm, h n hn, hα]⟩

theorem post_keep (e : M → Prop) (Γ : Set M) : exImg (fun m n => m = n ∧ e m) Γ = restrict Γ e := by
  ext n
  exact ⟨fun ⟨_, hm, h, he⟩ => h ▸ ⟨hm, he⟩, fun ⟨hn, he⟩ => ⟨n, hn, rfl, he⟩⟩

theorem recognizes_tfae (D : Set M) (α : M → V) (e : M → Prop) : List.TFAE [
    Recognizes D α e,
    ∀ m ∈ D, fibreField D α e (α m) = {e m},
    ∀ m ∈ D, ∀ m' ∈ D, α m = α m' →
      α '' exImg (fun m n => m = n ∧ e m) {m} = α '' exImg (fun m n => m = n ∧ e m) {m'}] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h m hm => (fibreField_eq_singleton_iff ⟨m, hm, rfl⟩ _).2 fun n hn hα => propext (h n hn m hm hα),
      fun h m hm n hn hα => ?_⟩
    rw [(fibreField_eq_singleton_iff ⟨n, hn, rfl⟩ _).1 (h n hn) m hm hα]
  tfae_have 1 ↔ 3 := by
    rw [← post_image_update_iff, ← image_update_iff]
    simp only [post_keep]
  tfae_finish

theorem two_answers_not_survivors :
    let α : Fin 4 → Fin 3 := ![0, 0, 1, 2]
    let e : Fin 4 → Prop := (· ≠ 1)
    let q : Fin 4 → Bool := fun m => α m ≠ 2
    (∀ Γ, α '' Γ = Set.univ → Field (restrict Γ e) q = {true, false}) ∧
      ∃ Γ Γ', α '' Γ = Set.univ ∧ α '' Γ' = Set.univ ∧ α '' restrict Γ e ≠ α '' restrict Γ' e := by
  intro α e q
  refine ⟨fun Γ h => ?_, Set.univ, {1, 2, 3}, ?_, ?_, fun h => ?_⟩
  · have h1 : (2 : Fin 4) ∈ Γ := by
      obtain ⟨m, hm, h⟩ := h.ge (Set.mem_univ 1); fin_cases m <;> simp_all [α]
    have h2 : (3 : Fin 4) ∈ Γ := by
      obtain ⟨m, hm, h⟩ := h.ge (Set.mem_univ 2); fin_cases m <;> simp_all [α]
    ext b
    cases b
    · exact iff_of_true ⟨3, ⟨h2, by decide⟩, by decide⟩ (by simp)
    · exact iff_of_true ⟨2, ⟨h1, by decide⟩, by decide⟩ (by simp)
  · ext v; fin_cases v <;> simp [α]
  · ext v; fin_cases v <;> simp [α]
  · obtain ⟨m, ⟨hm, he⟩, h0⟩ := h.le ⟨0, ⟨trivial, by decide⟩, rfl⟩
    rcases hm with rfl | rfl | rfl
    · exact he rfl
    all_goals exact absurd h0 (by decide)

end Cascade.Sufficiency
