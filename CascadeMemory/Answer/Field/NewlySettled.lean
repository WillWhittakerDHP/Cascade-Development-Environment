import Cascade.Family

/-!
# Answers settled by a restriction, and families determined by them

`NewlySettles Γ e q a` says that accepting `e` determines `q`, which `Γ` left without a determined answer; before, `q`
was then underdetermined (`newlySettles_iff`).

For a class of questions the coarsest sufficient summary of a family is the view of their fields
(`Cascade.Observation.Retention.view_coarsest`, with the family as state and its field as the answer to a question).
The fields of one fixed question after every restriction already determine the whole family (`eq_iff_forall_restrict`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field
open Cascade.Family

variable {M A : Type} {Γ Γ' : Set M} {q : M → A}

/-- Accepting `e` settles `q` to `a`, and `q` had no determined answer before.  A reading `w` of `obs` is the
evidence `obs · = w`. -/
def NewlySettles (Γ : Set M) (e : M → Prop) (q : M → A) (a : A) : Prop :=
  Determined (restrict Γ e) q a ∧ ¬ ∃ b, Determined Γ q b

theorem newlySettles_iff {e : M → Prop} {a : A} :
    NewlySettles Γ e q a ↔ Determined (restrict Γ e) q a ∧ Underdetermined Γ q := by
  refine and_congr_right fun h => ⟨fun hn => ?_, fun hu ⟨_, hb⟩ => determined_not_underdetermined hb hu⟩
  obtain ⟨m, hm⟩ := h.1
  exact ((trichotomy Γ q).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨m, hm.1⟩)).resolve_left hn

theorem eq_iff_forall_restrict :
    (∀ e : M → Prop, Field (restrict Γ e) q = Field (restrict Γ' e) q) ↔ Γ = Γ' := by
  refine ⟨fun h => Set.ext fun m => ?_, fun h _ => h ▸ rfl⟩
  have key : ∀ Δ : Set M, m ∈ Δ ↔ q m ∈ Field (restrict Δ (· = m)) q := fun Δ =>
    ⟨fun hm => ⟨m, ⟨hm, rfl⟩, rfl⟩, by rintro ⟨_, ⟨hm, rfl⟩, -⟩; exact hm⟩
  rw [key, key, h]

end Cascade.Answer.Field
