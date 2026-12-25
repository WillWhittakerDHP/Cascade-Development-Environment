import Mathlib.SetTheory.Cardinal.Order
import CascadeMemory.Agreement.Rejoining.Reconstruction
import Cascade.Agreement

/-!
# The realizable part of a report

The local images of the reconstruction of a report form the greatest realizable report below it (`isGreatest_E_R`).
For two sides joined at an interface, all of the report is realizable iff each supplied entry has a partner on the
other side (`E_R_sides_eq_iff`); two marginals without a shared coordinate are realized iff both are empty or both
nonempty (`exists_marginals_iff`).  Reconstruction from the images of a family depends only on its subfamilies with at
most as many members as there are descriptions (`R_E_eq_iUnion`).  Adding descriptions to a report can leave any given
subset of its reconstruction, and nothing else (`exists_enlargement_iff`).  The agreeing pairs and the disagreeing pairs
of two bits are each reconstructed to every pair (`R_E_agree_disagree`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Reconstruction

variable {X ι : Type} {L : ι → Type} {S : Set X} {r : ∀ i, X → L i}

theorem isGreatest_E_R (e : ∀ i, Set (L i)) :
    IsGreatest {e' | e' ≤ e ∧ ∃ A ⊆ S, E r A = e'} (E r (R S r e)) := by
  refine ⟨⟨E_R_le e, _, R_subset e, rfl⟩, ?_⟩
  rintro _ ⟨h, A, hA, rfl⟩
  exact E_mono ((gc hA e).1 h)

open Cardinal in
theorem R_E_eq_iUnion (A : Set X) : R S r (E r A) = ⋃ T ∈ {T | T ⊆ A ∧ #T ≤ #ι}, R S r (E r T) := by
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun T hT => R_mono (E_mono hT.1))
  choose a ha hax using hx.2
  exact Set.mem_biUnion (x := Set.range a) ⟨Set.range_subset_iff.2 ha, mk_range_le⟩
    ⟨hx.1, fun i => ⟨a i, ⟨i, rfl⟩, hax i⟩⟩

theorem exists_enlargement_iff (e : ∀ i, Set (L i)) (T : Set X) :
    (∃ (κ : Type) (M : κ → Type) (r' : ∀ k, X → M k) (e' : ∀ k, Set (M k)),
      R S (L := Sum.elim L M) (Sum.rec r r') (Sum.rec e e') = T) ↔ T ⊆ R S r e := by
  constructor
  · rintro ⟨κ, M, r', e', rfl⟩ x hx
    exact ⟨hx.1, fun i => hx.2 (.inl i)⟩
  · refine fun h => ⟨Unit, fun _ => X, fun _ => id, fun _ => T, Set.Subset.antisymm (fun x hx => hx.2 (.inr ())) ?_⟩
    exact fun x hx => ⟨(h hx).1, Sum.rec (h hx).2 fun _ => hx⟩

end Cascade.Agreement.Rejoining.Reconstruction

namespace Cascade.Assembly.Reconstruction
open Agreement.Rejoining.Reconstruction (E R)

variable {X Y I : Type}

theorem E_R_sides_eq_iff (ι : X → I) (κ : Y → I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    E proj (R (carrier ι κ) proj (sides Γ₁ Γ₂)) = sides Γ₁ Γ₂ ↔
      (∀ x ∈ Γ₁, ∃ y ∈ Γ₂, ι x = κ y) ∧ ∀ y ∈ Γ₂, ∃ x ∈ Γ₁, ι x = κ y := by
  rw [R_sides, E_eq_sides_iff]
  simp only [Set.ext_iff, join, Set.mem_image, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨_, y, ⟨-, hy, h⟩, rfl⟩ := (h₁ x).2 hx
      exact ⟨y, hy, h⟩
    · obtain ⟨x, _, ⟨hx, -, h⟩, rfl⟩ := (h₂ y).2 hy
      exact ⟨x, hx, h⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x => ⟨?_, fun hx => ?_⟩, fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨_, _, ⟨hx, -⟩, rfl⟩
      exact hx
    · obtain ⟨y, hy, h⟩ := h₁ x hx
      exact ⟨x, y, ⟨hx, hy, h⟩, rfl⟩
    · rintro ⟨_, _, ⟨-, hy, -⟩, rfl⟩
      exact hy
    · obtain ⟨x, hx, h⟩ := h₂ y hy
      exact ⟨x, y, ⟨hx, hy, h⟩, rfl⟩

theorem R_E_agree_disagree :
    let recover := fun A : Set (Bool × Bool) => R Set.univ proj (E proj A)
    recover Agreement.Separating.diag = Set.univ ∧ recover Agreement.Separating.anti = Set.univ := by
  constructor <;> refine Set.eq_univ_of_forall fun ⟨a, b⟩ => ⟨trivial, ?_⟩ <;> rintro (_ | _)
  · exact ⟨(a, a), by cases a <;> simp [Agreement.Separating.diag], rfl⟩
  · exact ⟨(b, b), by cases b <;> simp [Agreement.Separating.diag], rfl⟩
  · exact ⟨(a, !a), by cases a <;> simp [Agreement.Separating.anti], rfl⟩
  · exact ⟨(!b, b), by cases b <;> simp [Agreement.Separating.anti], rfl⟩

end Cascade.Assembly.Reconstruction

namespace Cascade.Agreement.Rejoining.MarginalHull

theorem exists_marginals_iff {X Y : Type} (S : Set X) (T : Set Y) :
    (∃ W : Set (X × Y), Prod.fst '' W = S ∧ Prod.snd '' W = T) ↔ (S.Nonempty ↔ T.Nonempty) := by
  constructor
  · rintro ⟨W, rfl, rfl⟩
    simp only [Set.image_nonempty]
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, by simp, by simpa [Set.not_nonempty_iff_eq_empty, eq_comm] using h⟩
    · exact ⟨S ×ˢ T, Set.fst_image_prod _ (h.1 hS), Set.snd_image_prod hS _⟩

end Cascade.Agreement.Rejoining.MarginalHull
