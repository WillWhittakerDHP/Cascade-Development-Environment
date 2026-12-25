import CascadeMemory.Form.Glue.Attachment.Realization
import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Local families on covers: the hull, a whole window, a single assignment

The canonical candidate of the family induced by `D` on windows `u` is the local hull of `D`
(`canon_range_familyOf`).  When the whole is among the windows, every compatible family has exactly one realization,
whatever cycles the other windows form (`realized_iff_eq_canon_of_univ_mem`).  When a nonempty family of windows covers
the constituents, the family induced by one complete assignment is realized by that assignment alone
(`realized_familyOf_singleton_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Attachment

open Windows.JoinDependency (realized_of_univ res)

variable {P : Type} {V : P → Type}

theorem canon_range_familyOf {J : Type} (u : J → Set P) (D : Set (∀ p, V p)) :
    canon (Set.range u) (familyOf D) = Splits.LocalHull.H u D := by
  ext g
  rw [mem_canon, Set.forall_mem_range]
  exact forall_congr' fun j => exists_congr fun d => and_congr_right fun _ =>
    eq_comm.trans (Splits.LocalHull.proj_eq_iff _ _ _)

theorem realized_iff_eq_canon_of_univ_mem {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)}
    (hC : Set.univ ∈ C) (hc : Compatible C e) (G : Set (∀ p, V p)) :
    Realized C e G ↔ G = canon C e := by
  have key := realized_of_univ (S := Set.univ) (U := fun U : C => U.1) (i := ⟨_, hC⟩) rfl
    (fun x _ => ⟨fun p => x ⟨p, trivial⟩, trivial, rfl⟩) hc
  have inj : Function.Injective (res (V := V) Set.univ) :=
    fun g g' h => funext fun p => congrFun h ⟨p, trivial⟩
  have hK := realizable_iff_canon.1 ⟨_, key⟩
  exact ⟨fun h => inj.image_injective ((h.2 ⟨_, hC⟩).trans (hK.2 ⟨_, hC⟩).symm), fun h => h ▸ hK⟩

theorem realized_familyOf_singleton_iff {C : Set (Set P)} (hne : C.Nonempty) (hcov : ⋃₀ C = Set.univ)
    (g : ∀ p, V p) (G : Set (∀ p, V p)) : Realized C (familyOf {g}) G ↔ G = {g} := by
  refine ⟨(unique_realization_iff C {g}).2 ⟨Set.Subset.antisymm (fun h hh => funext fun p => ?_) ?_, ?_⟩ G,
    fun h => h ▸ realized_iff.2 fun _ _ => rfl⟩
  · obtain ⟨U, hU, hp⟩ := hcov.superset (Set.mem_univ p)
    obtain ⟨_, rfl, h⟩ := mem_canon.1 hh U hU
    exact (congrFun h ⟨p, hp⟩).symm
  · exact fun h hh => mem_canon.2 fun U _ => ⟨h, hh, rfl⟩
  · exact fun _ _ => hne.imp fun _ hU => ⟨hU, fun _ hh _ => by simp_all⟩

end Cascade.Form.Glue.Attachment
