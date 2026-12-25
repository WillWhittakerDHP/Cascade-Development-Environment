import CascadeMemory.Form.Glue.MultivaluedDependency
import CascadeMemory.Form.Glue.Windows.JoinDependency

/-!
# When the ear conditions hold

A reading determined by one partner in `R` satisfies both ear conditions, on any carrier
(`eliminable_insert_of_ker_le`).  On a full product the kernels of two window restrictions permute and their join is the
kernel of the overlap (`permute_and_sup_ker_res`).  There, when each coordinate has a value, condition (a) of
`JoinInterface.ear_step` says that the new window meets the earlier ones inside its partner, up to coordinates with only
one value (`ear_condition_iff`); so running intersection of the windows without their constant coordinates is enough for
an elimination order (`eliminable_of_runningIntersection`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.JoinInterface

open Setoid
open Windows.JoinDependency (res RunningIntersection)

theorem eliminable_insert_of_ker_le {S : Type} {ι : Type*} {L : ι → Type} {v : ∀ i, S → L i} {R : Set ι} {i j : ι}
    (hj : j ∈ R) (h : ker (v j) ≤ ker (v i)) (hR : Eliminable v R) : Eliminable v (insert i R) := by
  by_cases hi : i ∈ R
  · rwa [Set.insert_eq_of_mem hi]
  have hRi : kerOn v R ≤ ker (v i) := (iInf₂_le j hj).trans h
  refine .step hi hj (by rw [sup_eq_left.2 hRi, sup_eq_left.2 h]) (permute_iff.2 fun s u => ?_) hR
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨s, refl' _ s, trans' _ h1 (le_def.1 hRi h2)⟩,
    fun ⟨_, h1, h2⟩ => ⟨u, trans' _ (le_def.1 hRi h1) h2, refl' _ u⟩⟩

variable {P ι : Type} {V : P → Type}

theorem permute_and_sup_ker_res (A B : Set P) :
    Permute (ker (res (V := V) A)) (ker (res B)) ∧ ker (res (V := V) A) ⊔ ker (res B) = ker (res (A ∩ B)) := by
  classical
  refine (MultivaluedDependency.mvd_iff_permute_and_join_eq _ _ _ ?_ ?_).1 fun s t h =>
    ⟨fun p => if p ∈ A then s p else t p, funext fun p => by simp [res, p.2], funext fun p => ?_⟩
  · exact fun s t h => funext fun p => congrFun h ⟨p, p.2.1⟩
  · exact fun s t h => funext fun p => congrFun h ⟨p, p.2.2⟩
  · by_cases hp : p.1 ∈ A
    · simpa [res, hp] using congrFun h ⟨p, hp, p.2⟩
    · simp [res, hp]

theorem kerOn_res (U : ι → Set P) (R : Set ι) :
    kerOn (fun k => res (V := V) (U k)) R = ker (res (⋃ k ∈ R, U k)) := by
  ext s t
  rw [kerOn_rel]
  exact ⟨fun h => funext fun ⟨p, hp⟩ => by
      obtain ⟨k, hk, hp⟩ := Set.mem_iUnion₂.1 hp
      exact congrFun (h k hk) ⟨p, hp⟩,
    fun h k hk => funext fun p => congrFun h ⟨p, Set.mem_biUnion hk p.2⟩⟩

theorem ear_condition_iff [∀ p, Nonempty (V p)] (U : ι → Set P) {R : Set ι} {i j : ι} (hj : j ∈ R) :
    ker (res (V := V) (U i)) ⊔ kerOn (fun k => res (U k)) R = ker (res (U i)) ⊔ ker (res (U j)) ↔
      ∀ p ∈ U i ∩ ⋃ k ∈ R, U k, Nontrivial (V p) → p ∈ U j := by
  classical
  rw [kerOn_res, (permute_and_sup_ker_res _ _).2, (permute_and_sup_ker_res _ _).2]
  constructor
  · intro h p hp ⟨a, b, hab⟩
    by_contra hj
    let g : ∀ p, V p := fun _ => Classical.arbitrary _
    have := le_def.1 h.ge (x := Function.update g p a) (y := Function.update g p b)
      (funext fun q => by simp [res, show q.1 ≠ p from fun e => hj (e ▸ q.2.2)])
    exact hab (by simpa [res] using congrFun this ⟨p, hp⟩)
  · refine fun h => le_antisymm (fun s t hst => funext fun p => ?_) fun s t hst => funext fun p => ?_
    · exact congrFun hst ⟨p, p.2.1, Set.mem_biUnion hj p.2.2⟩
    · rcases subsingleton_or_nontrivial (V p) with _ | hp
      · exact Subsingleton.elim _ _
      · exact congrFun hst ⟨p, p.2.1, h p p.2 hp⟩

theorem eliminable_of_runningIntersection [∀ p, Nonempty (V p)] {n : ℕ} (U : Fin (n + 1) → Set P)
    (h : RunningIntersection fun k => U k ∩ {p | Nontrivial (V p)}) :
    Eliminable (fun k => res (V := V) (U k)) Set.univ := by
  suffices ∀ m : Fin (n + 1), Eliminable (fun k => res (V := V) (U k)) (Set.Iic m) by
    simpa only [show Set.Iic (Fin.last n) = Set.univ from Set.eq_univ_of_forall Fin.le_last] using this (Fin.last n)
  intro m
  induction m using Fin.induction with
  | zero => convert Eliminable.single (v := fun k => res (V := V) (U k)) 0; ext; simp
  | succ m ih =>
    obtain ⟨j, hj, hU⟩ := h m.succ (by simp)
    have hj' : j ∈ Set.Iic m.castSucc := Nat.lt_succ_iff.1 hj
    convert Eliminable.step (i := m.succ) (by simp) hj' ((ear_condition_iff U hj').2 ?_)
      (kerOn_res (V := V) U _ ▸ (permute_and_sup_ker_res _ _).1) ih using 1
    · ext k; simp [Fin.le_def, Nat.le_succ_iff, Fin.ext_iff, or_comm]
    · rintro p ⟨hp, hk⟩ hV
      obtain ⟨k, hk, hpk⟩ := Set.mem_iUnion₂.1 hk
      exact (hU p ⟨hp, hV⟩ ⟨k, Nat.lt_succ_iff.2 hk, hpk, hV⟩).1

end Cascade.Form.Glue.JoinInterface
