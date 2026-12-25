import CascadeMemory.FutureTests.Calculus.Saturation

/-!
# Pooling only the successes

A pool that records which bays were good in some reading, and whether there was a reading, but no failures, does not
preserve which bay is certainly good.  One reading with every bay good, and the same reading together with one in which
no bay is good, give the same record, and every retained fact is compatible with every bay being good
(`successes_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates

open FutureTests.Calculus (Same)

theorem successes_not_enough {I : Type*} (i : I) :
    let S : Set (Set (I → Bool)) := insert Set.univ (Set.range fun j => {x | x j = true})
    let good : Set (I → Bool) := {x | x i = true}
    let F : Set (I → Bool) := {fun _ => true}
    let G : Set (I → Bool) := {fun _ => true, fun _ => false}
    Same S F G ∧ F ⊆ good ∧ ¬ G ⊆ good ∧ ∀ T ∈ S, ¬ Disjoint T good := by
  intro S good F G
  have h : ∀ T ∈ S, (fun _ => true) ∈ T := by rintro _ (rfl | ⟨j, rfl⟩) <;> simp
  refine ⟨fun T hT => ⟨fun _ => ⟨_, .inl rfl, h T hT⟩, fun _ => ⟨_, rfl, h T hT⟩⟩, ?_, ?_,
    fun T hT hd => Set.disjoint_left.1 hd (h T hT) rfl⟩ <;> simp [F, G, good, Set.subset_def]

end Cascade.Records.PoolingCertificates
