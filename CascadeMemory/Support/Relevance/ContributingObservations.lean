import CascadeMemory.Family.Expansion.Limits
import CascadeMemory.Support.Relevance.DirectPaths
import CascadeMemory.Support.Relevance.Instances

/-!
# Contributing progress is weaker than relevance

A coordinate in some minimal determining set settles a block of an unsettled cell once the rest of that set is known,
and so contributes at every grade of progress there (`Family.Expansion.Limits.completion_all`).  The converse fails:
a coordinate can settle the question for one of its values, with nothing else known, and lie in no minimal determining
set.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

open Family.Expansion.Limits

theorem progress_of_pRelevant {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ} {i : ι} (h : PRelevant D f i) :
    ∃ J : Set ι, G1' D (fun x (j : J) => x j) (fun x => x i) f := by
  obtain ⟨S, hS, hi⟩ := (pRelevant_iff_minDet i).1 h
  refine ⟨S \ {i}, (completion_all (fun hr => hS.2 _ (Set.sdiff_singleton_ssubset.2 hi)
    ((Instances.determines_iff_resolves ..).2 hr)) fun x hx y hy he => hS.1 x hx y hy fun j hj => ?_).1⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  by_cases hji : j = i
  · exact hji ▸ h2
  · exact congrFun h1 ⟨j, hj, hji⟩

theorem Limits.progress_not_relevant :
    G1' DD (fun _ => ()) (fun x => x 1) Examples.CorrelatedFamily.ff ∧
      ¬ PRelevant DD Examples.CorrelatedFamily.ff 1 := by
  refine ⟨⟨(), false, ⟨false, ![false, false], ⟨⟨by simp [DD], rfl⟩, rfl⟩, rfl⟩, ?_, fun h => ?_⟩,
    fun h => not_flip1 ((directlyJoined.pRelevant_iff_flip _ 1).1 h)⟩
  · have key : ∀ x, x ∈ Blk DD (fun _ => ()) (fun x : Fin 2 → Bool => x 1) () false → x 0 = false := by
      rintro x ⟨⟨hx, -⟩, h1⟩
      exact Bool.eq_false_iff.2 fun h0 => by simp [hx h0] at h1
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (key x hx).trans (key y hy).symm
  · exact absurd (h ⟨![false, true], ⟨by simp [DD], rfl⟩, rfl⟩ ⟨![true, true], ⟨by simp [DD], rfl⟩, rfl⟩)
      (by decide)

end Cascade.Support.Relevance
