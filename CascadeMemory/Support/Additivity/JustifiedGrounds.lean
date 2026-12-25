import CascadeMemory.Inquiry.Revision.DerivationLimits
import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# Exclusion over a base, and fault bounds on asserted entries

A base `B` of cases is absorbed by enlarging the conclusion by its complement (`entails_union_compl_iff`).  If the
justifications of an inquiry are sound on its base, a conclusion is established by the finitely many entries still
asserted, under a bound `k` on faulty producers, iff it survives the further withdrawal of all entries of any `k`
producers, with what was derived from them (`established_iff_fam_subset`).  Without soundness a derived entry can
exclude cases that no asserted entry excludes (`Inquiry.Revision.Justification.derivation_unsound_incomplete`).
-/

set_option autoImplicit false

namespace Cascade.Support.Additivity

open Inquiry.Revision
open Inquiry.Revision.Justification (JInquiry)

theorem entails_union_compl_iff {G M : Type} (c : G → Set M) (B C : Set M) (T : Finset G) :
    Entails c (C ∪ Bᶜ) T ↔ Excludes B (fun g m => m ∈ c g) id Cᶜ (T : Set G) := by
  simp only [Entails, Excludes, fam, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_coe, id, not_not]
  exact forall_congr' fun m => by tauto

theorem established_iff_fam_subset {M Tok U : Type} [DecidableEq U] {J : JInquiry M Tok}
    (hJ : ∀ t A, A ∈ J.just t → ∀ m ∈ J.base, (∀ s ∈ A, J.content s m) → J.content t m)
    (u : Tok → U) (C : Set M) (k : ℕ) (T : Finset Tok) :
    Established (fun t => {m | J.content t m}) u C k T (fun m _ => m ∈ J.base) ↔
      ∀ F : Finset U, F.card ≤ k → Justification.fam J {t | t ∈ T ∧ u t ∉ F} ⊆ C := by
  simp only [(Justification.derivation_preserves_families_iff J).2 hJ]
  exact ⟨fun h F hF m hm => h m F hm.1 ⟨hF, fun g hg hu => hm.2 g ⟨hg, hu⟩⟩,
    fun h _ F hB hA => h F hA.1 ⟨hB, fun g hg => hA.2 g hg.1 hg.2⟩⟩

end Cascade.Support.Additivity
