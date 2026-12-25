import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# Errors in the producer map, and which placements of faults are refuted

* Establishment under a map that counts several producers as one holds also when they are counted apart
  (`established_of_comp`); the converse fails, by `triple_injective_established` and `triple_shared_not_established`.
  Each present ground assigned to a wrong unit costs at most one unit of the bound (`established_of_misassigned`).
* When one fault already defeats the conclusion, a ground raises fault resistance iff it is needed now
  (`faultAdditive_iff_presentAdditive`).
* The present grounds of a set of units are jointly inconsistent iff every placement of the faults outside that set is
  refuted (`inconsistent_iff_placements_refuted`).
  When instruments report one yes/no value and exactly the faulty ones report it wrongly, the reports for one value and
  a placement of faults are those for the other value and the complementary placement (`mirrored_placement`).
-/

set_option autoImplicit false

namespace Cascade.Support.Additivity

open Finset

variable {G M U V : Type*} [DecidableEq U] {c : G → Set M} {u : G → U} {C : Set M} {k : ℕ} {T : Finset G}

omit [DecidableEq U] in
theorem established_of_comp [DecidableEq V] {π : U → V} (h : Established c (π ∘ u) C k T) : Established c u C k T :=
  fun m F _ ⟨hF, hm⟩ => h m (F.image π) trivial
    ⟨card_image_le.trans hF, fun g hg hn => hm g hg fun hu => hn (mem_image_of_mem π hu)⟩

theorem established_of_misassigned {u' : G → U} (h : Established c u C (k + #{g ∈ T | u g ≠ u' g}) T) :
    Established c u' C k T := by
  rintro m F - ⟨hF, hm⟩
  refine h m (F ∪ {g ∈ T | u g ≠ u' g}.image u) trivial
    ⟨(card_union_le _ _).trans (add_le_add hF card_image_le), fun g hg hn => hm g hg fun hu => hn ?_⟩
  by_cases e : u g = u' g
  · exact mem_union_left _ (e ▸ hu)
  · exact mem_union_right _ (mem_image_of_mem u (mem_filter.2 ⟨hg, e⟩))

theorem faultAdditive_iff_presentAdditive [DecidableEq G] (h : ¬ Established c u C 1 T) {b : G} :
    FaultAdditive c u C b T ↔ PresentAdditive c C b T := by
  refine ⟨?_, fun hp => hp.faultAdditive c u C⟩
  rintro ⟨_ | k, hk, hk'⟩
  · rw [established_zero_iff] at hk hk'
    exact ⟨hk, hk'⟩
  · exact (h fun m F _ hA => hk m F trivial ⟨hA.1.trans (by omega), hA.2⟩).elim

theorem inconsistent_iff_placements_refuted (W : Finset U) :
    (∀ m, ¬ ∀ g ∈ T, u g ∈ W → m ∈ c g) ↔ ∀ F, Disjoint F W → ∀ m, ¬ ∀ g ∈ T, u g ∉ F → m ∈ c g := by
  constructor
  · exact fun h F hF m hm => h m fun g hg hW => hm g hg fun hu => disjoint_left.1 hF hu hW
  · exact fun h m hm => h (T.image u \ W) sdiff_disjoint m fun g hg hn =>
      hm g hg (by_contra fun hW => hn (mem_sdiff.2 ⟨mem_image_of_mem u hg, hW⟩))

theorem mirrored_placement {κ : Type*} (t : κ → Bool) (F : Set κ) (x : Bool) :
    (∀ i, t i = x ↔ i ∉ F) ↔ ∀ i, t i = !x ↔ i ∉ Fᶜ :=
  forall_congr' fun i => by cases t i <;> cases x <;> simp

end Cascade.Support.Additivity
