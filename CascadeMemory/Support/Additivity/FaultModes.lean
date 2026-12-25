import CascadeMemory.Support.Additivity.PossibleCases

/-!
# Restricted faults: liars, omissions and correlated units

`Admitted` leaves a faulty unit unconstrained.  A narrower reading of faults is a condition on the state, such as
`P v m` for each faulty unit `v`:

* a liar has only false present grounds, `P v m := ∀ g ∈ T, u g = v → m ∉ c g`;
* a unit that only omits reports has only true ones, `P v m := ∀ g ∈ T, u g = v → m ∈ c g`.

Correlation between units is a condition on the fault set alone, `F ∈ 𝓕` for a family `𝓕` closed under subsets.

Establishment under any faults is sufficient for establishment under restricted ones (`Established.of_imp`) and not
necessary (`liar_copy_establishes`).  For a condition that passes to smaller fault sets, establishment says that each
case outside `C` whose falsified units meet the condition falsifies more than `k` units
(`established_iff_lt_leastFaults`). Learning that `v` is faulty is withdrawing its grounds and spending one unit of
the bound, with the condition read at `insert v F` (`establishedGiven_cond_succ_iff`).  If faults are only omissions
the bound does not matter (`established_omission_iff`); if each present ground has its own producer, liars are as bad
as arbitrary faults (`established_liar_iff_of_injOn`).  The copy lemma `established_erase_copy` fails for liars
(`liar_copy_establishes`).
-/

set_option autoImplicit false

namespace Cascade.Support.Additivity

open Finset

variable {G M U : Type*} [DecidableEq U] {c : G → Set M} {u : G → U} {C : Set M} {k : ℕ} {T : Finset G}

theorem established_iff_lt_leastFaults {cond : M → Finset U → Prop}
    (h : ∀ m F F', F ⊆ F' → cond m F' → cond m F) :
    Established c u C k T cond ↔ ∀ m ∉ C, cond m (leastFaults c u T m) → k < #(leastFaults c u T m) := by
  rw [established_iff_subset]
  refine forall_congr' fun m => ?_
  rw [mem_possibleCases_iff h, ← not_le]
  tauto

theorem establishedGiven_cond_succ_iff (cond : M → Finset U → Prop) (v : U) :
    Established c u C (k + 1) T (fun m F => v ∈ F ∧ cond m F) ↔
      Established c u C k {g ∈ T | u g ≠ v} (fun m F => cond m (insert v F)) := by
  constructor
  · rintro h m F hF ⟨hk, hm⟩
    refine h m (insert v F) ⟨mem_insert_self _ _, hF⟩ ⟨(card_insert_le _ _).trans (by omega), fun g hg hn => ?_⟩
    rw [mem_insert, not_or] at hn
    exact hm g (mem_filter.2 ⟨hg, hn.1⟩) hn.2
  · rintro h m F ⟨hv, hF⟩ ⟨hk, hm⟩
    refine h m (F.erase v) (by simpa [insert_erase hv]) ⟨by rw [card_erase_of_mem hv]; omega, fun g hg hn => ?_⟩
    rw [mem_filter] at hg
    exact hm g hg.1 fun hu => hn (mem_erase.2 ⟨hg.2, hu⟩)

omit [DecidableEq U] in
theorem established_omission_iff :
    Established c u C k T (fun m F => ∀ v ∈ F, ∀ g ∈ T, u g = v → m ∈ c g) ↔ Entails c C T := by
  constructor
  · exact fun h m hm => h m ∅ (by simp) ⟨by simp, fun g hg _ => hm g hg⟩
  · exact fun h m F hF hA => h m fun g hg => by_cases (fun hu : u g ∈ F => hF _ hu g hg rfl) (hA.2 g hg)

theorem established_liar_iff_of_injOn (hu : Set.InjOn u T) :
    Established c u C k T (fun m F => ∀ v ∈ F, ∀ g ∈ T, u g = v → m ∉ c g) ↔ Established c u C k T := by
  rw [established_iff_lt_leastFaults fun m F F' h hF v hv => hF v (h hv),
    established_iff_lt_leastFaults fun _ _ _ _ _ => trivial]
  refine forall₂_congr fun m _ => imp_congr_left ⟨fun _ => trivial, fun _ v hv g hg e => ?_⟩
  obtain ⟨g', hg', hm, e'⟩ := mem_leastFaults.1 hv
  rwa [hu hg hg' (e.trans e'.symm)]

theorem liar_copy_establishes :
    let c : Fin 2 → Set (Fin 3) := ![{0}, {0, 1}]
    let liar (T : Finset (Fin 2)) (m : Fin 3) (F : Finset Unit) := ∀ v ∈ F, ∀ g ∈ T, () = v → m ∉ c g
    ¬ Established c (fun _ => ()) {1}ᶜ 1 univ ∧ Established c (fun _ => ()) {1}ᶜ 1 univ (liar univ) ∧
      ¬ Established c (fun _ => ()) {1}ᶜ 1 {0} (liar {0}) := by
  refine ⟨fun h => h 1 {()} trivial ⟨by simp, by simp⟩ rfl, ?_, fun h => h 1 {()} (by simp) ⟨by simp, by simp⟩ rfl⟩
  rintro m F hF ⟨-, hm⟩ rfl
  by_cases hu : () ∈ F
  · exact hF () hu 1 (mem_univ _) rfl (by simp)
  · simpa using hm 0 (mem_univ _) hu

end Cascade.Support.Additivity
