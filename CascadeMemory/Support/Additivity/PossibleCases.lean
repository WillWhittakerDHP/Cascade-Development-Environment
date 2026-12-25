import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# The possible cases under a fault bound

Establishment of `C` says that every possible case lies in `C` (`established_iff_subset`), so it holds for every `C`
when no case is possible.  `Field.Determined` needs a possible case: it is establishment of `C` without establishment
of `∅` (`determined_iff`).  Adding a ground can lose it (`added_ground_loses_determined`).

For a condition that passes to smaller fault sets, a case is graded by the units it falsifies.  The grade composes by
union when grounds are added (`leastFaults_union`), and a case is possible iff its grade meets the condition and the
bound (`mem_possibleCases_iff`).  Raising the bound, withdrawing grounds and weakening the condition drop no case
(`possibleCases_mono`), so they never settle an open question (`never_settles`).

If the bound counts only faulty units with present grounds, learning that a unit without present grounds is faulty
changes nothing (`established_iff_count_present`).
-/

set_option autoImplicit false

namespace Cascade.Support.Additivity

open Finset Cascade.Answer

section
variable {G M U : Type*} {c : G → Set M} {u : G → U} {C : Set M} {k k' : ℕ} {T T' : Finset G}
  {cond cond' : M → Finset U → Prop}

/-- The cases that some set of at most `k` faulty units makes compatible with the present grounds and the condition. -/
def possibleCases (c : G → Set M) (u : G → U) (k : ℕ) (T : Finset G) (cond : M → Finset U → Prop := fun _ _ => True) :
    Set M := {m | ∃ F, cond m F ∧ Admitted c u k T m F}

theorem established_iff_subset : Established c u C k T cond ↔ possibleCases c u k T cond ⊆ C :=
  ⟨fun h m ⟨F, hc, hA⟩ => h m F hc hA, fun h _ F hc hA => h ⟨F, hc, hA⟩⟩

theorem possibleCases_mono (hk : k ≤ k') (hT : T' ⊆ T) (hc : ∀ m F, cond m F → cond' m F) :
    possibleCases c u k T cond ⊆ possibleCases c u k' T' cond' :=
  fun m ⟨F, h, hF, hm⟩ => ⟨F, hc m F h, hF.trans hk, fun g hg => hm g (hT hg)⟩

theorem Established.of_imp (h : Established c u C k T cond) (hc : ∀ m F, cond' m F → cond m F) :
    Established c u C k T cond' :=
  established_iff_subset.2 ((possibleCases_mono le_rfl subset_rfl hc).trans (established_iff_subset.1 h))

variable [DecidableEq U]

open Classical in
/-- The units with a present ground that is false at `m`: the least set of faults that admits `m`. -/
noncomputable def leastFaults (c : G → Set M) (u : G → U) (T : Finset G) (m : M) : Finset U :=
  {g ∈ T | m ∉ c g}.image u

theorem mem_leastFaults {m : M} {v : U} : v ∈ leastFaults c u T m ↔ ∃ g ∈ T, m ∉ c g ∧ u g = v := by
  simp [leastFaults, and_assoc]

theorem leastFaults_subset_iff {m : M} {F : Finset U} :
    leastFaults c u T m ⊆ F ↔ ∀ g ∈ T, u g ∉ F → m ∈ c g := by
  simp only [subset_iff, mem_leastFaults]
  exact ⟨fun h g hg hn => by_contra fun hm => hn (h ⟨g, hg, hm, rfl⟩),
    fun h _ ⟨g, hg, hm, e⟩ => by_contra fun hn => hm (h g hg (e ▸ hn))⟩

theorem leastFaults_union [DecidableEq G] (m : M) :
    leastFaults c u (T ∪ T') m = leastFaults c u T m ∪ leastFaults c u T' m := by
  ext v; simp only [mem_union, mem_leastFaults, or_and_right, exists_or]

theorem mem_possibleCases_iff (h : ∀ m F F', F ⊆ F' → cond m F' → cond m F) {m : M} :
    m ∈ possibleCases c u k T cond ↔ cond m (leastFaults c u T m) ∧ #(leastFaults c u T m) ≤ k := by
  constructor
  · rintro ⟨F, hc, hF, hm⟩
    have := leastFaults_subset_iff.2 hm
    exact ⟨h m _ F this hc, (card_le_card this).trans hF⟩
  · exact fun ⟨hc, hk⟩ => ⟨_, hc, hk, leastFaults_subset_iff.1 subset_rfl⟩

theorem established_iff_count_present {v : U} (hv : v ∉ T.image u) :
    Established c u C k T ↔ ∀ m F, v ∈ F → #(F ∩ T.image u) ≤ k → (∀ g ∈ T, u g ∉ F → m ∈ c g) → m ∈ C := by
  constructor
  · exact fun h m F _ hF hm => h m _ trivial ⟨hF, fun g hg hn =>
      hm g hg fun hu => hn (mem_inter.2 ⟨hu, mem_image_of_mem u hg⟩)⟩
  · rintro h m F - ⟨hF, hm⟩
    refine h m (insert v F) (mem_insert_self _ _) ?_ fun g hg hn => hm g hg fun hu => hn (mem_insert_of_mem hu)
    rw [insert_inter_of_notMem hv]
    exact (card_le_card inter_subset_left).trans hF

end

section Determined
variable {G M U : Type} {c : G → Set M} {u : G → U} {C : Set M} {k : ℕ} {T : Finset G}

theorem never_settles {k' : ℕ} {T' : Finset G} {cond cond' : M → Finset U → Prop} (hk : k ≤ k') (hT : T' ⊆ T)
    (hc : ∀ m F, cond m F → cond' m F) {A : Type} {q : M → A} {a : A}
    (h : Field.Underdetermined (possibleCases c u k T cond) q) :
    ¬ Field.Determined (possibleCases c u k' T' cond') q a := by
  obtain ⟨m, hm, m', hm', hne⟩ := h
  have hs := possibleCases_mono (c := c) (u := u) hk hT hc
  exact fun hd => hne ((hd.2 m (hs hm)).trans (hd.2 m' (hs hm')).symm)

theorem determined_iff {cond : M → Finset U → Prop} :
    Field.Determined (possibleCases c u k T cond) (· ∈ C) True ↔
      Established c u C k T cond ∧ ¬ Established c u ∅ k T cond := by
  simp [Field.Determined, established_iff_subset, Set.subset_def, Set.Nonempty, and_comm]

theorem reserve_of_determined [DecidableEq U] [DecidableEq G] {b : G}
    (h : Field.Determined (possibleCases c u k T) (· ∈ C) True)
    (hb : ¬ Field.Determined (possibleCases c u k (T.erase b)) (· ∈ C) True) : Reserve c C b T := by
  rw [determined_iff] at h hb
  exact FaultAdditive.reserve c u C ⟨k, h.1, fun h' => hb ⟨h', fun h0 =>
    h.2 (established_of_subset c u ∅ (erase_subset _ _) h0)⟩⟩

theorem added_ground_loses_determined :
    Field.Determined (possibleCases (fun b : Bool => {b}) id 0 {true}) (· ∈ ({true} : Set Bool)) True ∧
      possibleCases (fun b : Bool => ({b} : Set Bool)) id 0 univ = ∅ := by
  constructor
  · simp [Field.Determined, possibleCases, Admitted, Set.Nonempty]
  · ext m; simp [possibleCases, Admitted]

end Determined

end Cascade.Support.Additivity
