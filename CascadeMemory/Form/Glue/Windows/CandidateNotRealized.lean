import CascadeMemory.Form.Glue.Windows.AcyclicWindows

/-!
# A candidate that is not empty and does not realize

The canonical candidate realizes a compatible family only if every local condition comes from it.  On the triangle it
can be a single assignment that shows none of the other local conditions: with values `none`, `some false`,
`some true`, each window allows the two unequal pairs of bits and `none, none` (`starred_triangle`).  On the four
triples from four constituents, asking for exactly one `true` in each triple is compatible and leaves no candidate
(`one_in_each_triple`), while any choice of parities is compatible and leaves exactly one candidate, too few for the
four conditions on each triple (`parity_of_triples`).  For any finitely many windows with no running-intersection
order some compatible family over two values is not realized (`AcyclicWindows.glue_univ_iff`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Form.Glue.Windows.CandidateNotRealized

open Cascade.Answer JoinDependency
open Agreement.Rejoining.Factorization (pairwiseCompatible_of_agree realized_univ_iff_exactlyRealized)

variable {n : ℕ} {A : Type}

/-- The windows that leave out one constituent. -/
def U (i : Fin n) : Set (Fin n) := {p | p ≠ i}

/-- The local conditions shown by the assignments in `D i`. -/
def shown (D : Fin n → (Fin n → A) → Prop) (i : Fin n) : Set (U i → A) :=
  {x | ∃ g, D i g ∧ res (V := fun _ => A) (U i) g = x}

theorem compatible_shown {D : Fin n → (Fin n → A) → Prop}
    (h : ∀ i j g, D i g → ∃ g', D j g' ∧ ∀ p, p ≠ i → p ≠ j → g' p = g p) :
    PairwiseCompatible (V := fun _ => A) U (shown D) := pairwiseCompatible_of_agree fun i j => by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨g', hg', h⟩ := h i j g hg
  exact ⟨_, ⟨g', hg', rfl⟩, h⟩

theorem canon_shown {D : Fin n → (Fin n → A) → Prop} (hD : ∀ i g g', (∀ p, p ≠ i → g p = g' p) → D i g → D i g') :
    canon (V := fun _ => A) Set.univ U (shown D) = {g | ∀ i, D i g} := by
  ext g
  refine ⟨fun h i => ?_, fun h => ⟨trivial, fun i => ⟨g, h i, rfl⟩⟩⟩
  obtain ⟨g', hg', h⟩ := h.2 i
  exact hD i g' g (fun p hp => congrFun h ⟨p, hp⟩) hg'

theorem not_realized {D : Fin n → (Fin n → A) → Prop} (hD : ∀ i g g', (∀ p, p ≠ i → g p = g' p) → D i g → D i g')
    {i : Fin n} {g : Fin n → A} (hg : D i g) (h : ∀ w, (∀ j, D j w) → ∃ p, p ≠ i ∧ w p ≠ g p) :
    ¬ ∃ G, Realized (V := fun _ => A) Set.univ U (shown D) G := fun hG => by
  obtain ⟨w, hw, hwg⟩ := realized_univ_iff_exactlyRealized.1 hG i _ ⟨g, hg, rfl⟩
  obtain ⟨p, hp, hne⟩ := h w ((canon_shown hD).subset ⟨trivial, hw⟩)
  exact hne (congrFun hwg ⟨p, hp⟩)

theorem starred_triangle :
    let e := shown fun (i : Fin 3) (g : Fin 3 → Option Bool) => ∀ p q, p ≠ i → q ≠ i → p ≠ q → g p = (g q).map not
    PairwiseCompatible (V := fun _ => Option Bool) U e ∧
      canon (V := fun _ => Option Bool) Set.univ U e = {fun _ => none} ∧
      ¬ ∃ G, Realized (V := fun _ => Option Bool) Set.univ U e G := by
  have only : ∀ g : Fin 3 → Option Bool,
      (∀ i p q, p ≠ i → q ≠ i → p ≠ q → g p = (g q).map not) ↔ g = fun _ => none := by decide +kernel
  have hD : ∀ (i : Fin 3) (g g' : Fin 3 → Option Bool), (∀ p, p ≠ i → g p = g' p) →
      (∀ p q, p ≠ i → q ≠ i → p ≠ q → g p = (g q).map not) → ∀ p q, p ≠ i → q ≠ i → p ≠ q → g' p = (g' q).map not :=
    fun i g g' h hg p q hp hq hpq => by rw [← h p hp, ← h q hq, hg p q hp hq hpq]
  refine ⟨compatible_shown (by decide +kernel), (canon_shown hD).trans (Set.ext only),
    not_realized hD (i := 0) (g := ![none, some false, some true]) (by decide) fun w hw => ⟨1, by decide, ?_⟩⟩
  simp [(only w).1 hw]

theorem one_in_each_triple :
    let e := shown fun (i : Fin 4) (g : Fin 4 → Bool) => ∃ p, p ≠ i ∧ ∀ q, q ≠ i → g q = decide (q = p)
    PairwiseCompatible (V := fun _ => Bool) U e ∧ canon (V := fun _ => Bool) Set.univ U e = ∅ ∧
      ¬ ∃ G, Realized (V := fun _ => Bool) Set.univ U e G := by
  have none : ∀ g : Fin 4 → Bool, ¬ ∀ i, ∃ p, p ≠ i ∧ ∀ q, q ≠ i → g q = decide (q = p) := by decide +kernel
  have hD : ∀ (i : Fin 4) (g g' : Fin 4 → Bool), (∀ p, p ≠ i → g p = g' p) →
      (∃ p, p ≠ i ∧ ∀ q, q ≠ i → g q = decide (q = p)) → ∃ p, p ≠ i ∧ ∀ q, q ≠ i → g' q = decide (q = p) :=
    fun i g g' h hg => hg.imp fun p hp => ⟨hp.1, fun q hq => (h q hq).symm.trans (hp.2 q hq)⟩
  exact ⟨compatible_shown (by decide +kernel), (canon_shown hD).trans (Set.eq_empty_of_forall_notMem none),
    not_realized hD (i := 0) (g := ![false, true, false, false]) (by decide) fun w hw => (none w hw).elim⟩

theorem parity_of_triples (b : Fin 4 → ZMod 2) :
    let e := shown fun (i : Fin 4) (g : Fin 4 → ZMod 2) => ∑ p with p ≠ i, g p = b i
    PairwiseCompatible (V := fun _ => ZMod 2) U e ∧
      canon (V := fun _ => ZMod 2) Set.univ U e = {fun p => ∑ i with i ≠ p, b i} ∧
      ¬ ∃ G, Realized (V := fun _ => ZMod 2) Set.univ U e G := by
  have only : ∀ b g : Fin 4 → ZMod 2, (∀ i, ∑ p with p ≠ i, g p = b i) ↔ g = fun p => ∑ i with i ≠ p, b i := by
    decide +kernel
  have hc : ∀ (b : Fin 4 → ZMod 2) i j (g : Fin 4 → ZMod 2), ∑ p with p ≠ i, g p = b i →
      ∃ g' : Fin 4 → ZMod 2, ∑ p with p ≠ j, g' p = b j ∧ ∀ p, p ≠ i → p ≠ j → g' p = g p := by decide +kernel
  have hD : ∀ (i : Fin 4) (g g' : Fin 4 → ZMod 2), (∀ p, p ≠ i → g p = g' p) →
      ∑ p with p ≠ i, g p = b i → ∑ p with p ≠ i, g' p = b i :=
    fun i g g' h hg => (Finset.sum_congr rfl fun p hp => (h p (by simpa using hp)).symm).trans hg
  obtain ⟨g, hg, hne⟩ : ∃ g : Fin 4 → ZMod 2, ∑ p with p ≠ 0, g p = b 0 ∧ g 1 ≠ ∑ i with i ≠ 1, b i := by
    revert b; decide +kernel
  refine ⟨compatible_shown (hc b), (canon_shown hD).trans (Set.ext (only b)),
    not_realized hD hg fun w hw => ⟨1, by decide, ?_⟩⟩
  rw [(only b w).1 hw]
  exact hne.symm

end Cascade.Form.Glue.Windows.CandidateNotRealized
