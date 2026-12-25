import CascadeMemory.Dynamics.Courses.AffectedRegion
import Mathlib.Data.Set.Subsingleton

/-!
# Coherence of a law given by constraints on overlapping blocks

A law is given by blocks `B i` of coordinates and constraints `C i`, each reading the next state only on its block; `d`
may follow `c` when `C i c d` for every `i`.  `Frozen D B i K` says that the constraint `K` of block `i` can follow any
change of the present state while the next state keeps its values at the unaffected coordinates of the block and at
those shared with other blocks.

If every constraint is frozen, the law is coherent (`coherent_of_frozen`).  The condition looks at one block at a time,
and among such conditions that also admit all constraints independent of the present state it is the weakest that
ensures coherence; it is enough that the condition admit the constraints that fix the values which another block shares
with block `i` (`frozen_of_criterion`).  A constraint is frozen exactly when it is coherent together with whatever
fixed constraints the other blocks have (`frozen_iff_forall_fixed`).  For a block without shared coordinates it is
coherence of the constraint itself (`frozen_iff_coherent`), and for a block with only shared ones it is independence of
the present state (`frozen_iff_of_subset_shared`).

A second criterion lets shared values follow the present state.  Constraints on a nonempty family of blocks of which
no three meet have a common solution when each has one, any two agree on what they share, and what a block shares
with one other block is independent of what it shares with the rest (`exists_forall_of_separators`).  The law is then
coherent if no constraint with an unaffected coordinate changes (`coherent_of_separators`).  Blocks may overlap in
cycles.  The examples in `Examples/BlockLaws.lean` concern the hypotheses.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses.BlockLaws
open AffectedRegion

variable {S V I : Type*}

/-- The coordinates that lie in two different blocks. -/
def shared (B : I → Set S) : Set S := {y | {i | y ∈ B i}.Nontrivial}

/-- The constraint reads the next state only on `U`. -/
def ReadsOnly (U : Set S) (K : (S → V) → (S → V) → Prop) : Prop :=
  ∀ c d e, Set.EqOn d e U → K c d → K c e

/-- After any change of the present state, the constraint `K` of block `i` has a solution with the old values at the
shared and at the unaffected coordinates of the block. -/
def Frozen (D : S → S → Prop) (B : I → Set S) (i : I) (K : (S → V) → (S → V) → Prop) : Prop :=
  ∀ c c' d, K c d → ∃ e, K c' e ∧ Set.EqOn e d (B i ∩ (shared B ∪ Unaffected D c c'))

/-- Within a block, values that are possible on what it shares with each other block separately are possible on all its
shared coordinates together. -/
def SeparatorsIndependent (B : I → Set S) (K : I → (S → V) → Prop) : Prop :=
  ∀ i σ, (∀ j, j ≠ i → ∃ e, K i e ∧ Set.EqOn e σ (B i ∩ B j)) → ∃ e, K i e ∧ Set.EqOn e σ (B i ∩ shared B)

variable {D : S → S → Prop} {B : I → Set S} {C : I → (S → V) → (S → V) → Prop}

theorem shared_eq_empty [Subsingleton I] (B : I → Set S) : shared B = ∅ :=
  Set.eq_empty_of_forall_notMem fun y (h : Set.Nontrivial {i | y ∈ B i}) =>
    let ⟨_, _, _, _, hne⟩ := h; hne (Subsingleton.elim _ _)

theorem exists_forall_of_eqOn {K : I → (S → V) → Prop} (hK : ∀ i d e, Set.EqOn d e (B i) → K i d → K i e)
    {Z : Set S} (hZ : shared B ⊆ Z) (σ : S → V) (h : ∀ i, ∃ e, K i e ∧ Set.EqOn e σ (B i ∩ Z)) :
    ∃ d, (∀ i, K i d) ∧ Set.EqOn d σ Z := by
  classical
  choose e he hs using h
  refine ⟨fun y => if y ∈ Z then σ y else if h : ∃ i, y ∈ B i then e h.choose y else σ y, fun i => ?_,
    fun y hy => if_pos hy⟩
  refine hK i (e i) _ (fun y hy => ?_) (he i)
  by_cases hz : y ∈ Z
  · simpa only [if_pos hz] using hs i ⟨hy, hz⟩
  · have hex : ∃ i, y ∈ B i := ⟨i, hy⟩
    have : hex.choose = i := by_contra fun hne => hz (hZ ⟨_, hex.choose_spec, i, hy, hne⟩)
    simp only [if_neg hz, dif_pos hex, this]

/-! ## Frozen constraints -/

theorem coherent_of_frozen (hC : ∀ i, ReadsOnly (B i) (C i)) (h : ∀ i, Frozen D B i (C i)) :
    Coherent D fun c d => ∀ i, C i c d := by
  intro c c' d hd
  obtain ⟨d', hd', hs⟩ := exists_forall_of_eqOn (K := fun i => C i c') (fun i => hC i c')
    (Z := shared B ∪ Unaffected D c c') Set.subset_union_left d fun i => h i c c' d (hd i)
  exact ⟨d', hd', fun y hy => hs (.inr hy)⟩

theorem frozen_of_unchanged {i : I} {K : (S → V) → (S → V) → Prop}
    (hL : ∀ c c', (B i ∩ Unaffected D c c').Nonempty → K c = K c')
    (hI : ∀ c c' d, K c d → ∃ e, K c' e ∧ Set.EqOn e d (B i ∩ shared B)) : Frozen D B i K := by
  intro c c' d hd
  by_cases hu : (B i ∩ Unaffected D c c').Nonempty
  · exact ⟨d, hL c c' hu ▸ hd, fun _ _ => rfl⟩
  · obtain ⟨e, he, hs⟩ := hI c c' d hd
    exact ⟨e, he, fun y hy => hy.2.elim (fun h => hs ⟨hy.1, h⟩) fun h => (hu ⟨y, hy.1, h⟩).elim⟩

theorem frozen_of_fixed (B : I → Set S) (i : I) {K : (S → V) → (S → V) → Prop} (h : ∀ c c', K c = K c') :
    Frozen D B i K := fun c c' d hd => ⟨d, h c c' ▸ hd, fun _ _ => rfl⟩

theorem frozen_iff_pinned {i : I} {K : (S → V) → (S → V) → Prop} (hK : ReadsOnly (B i) K) :
    Frozen D B i K ↔ ∀ d, Coherent D fun c e => K c e ∧ Set.EqOn e d (B i ∩ shared B) := by
  classical
  constructor
  · rintro h d c c' e ⟨he, hed⟩
    obtain ⟨e', he', hs⟩ := h c c' e he
    refine ⟨(B i).piecewise e' e,
      ⟨hK c' e' _ (fun y hy => ((B i).piecewise_eq_of_mem _ _ hy).symm) he', fun y hy => ?_⟩, fun y hy => ?_⟩
    · rw [(B i).piecewise_eq_of_mem _ _ hy.1, hs ⟨hy.1, .inl hy.2⟩, hed hy]
    · by_cases hi : y ∈ B i
      · rw [(B i).piecewise_eq_of_mem _ _ hi, hs ⟨hi, .inr hy⟩]
      · rw [(B i).piecewise_eq_of_notMem _ _ hi]
  · intro h c c' d hd
    obtain ⟨e, ⟨he, hs⟩, hu⟩ := h d c c' d ⟨hd, fun _ _ => rfl⟩
    exact ⟨e, he, fun y hy => hy.2.elim (fun h => hs ⟨hy.1, h⟩) (hu y)⟩

theorem frozen_of_criterion {i : I} {K : (S → V) → (S → V) → Prop} (hK : ReadsOnly (B i) K)
    (Φ : I → ((S → V) → (S → V) → Prop) → Prop) (hΦ : ∀ j ≠ i, ∀ d, Φ j fun _ e => Set.EqOn e d (B j ∩ B i))
    (h : ∀ C : I → (S → V) → (S → V) → Prop, (∀ j, ReadsOnly (B j) (C j)) → (∀ j, Φ j (C j)) →
      Coherent D fun c d => ∀ j, C j c d) (hi : Φ i K) : Frozen D B i K := by
  classical
  refine (frozen_iff_pinned hK).2 fun d => ?_
  let C : I → (S → V) → (S → V) → Prop := fun j => if j = i then K else fun _ e => Set.EqOn e d (B j ∩ B i)
  have key : (fun c e => ∀ j, C j c e) = fun c e => K c e ∧ Set.EqOn e d (B i ∩ shared B) := by
    funext c e
    refine propext ⟨fun h => ⟨by simpa [C] using h i, fun y hy => ?_⟩, fun h j => ?_⟩
    · obtain ⟨j, hj, hji⟩ := Set.Nontrivial.exists_ne hy.2 i
      have := h j
      simp only [C, if_neg hji] at this
      exact this ⟨hj, hy.1⟩
    · by_cases hj : j = i
      · subst hj; simpa [C] using h.1
      · simp only [C, if_neg hj]
        exact fun y hy => h.2 ⟨hy.2, j, hy.1, i, hy.2, hj⟩
  rw [← key]
  refine h C (fun j => ?_) fun j => ?_ <;> by_cases hj : j = i
  · subst hj; simpa [C] using hK
  · simp only [C, if_neg hj]
    exact fun _ e e' he h y hy => (he hy.1).symm.trans (h hy)
  · subst hj; simpa [C] using hi
  · simpa only [C, if_neg hj] using hΦ j hj d

theorem frozen_iff_forall_fixed {i : I} {K : (S → V) → (S → V) → Prop} (hK : ReadsOnly (B i) K) :
    Frozen D B i K ↔ ∀ C : I → (S → V) → (S → V) → Prop, C i = K → (∀ j, ReadsOnly (B j) (C j)) →
      (∀ j ≠ i, ∀ c c', C j c = C j c') → Coherent D fun c d => ∀ j, C j c d := by
  constructor
  · rintro h C rfl hC hf
    refine coherent_of_frozen hC fun j => ?_
    by_cases hj : j = i
    · exact hj ▸ h
    · exact frozen_of_fixed B j (hf j hj)
  · intro h
    refine frozen_of_criterion hK (fun j L => (j = i → L = K) ∧ (j ≠ i → ∀ c c', L c = L c'))
      (fun j hj d => ⟨fun e => (hj e).elim, fun _ _ _ => rfl⟩)
      (fun C hC hΦ => h C ((hΦ i).1 rfl) hC fun j => (hΦ j).2) ⟨fun _ => rfl, fun e => (e rfl).elim⟩

theorem frozen_iff_coherent {i : I} {K : (S → V) → (S → V) → Prop} (hK : ReadsOnly (B i) K)
    (hi : Disjoint (B i) (shared B)) : Frozen D B i K ↔ Coherent D K := by
  have : B i ∩ shared B = ∅ := hi.inter_eq
  simp only [frozen_iff_pinned hK, this, Set.eqOn_empty, and_true]
  exact ⟨fun h c => h c c, fun h _ => h⟩

theorem frozen_iff_of_subset_shared {i : I} {K : (S → V) → (S → V) → Prop} (hK : ReadsOnly (B i) K)
    (hi : B i ⊆ shared B) : Frozen D B i K ↔ ∀ c c', K c = K c' := by
  refine ⟨fun h => ?_, frozen_of_fixed B i⟩
  have key (c c' d) (hd : K c d) : K c' d :=
    let ⟨e, he, hs⟩ := h c c' d hd; hK c' e d (fun _ hy => hs ⟨hy, .inl (hi hy)⟩) he
  exact fun c c' => funext fun d => propext ⟨key c c' d, key c' c d⟩

/-! ## Shared values that follow the present state -/

theorem exists_forall_of_separators [Nonempty I] {K : I → (S → V) → Prop}
    (hK : ∀ i d e, Set.EqOn d e (B i) → K i d → K i e)
    (h2 : ∀ y i j k, y ∈ B i → y ∈ B j → y ∈ B k → i = j ∨ i = k ∨ j = k)
    (hP : ∀ i j d, i ≠ j → K i d → ∃ e, K j e ∧ Set.EqOn e d (B i ∩ B j))
    (hS : SeparatorsIndependent B K) (hne : ∀ i, ∃ d, K i d) : ∃ d, ∀ i, K i d := by
  classical
  choose e he using hne
  let p (y : S) : I := Classical.epsilon (y ∈ B ·)
  let σ (y : S) : V := e (p y) y
  suffices h : ∀ i j, j ≠ i → ∃ e, K i e ∧ Set.EqOn e σ (B i ∩ B j) from
    (exists_forall_of_eqOn hK subset_rfl σ fun i => hS i σ (h i)).imp fun _ h => h.1
  intro i j hji
  by_cases hex : ∃ y₀, y₀ ∈ B i ∩ B j
  · obtain ⟨y₀, hi, hj⟩ := hex
    have side {y} (hy : y ∈ B i ∩ B j) : (y ∈ B ·) = fun k => k = i ∨ k = j := by
      refine funext fun k => propext ⟨fun hk => ?_, ?_⟩
      · rcases h2 y i j k hy.1 hy.2 hk with h | h | h
        exacts [(hji h.symm).elim, .inl h.symm, .inr h.symm]
      · rintro (rfl | rfl)
        exacts [hy.1, hy.2]
    have hp {y} (hy : y ∈ B i ∩ B j) : p y = p y₀ := by simp only [p, side hy, side ⟨hi, hj⟩]
    have hk : p y₀ = i ∨ p y₀ = j := by
      have : y₀ ∈ B (p y₀) := Classical.epsilon_spec (p := (y₀ ∈ B ·)) ⟨i, hi⟩
      simpa only [side ⟨hi, hj⟩] using (congrFun (side ⟨hi, hj⟩) (p y₀)).mp this
    rcases hk with hk | hk
    · exact ⟨e i, he i, fun y hy => by simp only [σ, hp hy, hk]⟩
    · obtain ⟨e', he', hs⟩ := hP j i (e j) hji (he j)
      exact ⟨e', he', fun y hy => by simp only [σ, hp hy, hk, hs hy.symm]⟩
  · exact ⟨e i, he i, fun y hy => (hex ⟨y, hy⟩).elim⟩

theorem coherent_of_separators (hC : ∀ i, ReadsOnly (B i) (C i))
    (hL : ∀ i c c', (B i ∩ Unaffected D c c').Nonempty → C i c = C i c')
    (h2 : ∀ y i j k, y ∈ B i → y ∈ B j → y ∈ B k → i = j ∨ i = k ∨ j = k)
    (hP : ∀ c i j d, i ≠ j → C i c d → ∃ e, C j c e ∧ Set.EqOn e d (B i ∩ B j))
    (hS : ∀ c, SeparatorsIndependent B (C · c)) (hne : ∀ i, Relator.LeftTotal (C i)) :
    Coherent D fun c d => ∀ i, C i c d := by
  classical
  intro c c' d hd
  obtain hI | hI := isEmpty_or_nonempty I
  · exact ⟨d, fun i => hI.elim i, fun _ _ => rfl⟩
  obtain ⟨d₀, hd₀⟩ := exists_forall_of_separators (fun i => hC i c') h2 (hP c') (hS c') fun i => hne i c'
  let T (i : I) : Prop := (B i ∩ Unaffected D c c').Nonempty
  have hT {i} (h : T i) : C i c' d := hL i c c' h ▸ hd i
  let σ (y : S) : V := if y ∈ Unaffected D c c' ∨ ∃ i, T i ∧ y ∈ B i then d y else d₀ y
  suffices h : ∀ i, ∃ e, C i c' e ∧ Set.EqOn e σ (B i ∩ (shared B ∪ Unaffected D c c')) by
    obtain ⟨d', hd', hs⟩ := exists_forall_of_eqOn (K := (C · c')) (fun i => hC i c') Set.subset_union_left σ h
    exact ⟨d', hd', fun y hy => (hs (.inr hy)).trans (if_pos (.inl hy))⟩
  intro i
  by_cases hi : T i
  · exact ⟨d, hT hi, fun y hy => (if_pos (.inr ⟨i, hi, hy.1⟩)).symm⟩
  · suffices h : ∀ j, j ≠ i → ∃ e, C i c' e ∧ Set.EqOn e σ (B i ∩ B j) by
      obtain ⟨e, he, hs⟩ := hS c' i σ h
      exact ⟨e, he, fun y hy => hy.2.elim (fun h => hs ⟨hy.1, h⟩) fun h => (hi ⟨y, hy.1, h⟩).elim⟩
    intro j hji
    by_cases hj : T j
    · obtain ⟨e, he, hs⟩ := hP c' j i d hji (hT hj)
      exact ⟨e, he, fun y hy => (hs hy.symm).trans (if_pos (.inr ⟨j, hj, hy.2⟩)).symm⟩
    · refine ⟨d₀, hd₀ i, fun y hy => (if_neg ?_).symm⟩
      rintro (h | ⟨k, hk, hky⟩)
      · exact hi ⟨y, hy.1, h⟩
      · rcases h2 y i j k hy.1 hy.2 hky with h | h | h
        exacts [hji h.symm, hi (h ▸ hk), hj (h ▸ hk)]

end Cascade.Dynamics.Courses.BlockLaws
