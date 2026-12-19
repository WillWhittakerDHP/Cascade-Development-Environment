import Research.A005.CountConnect.Abstract
import Cascade.DescriptionCount
import Cascade.DescriptionCount.Examples

/-!
# A005: count sets through realizable satisfaction vectors (Cascade part)

Commission A005, formalizer-1.

* `satVec I φ W`: description `x < nDesc` ↦ whether `φ` holds of `x` in `W` (the same Boolean
  `countOf` counts).
* `realizable I φ`: the satisfaction vectors of admissible worlds.
* `possibleCount_iff_mem_image`: for every input and formula, the possible counts are the count
  image of the realizable set (no hypotheses).
* `possibleCount_ordConnected_of_flipConnected`: flip-connected realizable set ⇒ gap-free count set.
* `realizable_mixClosed_of_free`: on a free family (acyclic organization, unary formula) the
  realizable set is mix-closed, hence flip-connected; `possibleCount_ordConnected_of_free` recovers
  the gap-free part of `possibleCount_interval` without `choice_count_interval` and without the
  global guard.
* `Coupled.realizable_coupled`: for `Icoupled`/`inGas` the realizable set is exactly `{00, 11}`;
  `Coupled.coupled_not_flipConnected`: it is not flip-connected.
-/

namespace A005.CountConnect.Inst

open _root_.Cascade _root_.Cascade.Answer _root_.Cascade.DescriptionCount
open A005.CountConnect

/-- The satisfaction vector of a world: declared description `x` ↦ `φ` holds of it. -/
noncomputable def satVec (I : Input) (φ : Fml) (W : World) : Fin I.nDesc → Bool :=
  fun x => @decide (fsem I W I.laws [x.val] φ) (Classical.propDecidable _)

/-- Satisfaction vectors realized by admissible worlds. -/
def realizable (I : Input) (φ : Fml) : Set (Fin I.nDesc → Bool) :=
  {v | ∃ W, Admissible I W ∧ satVec I φ W = v}

theorem cntR_eq_sum (p : ℕ → Bool) (n : ℕ) :
    cntR p n = ∑ i ∈ Finset.range n, if p i = true then 1 else 0 := by
  induction n with
  | zero => simp [cntR]
  | succ n ih => rw [cntR_succ, ih, Finset.sum_range_succ]

theorem wt_eq_sum {n : ℕ} (v : Fin n → Bool) :
    wt v = ∑ i : Fin n, if v i = true then 1 else 0 := by
  unfold wt; rw [Finset.card_filter]

/-- `countOf` is the weight of the satisfaction vector. -/
theorem countOf_eq_wt (I : Input) (φ : Fml) (W : World) :
    countOf I φ W = wt (satVec I φ W) := by
  unfold countOf
  rw [cntR_eq_sum, wt_eq_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if @decide (fsem I W I.laws [i] φ)
      (Classical.propDecidable _) = true then 1 else 0)]
  rfl

/-- **Bridge (all inputs).** The possible counts are the count image of the realizable set. -/
theorem possibleCount_iff_mem_image (I : Input) (φ : Fml) (k : ℕ) :
    PossibleCount I φ k ↔ k ∈ wt '' realizable I φ := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨satVec I φ W, ⟨W, hW, rfl⟩, (countOf_eq_wt I φ W).symm⟩
  · rintro ⟨v, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨W, hW, countOf_eq_wt I φ W⟩

theorem possibleCount_set_eq (I : Input) (φ : Fml) :
    {k | PossibleCount I φ k} = wt '' realizable I φ := by
  ext k; exact possibleCount_iff_mem_image I φ k

/-- **(A) in Cascade.** If the realizable satisfaction vectors are flip-connected, the possible
counts have no gaps. -/
theorem possibleCount_ordConnected_of_flipConnected (I : Input) (φ : Fml)
    (h : FlipConnected (realizable I φ)) : {k | PossibleCount I φ k}.OrdConnected := by
  rw [possibleCount_set_eq]; exact count_image_ordConnected_of_flipConnected _ h

/-- **Exact criterion in Cascade (a restatement).** The possible counts are gap-free iff the
realizable vectors are connected under moves changing the count by at most one. -/
theorem possibleCount_ordConnected_iff (I : Input) (φ : Fml) :
    {k | PossibleCount I φ k}.OrdConnected ↔
      ∀ a ∈ realizable I φ, ∀ b ∈ realizable I φ,
        Relation.ReflTransGen (StepLE1 wt (realizable I φ)) a b := by
  rw [possibleCount_set_eq]; exact image_ordConnected_iff wt _

/-- On an acyclic organization a unary formula's truth at `x` is `uev` of `x`'s referent. -/
theorem satVec_eq_uev {I : Input} {φ : Fml} (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true)
    (W : World) (x : Fin I.nDesc) : satVec I φ W x = uev I.org (W.ref x) φ := by
  unfold satVec
  have e := (fsem_usem I W I.laws x.val [] φ hu).trans (uev_iff I.org hc _ φ hu).symm
  by_cases hx : fsem I W I.laws [x.val] φ
  · rw [@decide_eq_true _ (Classical.propDecidable _) hx]; exact (e.mp hx).symm
  · rw [@decide_eq_false _ (Classical.propDecidable _) hx]
    cases hu' : uev I.org (W.ref x) φ
    · rfl
    · exact absurd (e.mpr hu') hx

/-- **(C) Free families are an instance.** The realizable set is closed under mixing. -/
theorem realizable_mixClosed_of_free {I : Input} {φ : Fml} (hf : freeFamily I = true)
    (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true) : MixClosed (realizable I φ) := by
  classical
  rintro _ ⟨Wv, hWv, rfl⟩ _ ⟨Ww, hWw, rfl⟩ s
  let W : World := ⟨fun d => if h : d < I.nDesc then (if (⟨d, h⟩ : Fin I.nDesc) ∈ s then Ww.ref d
      else Wv.ref d) else Wv.ref d, fun _ => true, fun _ _ => false⟩
  refine ⟨W, (admissible_freeFamily_iff hf W).mpr ⟨fun d => ?_, fun _ _ _ _ => rfl⟩, ?_⟩
  · by_cases hd : d < I.nDesc
    · by_cases hs : (⟨d, hd⟩ : Fin I.nDesc) ∈ s
      · simp only [W, hd, hs, dite_true, ite_true]; exact hWw.dom d
      · simp only [W, hd, hs, dite_true, ite_false]; exact hWv.dom d
    · simp only [W, hd, dite_false]; exact hWv.dom d
  · funext x
    rw [satVec_eq_uev hc hu]
    by_cases hs : x ∈ s
    · simp only [mix, hs, ite_true, satVec_eq_uev hc hu, W, x.isLt, dite_true]
    · simp only [mix, hs, ite_false, satVec_eq_uev hc hu, W, x.isLt, dite_true]

theorem realizable_flipConnected_of_free {I : Input} {φ : Fml} (hf : freeFamily I = true)
    (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true) : FlipConnected (realizable I φ) :=
  flipConnected_of_mixClosed _ (realizable_mixClosed_of_free hf hc hu)

/-- **Gap-free part of `possibleCount_interval`, recovered from (A).** No global guard needed, and
`choice_count_interval` is not used. -/
theorem possibleCount_ordConnected_of_free {I : Input} {φ : Fml} (hf : freeFamily I = true)
    (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true) :
    {k | PossibleCount I φ k}.OrdConnected :=
  possibleCount_ordConnected_of_flipConnected I φ (realizable_flipConnected_of_free hf hc hu)

/-! ## The coupled example -/

namespace Coupled
open _root_.Cascade.DescriptionCount.Examples

theorem possible0 : PossibleCount Icoupled inGas 0 := by
  let W : World := ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
  refine ⟨W, ⟨fun d => ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Input.candOf
    by_cases hd : d < Icoupled.nDesc
    · have : d = 0 ∨ d = 1 := by simp [Icoupled] at hd; omega
      rcases this with rfl | rfl <;> decide
    · simp [hd, W]
  · intro d b _ h; simp [W] at h
  · intro c hc
    simp only [Icoupled, List.mem_singleton] at hc
    subst hc
    simp [fsem, W]
  · intro r hr; simp [Icoupled] at hr
  · rw [countOf_coupled]; decide

theorem possible2 : PossibleCount Icoupled inGas 2 := by
  let W : World := ⟨fun d => if d < 2 then some 0 else none, fun _ => true, fun _ _ => false⟩
  refine ⟨W, ⟨fun d => ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Input.candOf
    by_cases hd : d < Icoupled.nDesc
    · have : d = 0 ∨ d = 1 := by simp [Icoupled] at hd; omega
      rcases this with rfl | rfl <;> decide
    · have hd2 : ¬ d < 2 := by simpa [Icoupled] using hd
      simp [hd, W, hd2]
  · intro d b _ _; rfl
  · intro c hc
    simp only [Icoupled, List.mem_singleton] at hc
    subst hc
    simp [fsem, Tm.eval, W]
  · intro r hr; simp [Icoupled] at hr
  · rw [countOf_coupled]; decide

theorem not_possible1 : ¬ PossibleCount Icoupled inGas 1 :=
  interval_wrong_when_coupled.2.1

/-- The coupled count set is not gap-free. -/
theorem coupled_not_ordConnected : ¬ {k | PossibleCount Icoupled inGas k}.OrdConnected := by
  intro h
  obtain h1 := h.out (show PossibleCount Icoupled inGas 0 from possible0)
    (show PossibleCount Icoupled inGas 2 from possible2) (show (1:ℕ) ∈ Set.Icc 0 2 by simp)
  exact not_possible1 h1

/-- **(C), coupled case.** The realizable set is not flip-connected (by (A), contrapositively). -/
theorem coupled_not_flipConnected : ¬ FlipConnected (realizable Icoupled inGas) :=
  fun h => coupled_not_ordConnected (possibleCount_ordConnected_of_flipConnected _ _ h)

/-- **(C), coupled case, exactly.** The realizable satisfaction vectors are `{00, 11}`. -/
theorem realizable_coupled :
    realizable Icoupled inGas = ({![false, false], ![true, true]} : Set (Fin 2 → Bool)) := by
  have hw1 : ∀ v : Fin 2 → Bool, wt v ≠ 1 → v = ![false, false] ∨ v = ![true, true] := by
    decide
  have hw0 : ∀ v : Fin 2 → Bool, wt v = 0 → v = ![false, false] := by decide
  have hw2 : ∀ v : Fin 2 → Bool, wt v = 2 → v = ![true, true] := by decide
  ext v
  show v ∈ realizable Icoupled inGas ↔ v = ![false, false] ∨ v = ![true, true]
  constructor
  · intro hv
    apply hw1 v
    intro e
    exact not_possible1 ((possibleCount_iff_mem_image _ _ 1).mpr ⟨v, hv, e⟩)
  · rintro (rfl | rfl)
    · obtain ⟨u, hu, e⟩ := (possibleCount_iff_mem_image _ _ 0).mp possible0
      have := hw0 u e
      rw [← this]; exact hu
    · obtain ⟨u, hu, e⟩ := (possibleCount_iff_mem_image _ _ 2).mp possible2
      have := hw2 u e
      rw [← this]; exact hu

end Coupled

end A005.CountConnect.Inst
