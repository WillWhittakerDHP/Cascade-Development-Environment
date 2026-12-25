import Cascade.Observation
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic

/-!
# What several potential assignments say about junction defects

A closed account leaves a defect `d x` at each junction, with sum `0`.  Pairing the same defects with potentials
`σ k` gives the values `∑ x, σ k x * d x`.  They determine exactly the linear questions spanned by the potentials
and the constants (`defect_question_iff`).  So the defect at a junction `x` is determined iff the indicator of `x` lies
in that span (`defect_at_iff`), and all defects are determined iff the span is everything (`defects_determined_iff`),
which needs at least `|V| - 1` potentials (`card_le_of_defects_determined`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.PotentialReadings

theorem homogeneous_question_iff {K V ι κ : Type} [Field K] [Fintype V] (c : κ → V → K) (σ : ι → V → K) (f : V → K) :
    Resolves {d : V → K | ∀ j, ∑ x, c j x * d x = 0} (fun d k => ∑ x, σ k x * d x) (fun d => ∑ x, f x * d x) ↔
      f ∈ Submodule.span K (Set.range c ∪ Set.range σ) := by
  classical
  let e := dotProductEquiv K V
  have he : ∀ a d : V → K, e a d = ∑ x, a x * d x := fun a d => rfl
  simp only [← he]
  constructor
  · intro h
    have := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := fun o : κ ⊕ ι => e (Sum.elim c σ o)) (K := e f)
      fun d hd => by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, Sum.forall] at hd
        simpa using h d (by simpa using hd.1) 0 (by simp) (funext fun k => by simpa using hd.2 k)
    rw [show (fun o : κ ⊕ ι => e (Sum.elim c σ o)) = e ∘ Sum.elim c σ from rfl, Set.range_comp,
      ← LinearEquiv.coe_coe, Submodule.span_image, Submodule.mem_map_equiv, Set.Sum.elim_range] at this
    simpa using this
  · intro hf d hd d' hd' h
    induction hf using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨j, rfl⟩ | ⟨k, rfl⟩
      · exact (hd j).trans (hd' j).symm
      · exact congrFun h k
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]

theorem defect_question_iff {K V ι : Type} [Field K] [Fintype V] (σ : ι → V → K) (f : V → K) :
    Resolves {d : V → K | ∑ x, d x = 0} (fun d k => ∑ x, σ k x * d x) (fun d => ∑ x, f x * d x) ↔
      f ∈ Submodule.span K (insert 1 (Set.range σ)) := by
  have := homogeneous_question_iff (fun _ : Unit => (1 : V → K)) σ f
  rwa [Set.range_const, ← Set.insert_eq, show {d : V → K | Unit → ∑ x, (1 : V → K) x * d x = 0} = {d | ∑ x, d x = 0} by
    ext d; simp] at this

theorem conductance_question_iff {K V ι : Type} [Field K] [Fintype V] (σ : ι → V → K) (f : V → K) :
    Resolves {g : V → K | ∀ k, ∑ x, g x * σ k x = 0} (fun g k => ∑ x, σ k x * (g x * σ k x)) (fun g => ∑ x, f x * g x) ↔
      f ∈ Submodule.span K (Set.range σ ∪ Set.range fun k => σ k ^ 2) := by
  have h1 (g : V → K) (k : ι) : ∑ x, g x * σ k x = ∑ x, σ k x * g x := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 (g : V → K) (k : ι) : ∑ x, σ k x * (g x * σ k x) = ∑ x, (σ k ^ 2) x * g x :=
    Finset.sum_congr rfl fun x _ => by rw [Pi.pow_apply]; ring
  simp only [h1, h2]
  exact homogeneous_question_iff σ (fun k => σ k ^ 2) f

theorem defect_at_iff {K V ι : Type} [Field K] [Fintype V] [DecidableEq V] (σ : ι → V → K) (x : V) :
    Resolves {d : V → K | ∑ x, d x = 0} (fun d k => ∑ x, σ k x * d x) (fun d => d x) ↔
      Pi.single x 1 ∈ Submodule.span K (insert 1 (Set.range σ)) := by
  simpa [Pi.single_apply] using defect_question_iff σ (Pi.single x 1)

theorem defects_determined_iff {K V ι : Type} [Field K] [Fintype V] (σ : ι → V → K) :
    Resolves {d : V → K | ∑ x, d x = 0} (fun d k => ∑ x, σ k x * d x) id ↔
      Submodule.span K (insert 1 (Set.range σ)) = ⊤ := by
  classical
  constructor
  · intro h
    rw [eq_top_iff, ← (Pi.basisFun K V).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [Pi.basisFun_apply]
    exact (defect_at_iff σ x).1 fun d hd d' hd' e => congrFun (h d hd d' hd' e) x
  · intro h d hd d' hd' e
    exact funext fun x => (defect_at_iff σ x).2 (h ▸ Submodule.mem_top) d hd d' hd' e

theorem card_le_of_defects_determined {K V ι : Type} [Field K] [Fintype V] [Fintype ι] (σ : ι → V → K)
    (h : Resolves {d : V → K | ∑ x, d x = 0} (fun d k => ∑ x, σ k x * d x) id) :
    Fintype.card V ≤ Fintype.card ι + 1 := by
  classical
  have := finrank_span_le_card (R := K) (insert (1 : V → K) (Set.range σ))
  rw [(defects_determined_iff σ).1 h, finrank_top, Module.finrank_fintype_fun_eq_card, Set.toFinset_insert,
    Set.toFinset_range] at this
  exact this.trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))

theorem separate_defects_question_iff {K V ι : Type} [Field K] [Fintype V] [Fintype ι] (σ f : ι → V → K) :
    Resolves {d : ι → V → K | ∀ k, ∑ x, d k x = 0} (fun d k => ∑ x, σ k x * d k x)
        (fun d => ∑ k, ∑ x, f k x * d k x) ↔ ∀ k, f k ∈ Submodule.span K {1, σ k} := by
  classical
  have one (k : ι) := defect_question_iff (fun _ : Unit => σ k) (f k)
  simp only [Set.range_const] at one
  constructor
  · refine fun h k => (one k).1 fun d hd d' hd' e => ?_
    have hs (a : V → K) (b : ι → V → K) :
        ∑ j, ∑ x, b j x * (Pi.single k a : ι → V → K) j x = ∑ x, b k x * a x := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    have hm (a : V → K) (ha : ∑ x, a x = 0) (j : ι) : ∑ x, (Pi.single k a : ι → V → K) j x = 0 := by
      obtain rfl | hj := eq_or_ne j k
      · simpa using ha
      · simp [Pi.single_eq_of_ne hj]
    have := h (Pi.single k d) (hm d hd) (Pi.single k d') (hm d' hd') (funext fun j => by
      obtain rfl | hj := eq_or_ne j k
      · simpa using congrFun e ()
      · simp [Pi.single_eq_of_ne hj])
    simpa only [hs] using this
  · exact fun h d hd d' hd' e => Finset.sum_congr rfl fun k _ =>
      (one k).2 (h k) (d k) (hd k) (d' k) (hd' k) (funext fun _ => congrFun e k)

end Cascade.Observation.Recovery.PotentialReadings
