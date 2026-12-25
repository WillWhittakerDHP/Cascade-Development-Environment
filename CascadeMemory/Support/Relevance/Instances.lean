import CascadeMemory.Support.Relevance.QuestionRelevance
import Cascade.Observation

/-!
# Reading, determining and warranting in small examples

`J` determines `f` on `D` exactly when the reading of the coordinates in `J` resolves `f`
(`determines_iff_resolves`, `Cascade.Observation.Resolves`).  Determining passes to smaller families
(`determines_anti`), so a flip inside `D` lies in every set that determines `f` on a larger family, in particular in
every set that `f` reads.  Relevance does not pass either way: restricting the family can remove it and can create it
(`Examples.NonMono`).

* `Examples.Xor2`: both coordinates of the exclusive or are flips, and no value of either warrants an answer.
* `Examples.And2`: one value of a coordinate warrants an answer, and the coordinate does not determine the question.
* `Examples.QPrime`: a correlation may be put into the family or into the question, with different flips.
* `menu_transfer`, `Examples.Menu`: a set of observations determines a question iff the corresponding coordinates
  determine it on the image family, and the minimal determining sets can be several, incomparable and of different
  sizes.
-/

namespace Cascade.Support.Relevance.Instances

open Relevance Cascade.Observation Cascade.Family

theorem determines_iff_resolves {ι β γ : Type} (D : Set (ι → β)) (f : (ι → β) → γ) (J : Set ι) :
    Determines D f J ↔ Resolves D (fun x (j : J) => x j) f := by
  constructor
  · intro h x hx y hy he
    exact h x hx y hy fun i hi => congrFun he ⟨i, hi⟩
  · intro h x hx y hy hJ
    exact h x hx y hy (funext fun j => hJ j j.2)

theorem determines_anti {ι β γ : Type} {M D : Set (ι → β)} {f : (ι → β) → γ} {J : Set ι}
    (h : Determines M f J) (hD : D ⊆ M) : Determines D f J :=
  fun x hx y hy hJ => h x (hD hx) y (hD hy) hJ

end Cascade.Support.Relevance.Instances

/-! ## Exclusive or on `Bool²` -/

namespace Cascade.Support.Relevance.Examples.Xor2
open Cascade.Support.Relevance Cascade.Observation Cascade.Family

def f : (Fin 2 → Bool) → Bool := fun x => xor (x 0) (x 1)

theorem flip_both (i : Fin 2) : Flip Set.univ f i := by
  fin_cases i
  · exact ⟨![false, false], trivial, ![true, false], trivial,
      fun j hj => by fin_cases j <;> simp_all, by decide⟩
  · exact ⟨![false, false], trivial, ![false, true], trivial,
      fun j hj => by fin_cases j <;> simp_all, by decide⟩

theorem not_det_single (i : Fin 2) : ¬ Determines Set.univ f {i} := by
  intro h
  have hm : (Set.univ : Set (Fin 2)) ⊆ {i} := fun j _ => flip_mem_of_determines h (flip_both j)
  have h0 := hm (Set.mem_univ 0)
  have h1 := hm (Set.mem_univ 1)
  simp only [Set.mem_singleton_iff] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

theorem det_univ : Determines Set.univ f Set.univ := determines_univ

theorem minDet_iff (S : Set (Fin 2)) : MinDet Set.univ Xor2.f S ↔ S = Set.univ := by
  rw [(product (f := Xor2.f) (0 : Fin 2)).2.2.2 S]
  have : {j : Fin 2 | Flip Set.univ Xor2.f j} = Set.univ :=
    Set.eq_univ_of_forall fun j => flip_both j
  rw [this]

theorem essential (i : Fin 2) : Flip Set.univ f i ∧ PRelevant Set.univ f i :=
  ⟨flip_both i, (product i).1.2 (flip_both i)⟩

theorem no_warrant (i : Fin 2) (a : Bool) :
    Cascade.Answer.Field (restrict Set.univ fun x : Fin 2 → Bool => x i = a) f = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  fin_cases i
  · refine ⟨![a, xor a r], ⟨trivial, rfl⟩, ?_⟩
    cases a <;> cases r <;> rfl
  · refine ⟨![xor a r, a], ⟨trivial, rfl⟩, ?_⟩
    cases a <;> cases r <;> rfl

end Cascade.Support.Relevance.Examples.Xor2

/-! ## Conjunction on `Bool²` -/

namespace Cascade.Support.Relevance.Examples.And2
open Cascade.Support.Relevance Cascade.Observation Cascade.Family

def f : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1

theorem not_det_0 : ¬ Determines Set.univ f {0} := by
  intro h
  have := h ![true, true] trivial ![true, false] trivial (fun i hi => by
    rw [Set.mem_singleton_iff] at hi; subst hi; rfl)
  exact absurd this (by decide)

theorem not_det_1 : ¬ Determines Set.univ f {1} := by
  intro h
  have := h ![true, true] trivial ![false, true] trivial (fun i hi => by
    rw [Set.mem_singleton_iff] at hi; subst hi; rfl)
  exact absurd this (by decide)

theorem warrant_false :
    Cascade.Answer.Field (restrict Set.univ fun x : Fin 2 → Bool => x 0 = false) f = {false} := by
  ext r
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    simp [f, hx]
  · rintro rfl
    exact ⟨![false, false], ⟨trivial, rfl⟩, rfl⟩

theorem no_warrant_true :
    Cascade.Answer.Field (restrict Set.univ fun x : Fin 2 → Bool => x 0 = true) f = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  exact ⟨![true, r], ⟨trivial, rfl⟩, by cases r <;> rfl⟩

theorem warrant_without_determination :
    ¬ Determines Set.univ f {0} ∧ ¬ Determines Set.univ f {1} ∧
    Cascade.Answer.Field (restrict Set.univ fun x : Fin 2 → Bool => x 0 = false) f = {false} ∧
    Cascade.Answer.Field (restrict Set.univ fun x : Fin 2 → Bool => x 0 = true) f = Set.univ :=
  ⟨not_det_0, not_det_1, warrant_false, no_warrant_true⟩

end Cascade.Support.Relevance.Examples.And2

/-! ## Correlation in the family versus in the question -/

namespace Cascade.Support.Relevance.Examples.QPrime
open Cascade.Support.Relevance Cascade.Observation Cascade.Family

/-- `q'`: first bit if the two bits agree, `none` ("inadmissible") otherwise. -/
def q' : (Fin 2 → Bool) → Option Bool := fun x => if x 0 = x 1 then some (x 0) else none

theorem agrees_on_DD : ∀ x ∈ CorrelatedFamily.DD, q' x = some (CorrelatedFamily.ff x) := by
  intro x hx
  change x 0 = x 1 at hx
  simp [q', hx, CorrelatedFamily.ff]

theorem flip_both (i : Fin 2) : Flip Set.univ q' i := by
  fin_cases i
  · exact ⟨![false, false], trivial, ![true, false], trivial,
      fun j hj => by fin_cases j <;> simp_all, by decide⟩
  · exact ⟨![false, false], trivial, ![false, true], trivial,
      fun j hj => by fin_cases j <;> simp_all, by decide⟩

theorem family_vs_question :
    (∀ i, ¬ Flip CorrelatedFamily.DD CorrelatedFamily.ff i) ∧ (∀ i, Flip Set.univ q' i) :=
  ⟨CorrelatedFamily.separation.1, fun i => flip_both i⟩

end Cascade.Support.Relevance.Examples.QPrime
namespace Cascade.Support.Relevance.Instances
open Cascade.Support.Relevance Cascade.Observation Cascade.Family

/-! ## The menu `{x, y, x XOR y}`, and transfer to the image family -/

theorem menu_transfer {M κ β γ : Type} (Γ : Set M) (φ : M → κ → β) (q : M → γ)
    (g : (κ → β) → γ) (hg : ∀ m ∈ Γ, q m = g (φ m)) (J : Set κ) :
    (∀ x ∈ Γ, ∀ y ∈ Γ, (∀ j ∈ J, φ x j = φ y j) → q x = q y) ↔ Determines (φ '' Γ) g J := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hJ
    rw [← hg x hx, ← hg y hy]
    exact h x hx y hy hJ
  · intro h x hx y hy hJ
    rw [hg x hx, hg y hy]
    exact h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hJ

end Cascade.Support.Relevance.Instances
namespace Cascade.Support.Relevance.Examples.Menu
open Cascade.Support.Relevance Cascade.Observation Cascade.Family

/-- The menu on `Bool²`: `x`, `y`, `x XOR y`. -/
def φ : (Fin 2 → Bool) → Fin 3 → Bool := fun x => ![x 0, x 1, xor (x 0) (x 1)]
/-- The question, read on the image: the third menu value. -/
def g : (Fin 3 → Bool) → Bool := fun z => z 2

/-- The image family: `{(a, b, a XOR b)}`. -/
def Img : Set (Fin 3 → Bool) := {z | z 2 = xor (z 0) (z 1)}

theorem image_eq : φ '' Set.univ = Img := by
  ext z
  constructor
  · rintro ⟨x, -, rfl⟩
    rfl
  · intro hz
    refine ⟨![z 0, z 1], trivial, funext fun j => ?_⟩
    fin_cases j
    · rfl
    · rfl
    · exact hz.symm

theorem q_eq : ∀ x ∈ (Set.univ : Set (Fin 2 → Bool)), Xor2.f x = g (φ x) := fun _ _ => rfl

theorem det_2 : Determines Img g {2} := fun _ _ _ _ h => h 2 rfl

theorem det_01 : Determines Img g {0, 1} := by
  intro z hz w hw h
  change z 2 = w 2
  rw [hz, hw, h 0 (by simp), h 1 (by simp)]

theorem not_det_0 : ¬ Determines Img g {0} := by
  intro h
  have := h ![false, false, false] rfl ![false, true, true] rfl
    (fun i hi => by rw [Set.mem_singleton_iff] at hi; subst hi; rfl)
  exact absurd this (by decide)

theorem not_det_1 : ¬ Determines Img g {1} := by
  intro h
  have := h ![false, false, false] rfl ![true, false, true] rfl
    (fun i hi => by rw [Set.mem_singleton_iff] at hi; subst hi; rfl)
  exact absurd this (by decide)

theorem not_det_empty : ¬ Determines Img g ∅ :=
  fun h => not_det_0 (h.mono (Set.empty_subset _))

theorem minDet_2 : MinDet Img g {2} := by
  refine ⟨det_2, fun T hT => ?_⟩
  have : T = ∅ := by
    rcases Set.subset_singleton_iff_eq.1 hT.1 with h | h
    · exact h
    · exact absurd (h ▸ le_refl _) hT.2
  subst this; exact not_det_empty

theorem minDet_01 : MinDet Img g {0, 1} := by
  refine ⟨det_01, fun T hT hd => ?_⟩
  by_cases h0 : (0 : Fin 3) ∈ T
  · have h1 : (1 : Fin 3) ∉ T := by
      intro h1
      apply hT.2
      intro j hj
      rcases hj with rfl | rfl
      · exact h0
      · exact h1
    refine not_det_0 (hd.mono fun j hj => ?_)
    rcases hT.1 hj with rfl | rfl
    · rfl
    · exact absurd hj h1
  · refine not_det_1 (hd.mono fun j hj => ?_)
    rcases hT.1 hj with rfl | rfl
    · exact absurd hj h0
    · rfl

theorem not_minDet_02 : Determines Img g {0, 2} ∧ ¬ MinDet Img g {0, 2} := by
  refine ⟨det_2.mono (by simp), fun h => h.2 {2} ?_ det_2⟩
  refine ⟨by simp, fun hs => ?_⟩
  have := hs (show (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) by simp)
  exact absurd this (by decide)

theorem incomparable : ¬ ({2} : Set (Fin 3)) ⊆ {0, 1} ∧ ¬ ({0, 1} : Set (Fin 3)) ⊆ {2} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (Set.mem_singleton 2)
    exact absurd this (by decide)
  · have := h (show (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) by simp)
    exact absurd this (by decide)

theorem not_graftClosed : ¬ GraftClosed Img := by
  intro h
  have := h ![false, false, false] rfl ![true, false, true] rfl 0
  simp only [Img, Set.mem_ofPred_eq] at this
  revert this
  decide

theorem menu_example :
    (∀ J : Set (Fin 3),
      (∀ x ∈ (Set.univ : Set (Fin 2 → Bool)), ∀ y ∈ (Set.univ : Set (Fin 2 → Bool)),
        (∀ j ∈ J, φ x j = φ y j) → Xor2.f x = Xor2.f y) ↔ Determines Img g J) ∧
    MinDet Img g {2} ∧ MinDet Img g {0, 1} ∧
    ¬ ({2} : Set (Fin 3)) ⊆ {0, 1} ∧ ¬ ({0, 1} : Set (Fin 3)) ⊆ {2} ∧
    Determines Img g {0, 2} ∧ ¬ MinDet Img g {0, 2} := by
  refine ⟨fun J => ?_, minDet_2, minDet_01, incomparable.1, incomparable.2, not_minDet_02⟩
  rw [Instances.menu_transfer Set.univ φ Xor2.f g q_eq J, image_eq]

end Cascade.Support.Relevance.Examples.Menu

/-! ## Relevance is not monotone in the family (restricting `Bool²` to `{00, 11}`) -/

namespace Cascade.Support.Relevance.Examples.NonMono
open Cascade.Support.Relevance Cascade.Observation Cascade.Family

theorem xor_loses_relevance :
    (∀ i, PRelevant Set.univ Xor2.f i) ∧ (∀ S, MinDet Set.univ Xor2.f S ↔ S = Set.univ) ∧
    Determines CorrelatedFamily.DD Xor2.f ∅ ∧ (∀ S, MinDet CorrelatedFamily.DD Xor2.f S ↔ S = ∅) ∧
    (∀ i, ¬ PRelevant CorrelatedFamily.DD Xor2.f i) := by
  have hd : Determines CorrelatedFamily.DD Xor2.f ∅ := by
    intro x hx y hy _
    change x 0 = x 1 at hx
    change y 0 = y 1 at hy
    simp [Xor2.f, hx, hy]
  have hmin : ∀ S, MinDet CorrelatedFamily.DD Xor2.f S ↔ S = ∅ := by
    intro S
    constructor
    · intro h
      by_contra hne
      exact h.2 ∅ (Set.empty_ssubset.2 (Set.nonempty_iff_ne_empty.2 hne)) hd
    · rintro rfl
      exact ⟨hd, fun T hT => absurd (Set.empty_subset T) hT.2⟩
  refine ⟨fun i => (Xor2.essential i).2, Xor2.minDet_iff, hd, hmin, fun i h => ?_⟩
  obtain ⟨S, hS, hi⟩ := (pRelevant_iff_minDet i).1 h
  rw [(hmin S).1 hS] at hi
  exact hi

theorem first_bit_gains_relevance :
    ¬ PRelevant Set.univ CorrelatedFamily.ff 1 ∧ PRelevant CorrelatedFamily.DD CorrelatedFamily.ff 1 := by
  refine ⟨fun h => ?_, CorrelatedFamily.separation.2.1 1⟩
  obtain ⟨x, -, y, -, hag, hne⟩ := (product (f := CorrelatedFamily.ff) (1 : Fin 2)).1.1 h
  exact hne (hag 0 (by decide))

end Cascade.Support.Relevance.Examples.NonMono
