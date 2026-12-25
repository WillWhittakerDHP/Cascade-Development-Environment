import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Form.Splits.Hull.LocalHull
import Cascade.Support

/-!
# Premises that each read one window

A premise names a window and the readings it allows there.  Together the premises of one window allow the readings
`view S i` there, and the conditions that a set `S` of premises leaves are those whose reading at every window is
allowed.  The sets of conditions that such premises can leave are the conjunctions of local conditions
(`exists_fam_windowPrem_eq_iff`).

Let the windows have a running-intersection ordering and let the allowed readings agree on overlaps.  Then every
reading allowed at a window is that of some condition the premises leave (`realized_canon_univ`).  So the premises
exclude an answer that reads one window iff the premises of that window alone exclude it
(`excludes_iff_excludes_window`).  Without such an ordering the premises can leave no condition at all, although the
allowed readings are nonempty and agree on overlaps (`Examples.NoRunningIntersection.differ_no_whole`).

Which subcollections of windows are enough to give a set back by recombining its readings?  Any subcollection that
contains one that is enough is itself enough, and this is the only law: a family of sets of windows is the family of
those that are enough, for some windows and some set of conditions, iff it is closed upwards
(`exists_hull_eq_iff_isUpperSet`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.JoinDependency

open Cascade.Support

section Premises

variable {P ι : Type} {V : P → Type}

/-- The premise that the reading at the window `c.1` lies in `c.2`. -/
def windowPrem (U : ι → Set P) (c : Σ i, Set (∀ p : U i, V p)) (g : ∀ p, V p) : Prop := res (U c.1) g ∈ c.2

/-- The readings at window `i` that all premises of `S` about it allow. -/
def view {U : ι → Set P} (S : Set (Σ i, Set (∀ p : U i, V p))) (i : ι) : Set (∀ p : U i, V p) :=
  {x | ∀ A, ⟨i, A⟩ ∈ S → x ∈ A}

theorem fam_windowPrem {U : ι → Set P} (S : Set (Σ i, Set (∀ p : U i, V p))) :
    fam Set.univ (windowPrem U) S = canon Set.univ U (view S) := by
  ext g
  exact and_congr_right fun _ => ⟨fun h i A hA => h ⟨i, A⟩ hA, fun h c hc => h c.1 c.2 hc⟩

theorem exists_fam_windowPrem_eq_iff (U : ι → Set P) (G : Set (∀ p, V p)) :
    (∃ S, fam Set.univ (windowPrem U) S = G) ↔ Splits.LocalHull.LocalConj U G := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨fun i g => res (U i) g ∈ view S i, fun i x y h => ?_, fun x => ?_⟩
    · exact iff_of_eq (congrArg (· ∈ view S i) ((Splits.LocalHull.proj_eq_iff _ _ _).2 h))
    · rw [fam_windowPrem]; exact ⟨And.right, fun h => ⟨trivial, h⟩⟩
  · rintro ⟨Q, hQ, h⟩
    refine ⟨{c | ∀ g, Q c.1 g → res (U c.1) g ∈ c.2}, Set.ext fun g => Iff.trans ?_ (h g).symm⟩
    refine ⟨fun hg i => ?_, fun hg => ⟨trivial, fun c hc => hc g (hg c.1)⟩⟩
    obtain ⟨g', hg', e⟩ := hg.2 ⟨i, res (U i) '' {g | Q i g}⟩ fun g hg => ⟨g, hg, rfl⟩
    exact (hQ i _ _ ((Splits.LocalHull.proj_eq_iff _ _ _).1 e)).1 hg'

variable [∀ p, Nonempty (V p)] {n : ℕ} {U : Fin n → Set P} {S : Set (Σ i, Set (∀ p : U i, V p))}

theorem excludes_iff_excludes_window (hU : RunningIntersection U) (hc : PairwiseCompatible U (view S)) (i : Fin n)
    {A : Type} (q : (∀ p : U i, V p) → A) (X : Set A) :
    Excludes Set.univ (windowPrem U) (fun g => q (res (U i) g)) X S ↔
      Excludes Set.univ (windowPrem U) (fun g => q (res (U i) g)) X {c ∈ S | c.1 = i} := by
  classical
  refine ⟨fun h g hg => ?_, fun h => h.mono fun c hc => hc.1⟩
  have hv : res (U i) g ∈ view S i := fun A hA => hg.2 ⟨i, A⟩ ⟨hA, rfl⟩
  have ha : LocallyAttainable Set.univ U (view S) := fun j x _ =>
    ⟨fun p => if h : p ∈ U j then x ⟨p, h⟩ else Classical.arbitrary _, trivial, funext fun p => by simp [res]⟩
  rw [← (realized_canon_univ hU (view S) ha hc).2 i, ← fam_windowPrem] at hv
  obtain ⟨g', hg', he⟩ := hv
  change q (res (U i) g) ∉ X
  rw [← he]
  exact h g' hg'

end Premises

open Splits.LocalHull in
theorem exists_hull_eq_iff_isUpperSet {ι : Type} (F : Set (Set ι)) :
    (∃ (P : Type) (U : ι → Set P) (D : Set (P → Bool)), ∀ T : Set ι, H (fun i : T => U i) D = D ↔ T ∈ F) ↔
      IsUpperSet F := by
  classical
  constructor
  · rintro ⟨P, U, D, h⟩ T T' hT hTF
    exact (h T').1 (((hull_anti (fun i : T => ⟨⟨i, hT i.2⟩, subset_rfl⟩) D).trans ((h T).2 hTF).subset).antisymm
      (subset_hull _ D))
  · refine fun hF => ⟨{T : Set ι // T ∉ F}, fun i => {T | i ∉ T.1}, {fun _ => false},
      fun T => ⟨fun h => ?_, fun hT => ?_⟩⟩
    · by_contra hT
      have : (fun p => decide (p = ⟨T, hT⟩)) ∈ ({fun _ => false} : Set ({T : Set ι // T ∉ F} → Bool)) := by
        rw [← h]
        refine fun i => ⟨_, rfl, fun p hp => ?_⟩
        have : p ≠ ⟨T, hT⟩ := fun e => hp (e ▸ i.2)
        simp [this]
      simpa using congrFun (Set.mem_singleton_iff.1 this) ⟨T, hT⟩
    · refine Set.Subset.antisymm (fun g hg => funext fun p => ?_) (subset_hull _ _)
      obtain ⟨i, hi, hp⟩ := Set.not_subset.1 fun hc : T ⊆ p.1 => p.2 (hF hc hT)
      obtain ⟨_, rfl, e⟩ := hg ⟨i, hi⟩
      exact e p hp

end Cascade.Form.Glue.Windows.JoinDependency
