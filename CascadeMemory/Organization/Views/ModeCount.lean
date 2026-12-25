import CascadeMemory.Family.UpperSets.SpernerBoundary
import CascadeMemory.Organization.Views.BooleanReadings
import Mathlib.Logic.Equiv.Basic

/-!
# How many modes a criterion needs

Let every part's values be linearly ordered.  A box inside an upward-closed criterion that contains a minimal condition
of it lies above that condition, so with finitely many conditions the least number of modes is the number of minimal
ones (`isLeast_modes`): `n.choose r` for "at least `r` of `n` Boolean parts" (`isLeast_modes_threshold`).

Relabelling the parts, and the values of each part, keeps the number of modes (`exists_represents_piCongr_iff`).
Grouping parts need not: in one group every criterion is a box (`Sections.isBox_regroup_iff_splits`,
`Form.Splits.splits_trivial`), also a matched one, which needs a mode for each shared value when its two parts are read
separately (`matched_modes_injective`).

A criterion on admitted subjects read through views has a representation by modes iff it treats alike any two admitted
subjects that no view distinguishes (`exists_view_modes_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views.BooleanReadings

variable {P : Type} {V : P → Type}

section Minimal

variable [∀ p, LinearOrder (V p)] {Cr : Set (∀ p, V p)}

theorem minimal_le_of_box {A : ∀ p, Set (V p)} (hA : Set.univ.pi A ⊆ Cr) {m x : ∀ p, V p}
    (hm : Minimal (· ∈ Cr) m) (hmA : m ∈ Set.univ.pi A) (hx : x ∈ Set.univ.pi A) : m ≤ x := by
  have h : m ⊓ x ∈ Set.univ.pi A := fun p _ => by
    rcases le_total (m p) (x p) with h | h
    · simpa [h] using hmA p trivial
    · simpa [h] using hx p trivial
  exact (hm.2 (hA h) inf_le_left).trans inf_le_right

theorem isLeast_modes [Finite (∀ p, V p)] (hCr : IsUpperSet Cr) :
    IsLeast {k | ∃ R : Reading (Fin k) V, Represents R Cr} {m | Minimal (· ∈ Cr) m}.ncard := by
  constructor
  · let e := Finite.equivFin {m | Minimal (· ∈ Cr) m}
    refine ⟨fun k p v => (e.symm k).1 p ≤ v, fun g => ⟨fun hg => ?_, fun ⟨k, hk⟩ => hCr hk (e.symm k).2.1⟩⟩
    obtain ⟨m, hmg, hm⟩ := (Set.toFinite Cr).exists_le_minimal hg
    exact ⟨e ⟨m, hm⟩, by simp only [e.symm_apply_apply]; exact hmg⟩
  · rintro k ⟨R, hR⟩
    choose φ hφ using fun m : {m | Minimal (· ∈ Cr) m} => (hR m).1 m.2.1
    have hle (m m' : {m | Minimal (· ∈ Cr) m}) (h : φ m = φ m') : m.1 ≤ m'.1 :=
      minimal_le_of_box (A := fun p => {v | R (φ m) p v}) (fun g hg => (hR g).2 ⟨_, fun p => hg p trivial⟩) m.2
        (fun p _ => hφ m p) (fun p _ => h ▸ hφ m' p)
    simpa using Nat.card_le_card_of_injective φ fun m m' h => Subtype.ext ((hle m m' h).antisymm (hle m' m h.symm))

theorem isLeast_modes_threshold [Fintype P] (r : ℕ) :
    IsLeast {k | ∃ R : Reading (Fin k) (fun _ : P => Bool), Represents R {g | r ≤ {p | g p = true}.ncard}}
      ((Fintype.card P).choose r) := by
  classical
  let e : (P → Bool) ≃o Finset P :=
    { toFun := fun g => {p | g p}
      invFun := fun K p => decide (p ∈ K)
      left_inv := fun g => by simp
      right_inv := fun K => by simp
      map_rel_iff' := by simp [Finset.subset_iff, Pi.le_def, Bool.le_iff_imp] }
  have hc (g : P → Bool) : {p | g p = true}.ncard = (e g).card := by
    rw [← Set.ncard_coe_finset]; simp [e]
  have h := isLeast_modes (Cr := {g : P → Bool | r ≤ {p | g p = true}.ncard})
    fun f g h hf => hf.trans (Set.ncard_le_ncard fun p hp => h p hp)
  rw [← Family.UpperSets.SpernerBoundary.card_minimal_threshold, ← Set.ncard_image_of_injective _ e.symm.injective]
  convert h using 2
  ext g
  refine ⟨?_, fun hg => ⟨e g, ?_, e.symm_apply_apply g⟩⟩
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨g, rfl⟩ := e.surjective K
    simpa [Minimal, hc, e.surjective.forall] using hK
  · simpa [Minimal, hc, e.surjective.forall] using hg

end Minimal

theorem exists_represents_piCongr_iff {P' Mode : Type} {V' : P' → Type} (s : P ≃ P') (e : ∀ p, V p ≃ V' (s p))
    (Cr : Set (∀ p, V p)) :
    (∃ R : Reading Mode V', Represents R (s.piCongr e '' Cr)) ↔ ∃ R : Reading Mode V, Represents R Cr := by
  have key (R : Reading Mode V') : Represents R (s.piCongr e '' Cr) ↔
      Represents (fun m p v => R m (s p) (e p v)) Cr := by
    refine ((s.piCongr e).forall_congr_right.symm).trans (forall_congr' fun g => ?_)
    simp [← s.forall_congr_right]
  refine ⟨fun ⟨R, h⟩ => ⟨_, (key R).1 h⟩, fun ⟨R, h⟩ =>
    ⟨fun m p' v' => ∀ p v, s p = p' → HEq (e p v) v' → R m p v, (key _).2 fun g => (h g).trans ?_⟩⟩
  refine exists_congr fun m => forall_congr' fun p => ⟨?_, fun h => h p _ rfl HEq.rfl⟩
  rintro h q v hq hv
  obtain rfl := s.injective hq
  exact (e q).injective (eq_of_heq hv) ▸ h

theorem exists_view_modes_iff {W : Type} (v : ∀ p, W → V p) {S Cr : Set W} (hCr : Cr ⊆ S) :
    (∃ (Mode : Type) (R : Reading Mode V), ∀ w ∈ S, w ∈ Cr ↔ ∃ m, ∀ p, R m p (v p w)) ↔
      ∀ w ∈ Cr, ∀ w' ∈ S, (∀ p, v p w' = v p w) → w' ∈ Cr := by
  refine ⟨fun ⟨_, R, h⟩ w hw w' hw' he => (h w' hw').2 ?_, fun h =>
    ⟨(fun w p => v p w) '' Cr, fun m p x => x = m.1 p, fun w hw => Iff.trans ⟨fun hc => ⟨w, hc, rfl⟩, ?_⟩
      (represents_points _ _)⟩⟩
  · simpa [he] using (h w (hCr hw)).1 hw
  · rintro ⟨w', hw', he⟩
    exact h w' hw' w hw fun p => (congrFun he p).symm

end Cascade.Organization.Views.BooleanReadings
