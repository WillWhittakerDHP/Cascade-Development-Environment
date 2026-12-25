import CascadeMemory.Form.Glue.EarConditions
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Coordinate windows: overlap agreement against the join interface

Coordinates `P`, values `V`, windows `U i ⊆ P`; a carrier `S` with points `pt : S → P → V`;
the reading of window `i` is restriction `wr U pt i s = (pt s)|_{U i}`.
A family `e i ⊆ (U i → V)` *agrees on overlaps* if for all `i j` every `a ∈ e i` has some
`b ∈ e j` agreeing with it on `U i ∩ U j` (equivalently, the restrictions of `e i` and `e j`
to the overlap have the same image).

On the full product of three binary coordinates with windows `xy`, `yz`, `xz`, the family "the two
values differ" agrees on overlaps and is join-consistent, and has no realization
(`eTri_joinConsistent`, `eTri_not_realized`). When the overlap of any two windows, or of a window with itself,
determines the point, every attainable family that agrees on overlaps is realized (`realized_of_overlap_determines`).
On two points of six binary coordinates join-consistency suffices and overlap agreement does not (`hex_join_glues`,
`eHex_not_realized`).
-/

namespace Cascade.Form.Glue.Windows.Examples

open JoinInterface Setoid

section General
variable {ι : Type*} {P V : Type} (U : ι → Set P)

/-- Window readings of a carrier with points `pt`. -/
def wr {S : Type} (pt : S → P → V) : ∀ i, S → (U i → V) := fun i s =>
  JoinDependency.res (V := fun _ => V) (U i) (pt s)

/-- Every reading in `e i` agrees on `U i ∩ U j` with some reading in `e j`.  For attainable families on a carrier
join-consistency implies this (`OverlapAgreement.overlapAgree_of_joinConsistent`), and not conversely
(`eHex_overlapAgree`, `eHex_not_realized`, `hex_join_glues`). -/
def OverlapAgree (e : ∀ i, Set (U i → V)) : Prop :=
  ∀ i j, ∀ a ∈ e i, ∃ b ∈ e j, ∀ p (hi : p ∈ U i) (hj : p ∈ U j), a ⟨p, hi⟩ = b ⟨p, hj⟩

variable {U}

theorem wr_eq_iff {S : Type} (pt : S → P → V) (k : ι) (s t : S) :
    wr U pt k s = wr U pt k t ↔ ∀ p, p ∈ U k → pt s p = pt t p :=
  ⟨fun h p hp => congrFun h ⟨p, hp⟩, fun h => funext fun p => h p p.2⟩

theorem overlapAgree_image_iff {S : Type} (pt : S → P → V) (G : ι → Set S) :
    OverlapAgree U (fun i => wr U pt i '' G i) ↔
      ∀ i j, ∀ s ∈ G i, ∃ t ∈ G j, ∀ p, p ∈ U i → p ∈ U j → pt s p = pt t p := by
  constructor
  · intro h i j s hs
    obtain ⟨b, ⟨t, ht, rfl⟩, hb⟩ := h i j _ ⟨s, hs, rfl⟩
    exact ⟨t, ht, fun p hi hj => hb p hi hj⟩
  · rintro h i j a ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst⟩ := h i j s hs
    exact ⟨wr U pt j t, ⟨t, ht, rfl⟩, fun p hi hj => hst p hi hj⟩

theorem mem_image_wr_iff {S : Type} (pt : S → P → V) (G : Set S) (k : ι) (s : S) :
    wr U pt k s ∈ wr U pt k '' G ↔ ∃ u ∈ G, ∀ p, p ∈ U k → pt u p = pt s p := by
  constructor
  · rintro ⟨u, hu, h⟩; exact ⟨u, hu, (wr_eq_iff ..).mp h⟩
  · rintro ⟨u, hu, h⟩; exact ⟨u, hu, (wr_eq_iff ..).mpr h⟩

theorem mem_CR_image_iff {S : Type} (pt : S → P → V) (G : ι → Set S) (s : S) :
    s ∈ CR (wr U pt) Set.univ (fun i => wr U pt i '' G i) ↔
      ∀ k, ∃ t ∈ G k, ∀ p, p ∈ U k → pt t p = pt s p := by
  constructor
  · intro h k
    obtain ⟨t, ht, hts⟩ := h k trivial
    exact ⟨t, ht, (wr_eq_iff ..).mp hts⟩
  · intro h k _
    obtain ⟨t, ht, hts⟩ := h k
    exact ⟨t, ht, (wr_eq_iff ..).mpr hts⟩

theorem realized_of_overlap_determines {S : Type} (pt : S → P → V)
    (hdet : ∀ k l (s t : S), (∀ p, p ∈ U k → p ∈ U l → pt s p = pt t p) → s = t)
    (e : ∀ i, Set (U i → V)) (hA : Attainable (wr U pt) Set.univ e) (hO : OverlapAgree U e) :
    RealizedOn (wr U pt) Set.univ e := by
  rw [realizedOn_iff hA]
  intro k _ s hs
  refine ⟨s, fun l _ => ?_, rfl⟩
  obtain ⟨b, hb, hab⟩ := hO k l _ hs
  obtain ⟨t, rfl⟩ := hA l trivial hb
  have hst := hdet k l s t fun p hk hl => hab p hk hl
  subst hst
  exact hb

end General

/-! ## The triangle windows `xy, yz, xz` on three binary coordinates -/

/-- `U 0 = {0,1}` (xy), `U 1 = {1,2}` (yz), `U 2 = {0,2}` (xz). -/
def Utri (i : Fin 3) : Set (Fin 3) := {p | p ≠ ![2, 0, 1] i}

/-- The full product `(Fin 2)^3`, enumerated. -/
def ptFull : Fin 8 → Fin 3 → Fin 2 :=
  ![![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]]

theorem ptFull_bijective : Function.Bijective ptFull := by
  constructor
  · intro a b h; revert a b h; decide
  · unfold Function.Surjective; decide

/-- Points with `x ≠ y`, `y ≠ z`, `x ≠ z` respectively. -/
def Gtri (i : Fin 3) : Set (Fin 8) :=
  {s | ![decide (ptFull s 0 ≠ ptFull s 1), decide (ptFull s 1 ≠ ptFull s 2),
        decide (ptFull s 0 ≠ ptFull s 2)] i = true}

/-- The family of `Gtri`: `xy = yz = xz = {01,10}`. -/
def eTri (i : Fin 3) : Set (Utri i → Fin 2) := wr Utri ptFull i '' Gtri i

theorem eTri_attainable : Attainable (wr Utri ptFull) Set.univ eTri := by
  rintro k - _ ⟨s, -, rfl⟩; exact ⟨s, rfl⟩

theorem eTri_overlapAgree : OverlapAgree Utri eTri :=
  (overlapAgree_image_iff ptFull Gtri).mpr (by unfold Gtri Utri; decide)

theorem eTri_CR_empty : CR (wr Utri ptFull) Set.univ eTri = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [show eTri = (fun i => wr Utri ptFull i '' Gtri i) from rfl, mem_CR_image_iff]
  revert s
  unfold Gtri Utri
  decide

theorem eTri_not_realized : ¬ RealizedOn (wr Utri ptFull) Set.univ eTri := by
  intro h
  have h0 := h 0 trivial
  rw [eTri_CR_empty, Set.image_empty] at h0
  have : wr Utri ptFull 0 2 ∈ eTri 0 := ⟨2, by unfold Gtri; decide, rfl⟩
  rw [← h0] at this
  exact this

/-- Shared coordinate of two distinct triangle windows. -/
def sharedTri : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 0], ![1, 0, 2], ![0, 2, 0]]

theorem tri_join_iff (k l : Fin 3) (hkl : k ≠ l) (s t : Fin 8) :
    joinSetoid (wr Utri ptFull) k l s t ↔ ptFull s (sharedTri k l) = ptFull t (sharedTri k l) := by
  apply joinSetoid_iff_of_class (fun s => ptFull s (sharedTri k l))
  · simp only [wr_eq_iff]; revert k l hkl; unfold Utri; decide
  · simp only [wr_eq_iff]; revert k l hkl; unfold Utri; decide
  · simp only [wr_eq_iff]; revert k l hkl; unfold Utri; decide

theorem sharedTri_symm : ∀ k l : Fin 3, sharedTri l k = sharedTri k l := by decide

theorem tri_aux : ∀ k l : Fin 3, k ≠ l → ∀ s : Fin 8,
    (∃ u : Fin 8, u ∈ Gtri k ∧ ∀ p : Fin 3, p ∈ Utri k → ptFull u p = ptFull s p) →
    ∃ t : Fin 8, (∃ u : Fin 8, u ∈ Gtri l ∧ ∀ p : Fin 3, p ∈ Utri l → ptFull u p = ptFull t p) ∧
      ptFull s (sharedTri k l) = ptFull t (sharedTri k l) := by
  unfold Gtri Utri
  decide

theorem eTri_joinConsistent : JoinConsistent (wr Utri ptFull) Set.univ eTri := by
  rintro k - l - hkl
  rw [jimg_eq_iff]
  constructor
  · intro s hs
    rw [eTri, mem_image_wr_iff] at hs
    obtain ⟨t, ⟨u, hu, hut⟩, hst⟩ := tri_aux k l hkl s (by simpa using hs)
    exact ⟨t, (mem_image_wr_iff ptFull _ l t).mpr ⟨u, hu, hut⟩, (tri_join_iff k l hkl s t).mpr hst⟩
  · intro t ht
    rw [eTri, mem_image_wr_iff] at ht
    obtain ⟨s, ⟨u, hu, hus⟩, hts⟩ := tri_aux l k (Ne.symm hkl) t (by simpa using ht)
    refine ⟨s, (mem_image_wr_iff ptFull _ k s).mpr ⟨u, hu, hus⟩, ?_⟩
    rw [sharedTri_symm] at hts
    exact (tri_join_iff k l hkl s t).mpr hts.symm

/-! ## Three windows on six binary coordinates -/

/-- `A = {0,1,2}`, `B = {2,3,4}`, `C = {4,5,0}`. -/
def wtab : Fin 3 → Fin 6 → Bool :=
  ![![true, true, true, false, false, false],
    ![false, false, true, true, true, false],
    ![true, false, false, false, true, true]]

def Uhex (i : Fin 3) : Set (Fin 6) := {p | wtab i p = true}

/-- `S = {(0,1,0,0,0,1), (1,0,0,1,0,1)}`. -/
def ptHex : Fin 2 → Fin 6 → Fin 2 := ![![0,1,0,0,0,1], ![1,0,0,1,0,1]]

/-- Chosen point per window: `A ↦ p`, `B ↦ q`, `C ↦ p`. -/
def chHex : Fin 3 → Fin 2 := ![0, 1, 0]

def Ghex (i : Fin 3) : Set (Fin 2) := {s | s = chHex i}

/-- The family `e_A = {A(p)}`, `e_B = {B(q)}`, `e_C = {C(p)}`. -/
def eHex (i : Fin 3) : Set (Uhex i → Fin 2) := wr Uhex ptHex i '' Ghex i

theorem eHex_attainable : Attainable (wr Uhex ptHex) Set.univ eHex := by
  rintro k - _ ⟨s, -, rfl⟩; exact ⟨s, rfl⟩

theorem eHex_overlapAgree : OverlapAgree Uhex eHex :=
  (overlapAgree_image_iff ptHex Ghex).mpr (by unfold Ghex Uhex; decide)

theorem eHex_CR_empty : CR (wr Uhex ptHex) Set.univ eHex = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [show eHex = (fun i => wr Uhex ptHex i '' Ghex i) from rfl, mem_CR_image_iff]
  revert s
  unfold Ghex Uhex
  decide

theorem eHex_not_realized : ¬ RealizedOn (wr Uhex ptHex) Set.univ eHex := by
  intro h
  have h0 := h 0 trivial
  rw [eHex_CR_empty, Set.image_empty] at h0
  have : wr Uhex ptHex 0 0 ∈ eHex 0 := ⟨0, rfl, rfl⟩
  rw [← h0] at this
  exact this

theorem hex_injective : ∀ k, Function.Injective (wr Uhex ptHex k) := by
  intro k s t h
  have := (wr_eq_iff ..).mp h
  revert s t
  revert k
  unfold Uhex
  decide

theorem hex_join_glues (e : ∀ i, Set (Uhex i → Fin 2))
    (hA : Attainable (wr Uhex ptHex) Set.univ e)
    (hJ : JoinConsistent (wr Uhex ptHex) Set.univ e) :
    RealizedOn (wr Uhex ptHex) Set.univ e :=
  realized_of_injective hex_injective e hA hJ

end Cascade.Form.Glue.Windows.Examples
