import Research.B030.JoinInterface
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Coordinate windows: overlap agreement against the join interface (B030, 4(b), 4(c))

Coordinates `P`, values `V`, windows `U i ⊆ P`; a carrier `S` with points `pt : S → P → V`;
the reading of window `i` is restriction `wr U pt i s = (pt s)|_{U i}`.
A family `e i ⊆ (U i → V)` *agrees on overlaps* if for all `i j` every `a ∈ e i` has some
`b ∈ e j` agreeing with it on `U i ∩ U j` (equivalently, the restrictions of `e i` and `e j`
to the overlap have the same image).
-/

namespace Research.B030.Windows

open Research.B030.JoinInterface Setoid

section General
variable {ι : Type*} {P V : Type} (U : ι → Set P)

/-- Window reading: restriction of a point to window `U i`. -/
def win (i : ι) (x : P → V) : U i → V := fun p => x p

/-- Window readings of a carrier with points `pt`. -/
def wr {S : Type} (pt : S → P → V) : ∀ i, S → (U i → V) := fun i s => win U i (pt s)

/-- Overlap agreement of a family of window-local sets. -/
def OverlapAgree (e : ∀ i, Set (U i → V)) : Prop :=
  ∀ i j, ∀ a ∈ e i, ∃ b ∈ e j, ∀ p (hi : p ∈ U i) (hj : p ∈ U j), a ⟨p, hi⟩ = b ⟨p, hj⟩

variable {U}

theorem win_eq_iff {i : ι} {x y : P → V} : win U i x = win U i y ↔ ∀ p ∈ U i, x p = y p :=
  ⟨fun h p hp => congrFun h ⟨p, hp⟩, fun h => funext fun p => h p p.2⟩

/-- Overlap agreement for families given as images of sets of points. -/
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
  · rintro ⟨u, hu, h⟩; exact ⟨u, hu, win_eq_iff.mp h⟩
  · rintro ⟨u, hu, h⟩; exact ⟨u, hu, win_eq_iff.mpr h⟩

theorem wr_eq_iff {S : Type} (pt : S → P → V) (k : ι) (s t : S) :
    wr U pt k s = wr U pt k t ↔ ∀ p, p ∈ U k → pt s p = pt t p := win_eq_iff

/-- Membership in `C(e)` for families given as images of sets of points. -/
theorem mem_CR_image_iff {S : Type} (pt : S → P → V) (G : ι → Set S) (s : S) :
    s ∈ CR (wr U pt) Set.univ (fun i => wr U pt i '' G i) ↔
      ∀ k, ∃ t ∈ G k, ∀ p, p ∈ U k → pt t p = pt s p := by
  constructor
  · intro h k
    obtain ⟨t, ht, hts⟩ := h k trivial
    exact ⟨t, ht, win_eq_iff.mp hts⟩
  · intro h k _
    obtain ⟨t, ht, hts⟩ := h k
    exact ⟨t, ht, win_eq_iff.mpr hts⟩

/-- If agreement of two points on any overlap `U k ∩ U l` forces equality, every attainable
overlap-agreeing family is realized. -/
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

/-- Injective readings make every ear step available. -/
theorem eliminable_insert_of_injective {S : Type} {ι : Type*} {L : ι → Type}
    {v : ∀ i, S → L i} (hinj : ∀ k, Function.Injective (v k)) {R : Set ι} {i j : ι}
    (hi : i ∉ R) (hj : j ∈ R) (hR : Eliminable v R) : Eliminable v (insert i R) := by
  have hbot : ∀ k, ker (v k) = ⊥ := fun k => by
    ext x y; rw [ker_def]; exact ⟨fun h => hinj k h, fun h => h ▸ rfl⟩
  have hRbot : kerOn v R = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← hbot j]
    exact iInf₂_le j hj
  refine Eliminable.step hi hj ?_ ?_ hR
  · rw [hRbot, hbot i, hbot j]
  · rw [hRbot, hbot i]; rfl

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

/-- As stated in the commission: points with `x ≠ y`, `y ≠ z`, `x = z` respectively. -/
def GtriStated (i : Fin 3) : Set (Fin 8) :=
  {s | ![decide (ptFull s 0 ≠ ptFull s 1), decide (ptFull s 1 ≠ ptFull s 2),
        decide (ptFull s 0 = ptFull s 2)] i = true}

/-- The family as stated: `xy = {01,10}`, `yz = {01,10}`, `xz = {00,11}`. -/
def eTriStated (i : Fin 3) : Set (Utri i → Fin 2) := wr Utri ptFull i '' GtriStated i

theorem eTriStated_attainable : Attainable (wr Utri ptFull) Set.univ eTriStated := by
  rintro k - _ ⟨s, -, rfl⟩; exact ⟨s, rfl⟩

/-- **4(c) as stated is false:** the stated family is realized on the full product
(`010` and `101` realize every value, since `x ≠ y` and `y ≠ z` force `x = z` in `Fin 2`). -/
theorem eTriStated_realized : RealizedOn (wr Utri ptFull) Set.univ eTriStated := by
  rw [realizedOn_iff eTriStated_attainable]
  rintro k - s hs
  rw [show eTriStated = (fun i => wr Utri ptFull i '' GtriStated i) from rfl] at hs ⊢
  rw [mem_image_wr_iff] at hs
  simp only [mem_CR_image_iff, wr_eq_iff]
  revert hs
  revert s
  revert k
  unfold GtriStated Utri
  decide

/-- Corrected triangle: points with `x ≠ y`, `y ≠ z`, `x ≠ z` respectively. -/
def Gtri (i : Fin 3) : Set (Fin 8) :=
  {s | ![decide (ptFull s 0 ≠ ptFull s 1), decide (ptFull s 1 ≠ ptFull s 2),
        decide (ptFull s 0 ≠ ptFull s 2)] i = true}

/-- The corrected triangle family: `xy = yz = xz = {01,10}`. -/
def eTri (i : Fin 3) : Set (Utri i → Fin 2) := wr Utri ptFull i '' Gtri i

/-- The family is attainable. -/
theorem eTri_attainable : Attainable (wr Utri ptFull) Set.univ eTri := by
  rintro k - _ ⟨s, -, rfl⟩; exact ⟨s, rfl⟩

/-- **4(c), corrected:** the triangle family agrees on every coordinate overlap. -/
theorem eTri_overlapAgree : OverlapAgree Utri eTri :=
  (overlapAgree_image_iff ptFull Gtri).mpr (by unfold Gtri Utri; decide)

/-- **4(c), corrected:** yet `C(e)` is empty on the full product. -/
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

/-- On the full product the join interface of two triangle windows is the kernel of their
shared coordinate. -/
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

/-- **4(c), corrected:** the family is also join-consistent; so on the full product
join-consistency does not imply realization (the triangle is a cycle). -/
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

/-- The diagonal `{000, 111}`. -/
def ptDiag : Fin 2 → Fin 3 → Fin 2 := fun s _ => s

/-- **4(c), diagonal:** every attainable overlap-agreeing family is realized. -/
theorem diag_overlap_glues (e : ∀ i, Set (Utri i → Fin 2))
    (hA : Attainable (wr Utri ptDiag) Set.univ e) (hO : OverlapAgree Utri e) :
    RealizedOn (wr Utri ptDiag) Set.univ e :=
  realized_of_overlap_determines ptDiag (by unfold Utri ptDiag; decide) e hA hO

theorem diag_injective : ∀ k, Function.Injective (wr Utri ptDiag k) := by
  intro k s t h
  have := win_eq_iff.mp h
  revert s t
  revert k
  unfold Utri ptDiag
  decide

/-- The diagonal is eliminable down to one reading (`xy`, then `yz`, then `xz`). -/
theorem diag_eliminable : Eliminable (wr Utri ptDiag) (Set.univ : Set (Fin 3)) := by
  have hU : (Set.univ : Set (Fin 3)) = insert 0 (insert 1 {2}) := by
    ext x; fin_cases x <;> simp
  rw [hU]
  refine eliminable_insert_of_injective diag_injective (j := 1) (by simp) (by simp) ?_
  exact eliminable_insert_of_injective diag_injective (j := 2) (by simp) (by simp)
    (Eliminable.single 2)

/-- **4(c), diagonal, join form:** every attainable join-consistent family is realized, via the
ear-elimination corollary. -/
theorem diag_join_glues (e : ∀ i, Set (Utri i → Fin 2))
    (hA : Attainable (wr Utri ptDiag) Set.univ e)
    (hJ : JoinConsistent (wr Utri ptDiag) Set.univ e) :
    RealizedOn (wr Utri ptDiag) Set.univ e :=
  realizedOn_of_eliminable diag_eliminable e hA hJ

/-! ## 4(b): three windows on six binary coordinates -/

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

/-- **4(b):** the family agrees on all coordinate overlaps. -/
theorem eHex_overlapAgree : OverlapAgree Uhex eHex :=
  (overlapAgree_image_iff ptHex Ghex).mpr (by unfold Ghex Uhex; decide)

/-- **4(b):** but `C(e)` is empty. -/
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
  have := win_eq_iff.mp h
  revert s t
  revert k
  unfold Uhex
  decide

/-- **4(b):** every attainable join-consistent family is realized (the readings are injective
on `S`, so the join interfaces are discrete). -/
theorem hex_join_glues (e : ∀ i, Set (Uhex i → Fin 2))
    (hA : Attainable (wr Uhex ptHex) Set.univ e)
    (hJ : JoinConsistent (wr Uhex ptHex) Set.univ e) :
    RealizedOn (wr Uhex ptHex) Set.univ e :=
  realized_of_injective hex_injective e hA hJ

end Research.B030.Windows
