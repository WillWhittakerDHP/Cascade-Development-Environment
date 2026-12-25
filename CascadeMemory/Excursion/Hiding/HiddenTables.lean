import CascadeMemory.Excursion.Hiding.PortTable

/-!
# Tables of passages with hidden intermediates

Cutting a walk at its visible vertices replaces it, weight for weight, by passages whose intermediate vertices are
all hidden (`wsteps_iff_through`).  So a relation between lengths that contains `(0, 0)` and is closed under addition
carries over from the passages of length at most `L` to the walks of length at most `L` (`transport_through`).
For a part with positive weights, the table of the least weights up to `L` of such
passages, closed under walks, gives the bounded port observations up to `L` (`portBound_iff_table`), but not the exact
lengths: with edges `0 → 1`, `0 → 2 → 1` and `2` hidden, the table holds only the direct edge and misses the walk of
length two (`exact_length_lost`).  When edges change in time, the table on dated vertices is exact in the same sense
(`portBound_iff_table_dated`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.HiddenTables

open Cascade.Excursion Passage Interfaces

variable {V : Type} {P : WRel V} {Vis : V → Prop}

/-- Nonempty walks of `P` between visible vertices whose intermediate vertices are all hidden. -/
def Through (P : WRel V) (Vis : V → Prop) : WRel V := fun k x y =>
  Vis x ∧ Vis y ∧ ∃ i m j, k = i + j ∧ WSteps (fun n u v => P n u v ∧ ¬ Vis v) i x m ∧ P j m y

/-- The least weights of such walks, where they are at most `L`. -/
def table (P : WRel V) (Vis : V → Prop) (L : ℕ) : WRel V := fun w x y =>
  w ≤ L ∧ IsLeast {k | Through P Vis k x y} w

theorem through_walk {k : ℕ} {x y : V} (h : Through P Vis k x y) : WSteps P k x y := by
  obtain ⟨-, -, i, m, j, rfl, w, e⟩ := h
  exact (w.mono fun _ _ _ h => h.1).append (single e)

theorem wsteps_iff_through {k : ℕ} {s t : V} (hs : Vis s) (ht : Vis t) :
    WSteps P k s t ↔ WSteps (Through P Vis) k s t := by
  refine ⟨fun w => ?_, flatten fun _ _ _ => through_walk⟩
  suffices (Vis s → WSteps (Through P Vis) k s t) ∧ (¬ Vis s → ∃ i m j f r, k = i + j + r ∧ Vis f ∧
      WSteps (fun n u v => P n u v ∧ ¬ Vis v) i s m ∧ P j m f ∧ WSteps (Through P Vis) r f t) from this.1 hs
  clear hs
  induction w with
  | nil a => exact ⟨fun _ => .nil a, fun h => absurd ht h⟩
  | @cons j k a m b e _ ih =>
    by_cases hm : Vis m
    · have w' := (ih ht).1 hm
      exact ⟨fun ha => .cons ⟨ha, hm, 0, a, j, (Nat.zero_add j).symm, .nil a, e⟩ w',
        fun _ => ⟨0, a, j, m, k, by omega, hm, .nil a, e, w'⟩⟩
    · obtain ⟨i, n, j', f, r, rfl, hf, w', e', rest⟩ := (ih ht).2 hm
      have w'' := WSteps.cons (F := fun n u v => P n u v ∧ ¬ Vis v) ⟨e, hm⟩ w'
      refine ⟨fun ha => ?_, fun _ => ⟨j + i, n, j', f, r, by omega, hf, w'', e', rest⟩⟩
      have := WSteps.cons (F := Through P Vis) ⟨ha, hf, j + i, n, j', rfl, w'', e'⟩ rest
      rwa [show j + i + j' + r = j + (i + j' + r) by omega] at this

private theorem capped {F : WRel V} {L k : ℕ} {a b : V} (w : WSteps F k a b) (hk : k ≤ L) :
    WSteps (fun j x y => F j x y ∧ j ≤ L) k a b := by
  induction w with
  | nil a => exact .nil a
  | cons e _ ih => exact .cons ⟨e, by omega⟩ (ih (by omega))

theorem transport_through (M : AddSubmonoid (ℕ × ℕ)) {F : WRel V} {L : ℕ}
    (h : ∀ j x y, j ≤ L → Through P Vis j x y → ∃ j', (j, j') ∈ M ∧ WSteps F j' x y) {k : ℕ} {s t : V}
    (hs : Vis s) (ht : Vis t) (hk : k ≤ L) (w : WSteps P k s t) : ∃ k', (k, k') ∈ M ∧ WSteps F k' s t :=
  transport M (fun j x y e => h j x y e.2 e.1) (capped ((wsteps_iff_through hs ht).1 w) hk)

theorem portBound_iff_table (hP : Pos P) {L : ℕ} {s t : V} (hs : Vis s) (ht : Vis t) :
    portBound P Vis s t L ↔ ∃ w, 1 ≤ w ∧ w ≤ L ∧ WSteps (table P Vis L) w s t := by
  constructor
  · rintro ⟨k, h1, hL, h⟩
    have hpos : Pos (table P Vis L) := by
      rintro w x y ⟨-, ⟨-, -, i, m, j, rfl, -, e⟩, -⟩
      have := hP j m y e
      omega
    obtain ⟨w, hw, h'⟩ := transport (G := table P Vis L) noLonger
      (fun j x y (h : Through P Vis j x y ∧ j ≤ L) => by
        classical
        have hj : ∃ n, Through P Vis n x y := ⟨j, h.1⟩
        have hm := Nat.find_min' hj h.1
        have ht : table P Vis L (Nat.find hj) x y :=
          ⟨hm.trans h.2, Nat.find_spec hj, fun n hn => Nat.find_min' hj hn⟩
        exact ⟨Nat.find hj, ⟨hm, fun _ => hpos _ _ _ ht⟩, single ht⟩)
      (capped ((wsteps_iff_through hs ht).1 (trav_walk h)) hL)
    exact ⟨w, hw.2 h1, hw.1.trans hL, h'⟩
  · rintro ⟨w, h1, hL, h⟩
    exact ⟨w, h1, hL, trav_of_walk hs ht h1 (flatten (fun _ _ _ e => through_walk e.2.1) h)⟩

/-- The part on dated vertices: an edge of weight `k` present at date `i` leads from date `i` to date `i + k`. -/
def dated (E : ℕ → WRel V) : WRel (V × ℕ) := fun k x y => E x.2 k x.1 y.1 ∧ y.2 = x.2 + k

theorem portBound_iff_table_dated {E : ℕ → WRel V} (hE : ∀ i, Pos (E i)) {L : ℕ} {s t : V × ℕ} (hs : Vis s.1)
    (ht : Vis t.1) : portBound (dated E) (Vis ·.1) s t L ↔
      ∃ w, 1 ≤ w ∧ w ≤ L ∧ WSteps (table (dated E) (Vis ·.1) L) w s t :=
  portBound_iff_table (fun k _ _ h => hE _ k _ _ h.1) hs ht

theorem exact_length_lost :
    let es := [Combined.ge 0 1, Combined.ge 0 2, Combined.ge 2 1]
    Combined.summary 3 es (· == 2) 2 = [(0, 1, 1)] ∧ Ops.CWalk (Combined.ER 3 es) 2 0 1 ∧
      ¬ Combined.SW (Combined.summary 3 es (· == 2) 2) 2 0 1 := by
  intro es
  have h : Combined.summary 3 es (· == 2) 2 = [(0, 1, 1)] := by decide
  refine ⟨h, .cons (m := 2) ⟨by decide, by decide⟩ (.cons (m := 1) ⟨by decide, by decide⟩ (.nil 1)), ?_⟩
  rw [h]
  intro w
  generalize hk : 2 = k at w
  cases w with
  | cons e w =>
    simp only [List.mem_singleton, Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    cases w with
    | nil => omega
    | cons e _ => simp at e

end Cascade.Excursion.Hiding.HiddenTables
