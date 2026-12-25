import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# Naming a good bay from partial patterns

A case assigns one bit to each bay. A plan reads at most `k` bits, choosing each bay from earlier replies, then names
one bay, and succeeds if the bit there is `true`. The record at order `d` holds, for every set of at most `d` bays, the
patterns that occur on it. Cases, records and plans are those of `Cascade.Records.PoolingCertificates` with Boolean
values.

Records of order `k + 1` determine whether a plan exists (`canName_iff`) and, if there are at least `k + 2` bays,
records of order `k` do not (`sharp`). A plan exists for a nonempty family iff at most `k + 1` fixed bays include a
`true` one in every case (`canName_iff_hits`). With more than `k` bays, even whether every case has a `true` bay is not
determined by the records of order `k` (`existence_gap`).
-/

namespace Cascade.Records.PoolingCertificates.PartialMatchings

open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {I : Type}

/-- Some plan with at most `k` reads names a `true` bay in every case of `F`. -/
def CanName (k : ℕ) (F : Family I Bool) : Prop := ∃ p : Tree I Bool I, p.Within Set.univ k ∧ Wins bay p F

theorem canName_iff {k : ℕ} {F G : Family I Bool} (h : Same (k + 1) F G) :
    CanName k F ↔ CanName k G :=
  exists_congr fun _ => and_congr_right
    (wins_iff_of_le (B := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) h)

def SomeIn (s : Finset I) : Family I Bool := fun x => ∃ i ∈ s, x i = true

def HasSurvivor : Family I Bool := fun x => ∃ i, x i = true

theorem someIn_has (s : Finset I) (x : Case I Bool) (hx : SomeIn s x) :
    HasSurvivor x := by
  obtain ⟨i, _, hi⟩ := hx
  exact ⟨i, hi⟩

theorem cover_someIn {k : ℕ} (F : Family I Bool) {s : Finset I} (hs : k < s.card) :
    Covers k F (SomeIn s) := by
  classical
  intro x _ t ht
  obtain ⟨i, hi, hit⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt ht hs)
  refine ⟨fun j => if j = i then true else x j, ⟨i, hi, by simp⟩, ?_⟩
  intro j hj
  have hji : j ≠ i := by
    intro he
    exact hit (he ▸ hj)
  simp [hji]

theorem canName_someIn (k : ℕ) (s : Finset I) (hne : s.Nonempty) (hs : s.card ≤ k + 1) :
    CanName k (SomeIn s) := by
  classical
  have one : ∀ d : ℕ, ∀ a : Finset I, a.card = 1 → CanName d (SomeIn a) := by
    intro d a ha
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ha
    refine ⟨.done i, trivial, ?_⟩
    intro x hx
    simpa [SomeIn, Succeeds, run, Tree.run] using hx
  induction k generalizing s with
  | zero =>
    have := Finset.card_pos.mpr hne
    exact one _ s (by omega)
  | succ k ih =>
    have hpos := Finset.card_pos.mpr hne
    by_cases ho : s.card = 1
    · exact one _ s ho
    obtain ⟨i, hi⟩ := hne
    have hcard := Finset.card_erase_of_mem hi
    obtain ⟨p, hw, hp⟩ := ih (s.erase i) (Finset.card_pos.mp (by omega)) (by omega)
    refine ⟨.ask i (fun b => if b then .done i else p), ⟨trivial, by rintro (_ | _); exacts [hw, trivial]⟩, ?_⟩
    intro x hx
    cases he : x i with
    | true => simp [Succeeds, run, Tree.run, he]
    | false =>
      simp only [Succeeds, run, Tree.run, he, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hj, htrue⟩ := hx
      have hne : j ≠ i := by
        intro eq
        subst j
        simp [he] at htrue
      exact hp x ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, htrue⟩

theorem canName_iff_hits {k : ℕ} {F : Family I Bool} (hF : ∃ x, F x) :
    CanName k F ↔ ∃ s : Finset I, s.card ≤ k + 1 ∧ ∀ x, F x → SomeIn s x := by
  classical
  constructor
  · rintro ⟨p, hw, hp⟩
    obtain ⟨s, hs, hmem, cert⟩ := path_certificate hw (fun _ => false)
    refine ⟨s, hs, ?_⟩
    intro x hx
    by_contra hn
    have ha : ∀ i ∈ s, false = x i := by
      intro i hi
      cases he : x i with
      | false => rfl
      | true => exact (hn ⟨i, hi, he⟩).elim
    exact Bool.false_ne_true ((ha _ hmem).trans (cert x ha ▸ hp x hx))
  · rintro ⟨s, hs, hit⟩
    obtain ⟨x, hx⟩ := hF
    obtain ⟨i, hi, _⟩ := hit x hx
    obtain ⟨p, hw, hp⟩ := canName_someIn k s ⟨i, hi⟩ hs
    exact ⟨p, hw, fun y hy => hp y (hit y hy)⟩

theorem cannotName_all {k : ℕ} (t : Finset I) (ht : k + 1 < t.card) :
    ¬ CanName k (HasSurvivor (I := I)) := by
  classical
  rintro ⟨p, hw, hp⟩
  obtain ⟨s, hs, hmem, cert⟩ := path_certificate hw (fun _ => false)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hs ht)
  let y : Case I Bool := fun j => decide (j = i)
  have hy : HasSurvivor y := ⟨i, by simp [y]⟩
  have ha : ∀ j ∈ s, false = y j := by
    intro j hj
    have hji : j ≠ i := by
      intro he
      exact hi (he ▸ hj)
    simp [y, hji]
  exact Bool.false_ne_true ((ha _ hmem).trans (cert y ha ▸ hp y hy))

theorem sharp {k : ℕ} (s t : Finset I) (hs : s.card = k + 1) (ht : k + 1 < t.card) :
    Same k (SomeIn s) HasSurvivor ∧
    CanName k (SomeIn s) ∧ ¬ CanName k (HasSurvivor (I := I)) := by
  refine ⟨⟨?_, cover_someIn _ (by omega)⟩, canName_someIn k s (Finset.card_pos.mp (by omega)) (by omega),
    cannotName_all t ht⟩
  exact fun x hx _ _ => ⟨x, someIn_has s x hx, fun _ _ => rfl⟩

theorem existence_gap {k : ℕ} (s : Finset I) (hs : k < s.card) :
    Same k (SomeIn s) (fun _ => True) ∧
    (∀ x, SomeIn s x → HasSurvivor x) ∧
    ¬ (∀ x : Case I Bool, True → HasSurvivor x) := by
  refine ⟨⟨?_, cover_someIn _ hs⟩, someIn_has s, ?_⟩
  · exact fun x _ _ _ => ⟨x, trivial, fun _ _ => rfl⟩
  · intro h
    obtain ⟨i, hi⟩ := h (fun _ => false) trivial
    exact Bool.false_ne_true hi

end Cascade.Records.PoolingCertificates.PartialMatchings
