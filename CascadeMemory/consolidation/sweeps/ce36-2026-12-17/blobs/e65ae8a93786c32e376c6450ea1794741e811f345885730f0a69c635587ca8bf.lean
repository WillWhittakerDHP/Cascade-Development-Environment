import Mathlib.Data.Finset.Card

/-!
# Naming a continuing component from partial matchings

A case assigns one bit to each bay. Its bit records which of the two
complete local bijections occurred. A plan reads at most k individual
bits, choosing each bay from earlier replies, then names one bay.
The name succeeds if the old duty pump there is still on duty.

The record at order d retains the possible simultaneous assignments on
every set of at most d bays. It contains no frequencies. The order is
a bound on the size of one pattern, not on the size of the record.
-/

namespace PoolingChoices

variable {I : Type}

abbrev Case (I : Type) := I → Bool
abbrev Family (I : Type) := Case I → Prop

def Covers (d : ℕ) (F G : Family I) : Prop :=
  ∀ x, F x → ∀ s : Finset I, s.card ≤ d →
    ∃ y, G y ∧ ∀ i ∈ s, x i = y i

def Same (d : ℕ) (F G : Family I) : Prop :=
  Covers d F G ∧ Covers d G F

inductive Plan (I : Type) : ℕ → Type
  | name {k : ℕ} (i : I) : Plan I k
  | read {k : ℕ} (i : I) (next : Bool → Plan I k) : Plan I (k + 1)

def run {k : ℕ} (p : Plan I k) (x : Case I) : I :=
  match p with
  | .name i => i
  | .read i next => run (next (x i)) x

def Wins {k : ℕ} (p : Plan I k) (F : Family I) : Prop :=
  ∀ x, F x → x (run p x) = true

def CanName (k : ℕ) (F : Family I) : Prop := ∃ p : Plan I k, Wins p F

/-- The observed path together with its final choice fixes success or failure. -/
theorem path_certificate {k : ℕ} (p : Plan I k) (x : Case I) :
    ∃ s : Finset I, s.card ≤ k + 1 ∧
      ∀ y : Case I, (∀ i ∈ s, x i = y i) → x (run p x) = y (run p y) := by
  classical
  induction p with
  | name i =>
    refine ⟨{i}, by simp, ?_⟩
    intro y agree
    exact agree i (by simp)
  | @read k i next ih =>
    obtain ⟨s, hs, cert⟩ := ih (x i)
    refine ⟨insert i s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
    intro y agree
    have he := agree i (Finset.mem_insert_self i s)
    simp only [run, ← he]
    exact cert y (fun j hj => agree j (Finset.mem_insert_of_mem hj))

theorem wins_of_cover {k : ℕ} {F G : Family I} {p : Plan I k}
    (h : Covers (k + 1) F G) (w : Wins p G) : Wins p F := by
  intro x hx
  obtain ⟨s, hs, cert⟩ := path_certificate p x
  obtain ⟨y, hy, ha⟩ := h x hx s hs
  exact (cert y ha).trans (w y hy)

/-- All winning plans, including adaptive plans, are preserved. -/
theorem wins_iff {k : ℕ} {F G : Family I} (h : Same (k + 1) F G)
    (p : Plan I k) : Wins p F ↔ Wins p G :=
  ⟨wins_of_cover h.2, wins_of_cover h.1⟩

theorem canName_iff {k : ℕ} {F G : Family I} (h : Same (k + 1) F G) :
    CanName k F ↔ CanName k G :=
  exists_congr (wins_iff h)

def SomeIn (s : Finset I) : Family I := fun x => ∃ i ∈ s, x i = true

def HasSurvivor : Family I := fun x => ∃ i, x i = true

theorem someIn_has (s : Finset I) (x : Case I) (hx : SomeIn s x) :
    HasSurvivor x := by
  obtain ⟨i, _, hi⟩ := hx
  exact ⟨i, hi⟩

theorem outside {s t : Finset I} (h : t.card < s.card) :
    ∃ i ∈ s, i ∉ t := by
  classical
  by_contra! hn
  exact (Nat.not_le.mpr h) (Finset.card_le_card (show s ⊆ t from fun i hi => hn i hi))

/-- Every partial pattern with fewer than |s| entries extends to a case
    with a survivor in s. -/
theorem cover_someIn {k : ℕ} (F : Family I) {s : Finset I} (hs : k < s.card) :
    Covers k F (SomeIn s) := by
  classical
  intro x _ t ht
  obtain ⟨i, hi, hit⟩ := outside (lt_of_le_of_lt ht hs)
  refine ⟨fun j => if j = i then true else x j, ⟨i, hi, by simp⟩, ?_⟩
  intro j hj
  have hji : j ≠ i := by
    intro he
    exact hit (he ▸ hj)
  simp [hji]

/-- With a known survivor among at most k + 1 candidates, k reads suffice. -/
theorem canName_someIn (k : ℕ) (s : Finset I) (hne : s.Nonempty) (hs : s.card ≤ k + 1) :
    CanName k (SomeIn s) := by
  classical
  have one : ∀ d : ℕ, ∀ a : Finset I, a.card = 1 → CanName d (SomeIn a) := by
    intro d a ha
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ha
    refine ⟨.name i, ?_⟩
    intro x hx
    simpa [SomeIn, run] using hx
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
    obtain ⟨p, hp⟩ := ih (s.erase i) (Finset.card_pos.mp (by omega)) (by omega)
    refine ⟨.read i (fun b => if b then .name i else p), ?_⟩
    intro x hx
    cases he : x i with
    | true => simp [run, he]
    | false =>
      simp only [run, he, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hj, htrue⟩ := hx
      have hne : j ≠ i := by
        intro eq
        subst j
        simp [he] at htrue
      exact hp x ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, htrue⟩

/-- Direct inspections give a transversal criterion. A successful strategy
    exists exactly when at most k + 1 fixed bays hit every survivor set.
    Its all-negative branch gives the list, even if that branch never occurs. -/
theorem canName_iff_hits {k : ℕ} {F : Family I} (hF : ∃ x, F x) :
    CanName k F ↔ ∃ s : Finset I, s.card ≤ k + 1 ∧ ∀ x, F x → SomeIn s x := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, cert⟩ := path_certificate p (fun _ => false)
    refine ⟨s, hs, ?_⟩
    intro x hx
    by_contra hn
    have ha : ∀ i ∈ s, false = x i := by
      intro i hi
      cases he : x i with
      | false => rfl
      | true => exact (hn ⟨i, hi, he⟩).elim
    exact Bool.false_ne_true ((cert x ha).trans (hp x hx))
  · rintro ⟨s, hs, hit⟩
    obtain ⟨x, hx⟩ := hF
    obtain ⟨i, hi, _⟩ := hit x hx
    obtain ⟨p, hp⟩ := canName_someIn k s ⟨i, hi⟩ hs
    exact ⟨p, fun y hy => hp y (hit y hy)⟩

/-- Against all nonempty survivor sets, the all-negative path leaves
    a possible survivor outside both the inspections and the final guess. -/
theorem cannotName_all {k : ℕ} (t : Finset I) (ht : k + 1 < t.card) :
    ¬ CanName k (HasSurvivor (I := I)) := by
  classical
  rintro ⟨p, hp⟩
  obtain ⟨s, hs, cert⟩ := path_certificate p (fun _ => false)
  obtain ⟨i, _, hi⟩ := outside (lt_of_le_of_lt hs ht)
  let y : Case I := fun j => decide (j = i)
  have hy : HasSurvivor y := ⟨i, by simp [y]⟩
  have hf := cert y (by
    intro j hj
    have hji : j ≠ i := by
      intro he
      exact hi (he ▸ hj)
    simp [y, hji])
  exact Bool.false_ne_true (hf.trans (hp y hy))

/-- Sharp even for the existence of a plan and with a survivor promised
    in every case of both families. Take s of size k + 1 and t of size k + 2. -/
theorem sharp {k : ℕ} (s t : Finset I) (hs : s.card = k + 1) (ht : k + 1 < t.card) :
    Same k (SomeIn s) HasSurvivor ∧
    CanName k (SomeIn s) ∧ ¬ CanName k (HasSurvivor (I := I)) := by
  refine ⟨⟨?_, cover_someIn _ (by omega)⟩, canName_someIn k s (Finset.card_pos.mp (by omega)) (by omega),
    cannotName_all t ht⟩
  exact fun x hx _ _ => ⟨x, someIn_has s x hx, fun _ _ => rfl⟩

/-- Even certain existence alone can require the full joint record.
    Both families have every partial pattern of size less than |s|. -/
theorem existence_gap {k : ℕ} (s : Finset I) (hs : k < s.card) :
    Same k (SomeIn s) (fun _ => True) ∧
    (∀ x, SomeIn s x → HasSurvivor x) ∧
    ¬ (∀ x : Case I, True → HasSurvivor x) := by
  refine ⟨⟨?_, cover_someIn _ hs⟩, someIn_has s, ?_⟩
  · exact fun x _ _ _ => ⟨x, trivial, fun _ _ => rfl⟩
  · intro h
    obtain ⟨i, hi⟩ := h (fun _ => false) trivial
    exact Bool.false_ne_true hi

end PoolingChoices
