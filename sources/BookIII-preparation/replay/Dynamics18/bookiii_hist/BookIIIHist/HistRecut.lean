import ASIDyn.Dynamics04.Math.Recut
import ASIDyn.Dynamics14.Math.Instants
import BookIII.History.Joints

/-!
# Cascade.Port.Recut — the Dynamics04/Dynamics02 recut equivalence against Book III's cuts (row G14c)

Checked against the UNCHANGED historical tree (`current/replay/Dynamics18`) with the Book III replay copies
`BookIII.Draft.History`, `BookIII.History.Cuts`, `BookIII.History.Joints`.  No `sorry`, no new axiom.

Uses the real declarations on both sides:

* older side: `SegWord`, `cuts`, `endT`, `Carries`, `Refines`, `carries_restrict`, `refines_endT`,
  `realizes_refines_iff` (Dynamics02), `EvCarry`, `EvJoin`, `EvJoin.carry`, `evCarry_recut` (Dynamics04);
* Book III side: `Hist`, `Hist.Visits`, `Hist.stepList`, `Hist.append` (Dynamics13/14 data),
  `BookIII.History.visits_append_iff`, `append_stepList`, `Cascade.History.exact_cut_iff`, `InsideSegment`,
  `Cascade.History.pieces`.

## What is proved

The older recut theory is about PROPOSITIONS at fixed presents (a word and each subdivision have the same
realizations / the same `EvJoin` through the same four presents).  Book III's cuts are about history DATA.
The bridge is the history of a carrier, `carrierHist`: one `Hist.seg` per cell of the word.

1. `carrierHist_visits`, `carrierHist_stepList`, `carrierHist_pieces`: the carrier history of a word visits
   exactly `g t` at each `t` of the span, has no occurrence, and has one piece per cell.
2. **Direction (recut ⇒ the 14.2 invariants)** `recut_same_visits`: for `Refines a w' w` the carrier histories
   of `w'` and `w` (same carrier, `carries_restrict`) visit the same presents and have the same step list;
   `recut_pieces`: they are different data whenever the number of cells differs.
3. **Equivalence** `exact_cut_iff_listed_cut`: the carrier history of `w` decomposes EXACTLY at `t`
   (`h₁.append h₂ = h`) iff `t` is in the span and is the start or a LISTED cut of `w`.
4. **Every time cut is an exact cut of a recut** `recut_then_exact_cut`: for every `t` of the span there is a
   subdivision `w'` of `w` whose carrier history has the visits and step list of the original and decomposes
   exactly at `t`, through the present `g t`.  So Book III's refined cut (draft 14.2) is "recut, then cut
   exactly at a listed cut".
5. **Separation** `recut_equivalent_not_exact`: strictly inside a cell the original presentation has NO exact
   decomposition although a subdivision with that cut has exactly the same realizations
   (`realizes_refines_iff`).  `track_separation` is a concrete instance on the historical `trackDyn id`.
6. **With one event** `evHist`, `evHist_stepList`, `evHist_visits`, `evCarry_recut_hist`, `evJoin_recut_hist`:
   the history of an `EvCarry` has the single occurrence `⟨b, o, g b, g' b⟩`; recutting either block
   (`evCarry_recut`) keeps its visits and its step list; `evHist_joint_exact`: in every presentation the cut at
   the event is exact, through the same present before the event.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cascade.Port.Recut

open ASIMath ASIMath.Inquiry ASIMath.Dynamics ASIMath.TimedInput
open ASIMath.Dynamics.TimeSubdivision ASIMath.Dynamics.EventAssembly

noncomputable section

variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}

/-! ## The history of a carrier -/

theorem carries_cons {g : ℝ → V} {a b : ℝ} {q : ℝ → K} {w : SegWord K} :
    Carries D π g a ((b, q) :: w) ↔
      a ≤ b ∧ D.L.Adm a b g ∧ Agree a b (fun t => π (g t)) q ∧ Carries D π g b w := Iff.rfl

/-- **The event-free history of a carrier**: one segment per cell of the word, every segment the same
behaviour `g`. -/
def carrierHist (g : ℝ → V) : (w : SegWord K) → (a : ℝ) → Carries D π g a w →
    Hist D Ev a (endT a w) (g a) (g (endT a w))
  | [], a, h => Hist.done a (g a) h
  | (b, _) :: w, _, h =>
      Hist.seg g (carries_cons.1 h).1 (carries_cons.1 h).2.1 rfl
        (carrierHist g w b (carries_cons.1 h).2.2.2)

/-- A carrier history has no occurrence. -/
theorem carrierHist_stepList (g : ℝ → V) : ∀ (w : SegWord K) (a : ℝ) (h : Carries D π g a w),
    (carrierHist (Ev := Ev) g w a h).stepList = []
  | [], _, _ => rfl
  | (b, _) :: w, _, h => carrierHist_stepList g w b (carries_cons.1 h).2.2.2

/-- A carrier history has one piece per cell of the word. -/
theorem carrierHist_pieces (g : ℝ → V) : ∀ (w : SegWord K) (a : ℝ) (h : Carries D π g a w),
    Cascade.History.pieces (carrierHist (Ev := Ev) g w a h) = w.length
  | [], _, _ => rfl
  | (b, _) :: w, _, h =>
      congrArg (· + 1) (carrierHist_pieces g w b (carries_cons.1 h).2.2.2)

/-- **What a carrier history visits**: at each instant of the span, the carrier's present there. -/
theorem carrierHist_visits (g : ℝ → V) : ∀ (w : SegWord K) (a : ℝ) (h : Carries D π g a w) (t : ℝ) (x : V),
    (carrierHist (Ev := Ev) g w a h).Visits t x ↔ a ≤ t ∧ t ≤ endT a w ∧ x = g t
  | [], a, _, t, x => by
      show (t = a ∧ x = g a) ↔ (a ≤ t ∧ t ≤ a ∧ x = g t)
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨le_refl _, le_refl _, rfl⟩
      · rintro ⟨h1, h2, e⟩
        have e' : t = a := le_antisymm h2 h1
        subst e'
        exact ⟨rfl, e⟩
  | (b, q) :: w, a, h, t, x => by
      have hc := carries_cons.1 h
      have ih := carrierHist_visits g w b hc.2.2.2 t x
      have hbe : b ≤ endT b w := carries_le_endT hc.2.2.2
      show ((a ≤ t ∧ t ≤ b ∧ x = g t) ∨ (carrierHist (Ev := Ev) g w b hc.2.2.2).Visits t x) ↔
        (a ≤ t ∧ t ≤ endT b w ∧ x = g t)
      rw [ih]
      constructor
      · rintro (⟨h1, h2, e⟩ | ⟨h1, h2, e⟩)
        · exact ⟨h1, le_trans h2 hbe, e⟩
        · exact ⟨le_trans hc.1 h1, h2, e⟩
      · rintro ⟨h1, h2, e⟩
        rcases le_total t b with htb | hbt
        · exact Or.inl ⟨h1, htb, e⟩
        · exact Or.inr ⟨hbt, h2, e⟩

/-! ## Direction: a recut has the visits and the occurrences of the original (the 14.2 invariants) -/

/-- **Recutting changes neither the visits nor the step list.**  For a subdivision `w'` of `w`, the carrier
history of `w'` (the SAME carrier, by the older `carries_restrict`) visits exactly what the carrier history of
`w` visits and has the same occurrences.  These are the two invariants in the conclusion of the draft's 14.2
(`BookIII.History.exists_cut`). -/
theorem recut_same_visits {g : ℝ → V} {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w)
    (h : Carries D π g a w) :
    (∀ t x, (carrierHist (Ev := Ev) g w' a (carries_restrict hr h)).Visits t x ↔
        (carrierHist (Ev := Ev) g w a h).Visits t x) ∧
      (carrierHist (Ev := Ev) g w' a (carries_restrict hr h)).stepList =
        (carrierHist (Ev := Ev) g w a h).stepList := by
  refine ⟨fun t x => ?_, ?_⟩
  · rw [carrierHist_visits, carrierHist_visits, refines_endT hr]
  · rw [carrierHist_stepList, carrierHist_stepList]

/-- ... but it is different data as soon as a cut is added: the numbers of pieces are the lengths of the
words. -/
theorem recut_pieces {g : ℝ → V} {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w)
    (h : Carries D π g a w) :
    Cascade.History.pieces (carrierHist (Ev := Ev) g w' a (carries_restrict hr h)) = w'.length ∧
      Cascade.History.pieces (carrierHist (Ev := Ev) g w a h) = w.length :=
  ⟨carrierHist_pieces g w' a _, carrierHist_pieces g w a h⟩

/-! ## Equivalence: exact decomposition = cutting at a listed cut -/

theorem carries_le_cuts {g : ℝ → V} : ∀ (w : SegWord K) (a : ℝ), Carries D π g a w →
    ∀ c, c ∈ cuts w → a ≤ c
  | [], _, _, c, hc => absurd hc List.not_mem_nil
  | (b, q) :: w, a, h, c, hc => by
      have hh := carries_cons.1 h
      rcases List.mem_cons.1 (show c ∈ b :: cuts w from hc) with e | hc'
      · rw [e]
        exact hh.1
      · exact le_trans hh.1 (carries_le_cuts w b hh.2.2.2 c hc')

/-- A listed cut (or the start) is never strictly inside a segment of the carrier history. -/
theorem not_inside_of_cut (g : ℝ → V) : ∀ (w : SegWord K) (a : ℝ) (h : Carries D π g a w) (t : ℝ),
    (t ≤ a ∨ t ∈ cuts w) → ¬ Cascade.History.InsideSegment (carrierHist (Ev := Ev) g w a h) t
  | [], _, _, _, _ => fun hi => hi
  | (b, q) :: w, a, h, t, ht => by
      have hh := carries_cons.1 h
      show ¬ ((¬ t ≤ a ∧ ¬ b ≤ t) ∨
        Cascade.History.InsideSegment (carrierHist (Ev := Ev) g w b hh.2.2.2) t)
      rintro (⟨h1, h2⟩ | hi)
      · rcases ht with ht | ht
        · exact h1 ht
        · rcases List.mem_cons.1 (show t ∈ b :: cuts w from ht) with e | ht'
          · exact h2 (le_of_eq e.symm)
          · exact h2 (carries_le_cuts w b hh.2.2.2 t ht')
      · refine not_inside_of_cut g w b hh.2.2.2 t ?_ hi
        rcases ht with ht | ht
        · exact Or.inl (le_trans ht hh.1)
        · rcases List.mem_cons.1 (show t ∈ b :: cuts w from ht) with e | ht'
          · exact Or.inl (le_of_eq e)
          · exact Or.inr ht'

/-- An instant of the span that is not strictly inside a segment of the carrier history is the start or a
listed cut. -/
theorem cut_of_not_inside (g : ℝ → V) : ∀ (w : SegWord K) (a : ℝ) (h : Carries D π g a w) (t : ℝ),
    a ≤ t → t ≤ endT a w → ¬ Cascade.History.InsideSegment (carrierHist (Ev := Ev) g w a h) t →
      (t = a ∨ t ∈ cuts w)
  | [], a, _, t, h1, h2, _ => Or.inl (le_antisymm h2 h1)
  | (b, q) :: w, a, h, t, h1, h2, hni => by
      have hh := carries_cons.1 h
      have hni' : ¬ ((¬ t ≤ a ∧ ¬ b ≤ t) ∨
          Cascade.History.InsideSegment (carrierHist (Ev := Ev) g w b hh.2.2.2) t) := hni
      by_cases hta : t ≤ a
      · exact Or.inl (le_antisymm hta h1)
      · have hbt : b ≤ t := Classical.byContradiction fun hbt => hni' (Or.inl ⟨hta, hbt⟩)
        have h2' : t ≤ endT b w := h2
        rcases cut_of_not_inside g w b hh.2.2.2 t hbt h2' (fun hi => hni' (Or.inr hi)) with e | hm
        · exact Or.inr (show t ∈ b :: cuts w from e ▸ List.mem_cons_self ..)
        · exact Or.inr (show t ∈ b :: cuts w from List.mem_cons_of_mem _ hm)

/-- **Exact decomposition is cutting at a listed cut.**  The carrier history of a word decomposes exactly at
`t` — two histories meeting at one present whose concatenation IS the history — iff `t` is in the span and is
the start or one of the word's listed cuts. -/
theorem exact_cut_iff_listed_cut (g : ℝ → V) (w : SegWord K) (a : ℝ) (h : Carries D π g a w) (t : ℝ) :
    (∃ (m : V) (h₁ : Hist D Ev a t (g a) m) (h₂ : Hist D Ev t (endT a w) m (g (endT a w))),
        h₁.append h₂ = carrierHist g w a h) ↔
      (a ≤ t ∧ t ≤ endT a w ∧ (t = a ∨ t ∈ cuts w)) :=
  (Cascade.History.exact_cut_iff (carrierHist (Ev := Ev) g w a h) t).trans
    ⟨fun ⟨h1, h2, hni⟩ => ⟨h1, h2, cut_of_not_inside g w a h t h1 h2 hni⟩,
      fun ⟨h1, h2, hc⟩ => ⟨h1, h2, not_inside_of_cut g w a h t (hc.imp le_of_eq id)⟩⟩

/-- The middle of an exact decomposition of a carrier history at `t` is the carrier's present `g t`. -/
theorem exact_cut_middle (g : ℝ → V) (w : SegWord K) (a : ℝ) (h : Carries D π g a w) {t : ℝ} {m : V}
    (h₁ : Hist D Ev a t (g a) m) (h₂ : Hist D Ev t (endT a w) m (g (endT a w)))
    (e : h₁.append h₂ = carrierHist g w a h) : m = g t := by
  have hv : (h₁.append h₂).Visits t m :=
    (BookIII.History.visits_append_iff h₁ h₂ t m).2 (Or.inl (Hist.visits_stop h₁))
  rw [e] at hv
  exact ((carrierHist_visits g w a h t m).1 hv).2.2

/-! ## Every time cut is an exact cut of a recut -/

/-- Every instant of the span is the start or a listed cut of some subdivision. -/
theorem exists_refines_cut : ∀ (w : SegWord K) (a t : ℝ), a ≤ t → t ≤ endT a w →
    ∃ w' : SegWord K, Refines a w' w ∧ (t = a ∨ t ∈ cuts w')
  | [], a, t, h1, h2 => ⟨[], Refines.nil a, Or.inl (le_antisymm h2 h1)⟩
  | (b, q) :: w, a, t, h1, h2 => by
      rcases le_total t b with htb | hbt
      · exact ⟨(t, q) :: (b, q) :: w, Refines.cut h1 htb (fun _ _ _ => rfl) (refines_refl _ t),
          Or.inr (show t ∈ t :: cuts ((b, q) :: w) from List.mem_cons_self ..)⟩
      · have h2' : t ≤ endT b w := h2
        obtain ⟨w', hr, ht⟩ := exists_refines_cut w b t hbt h2'
        refine ⟨(b, q) :: w', Refines.last (fun _ _ _ => rfl) hr, Or.inr ?_⟩
        rcases ht with e | ht
        · exact (show t ∈ b :: cuts w' from e ▸ List.mem_cons_self ..)
        · exact (show t ∈ b :: cuts w' from List.mem_cons_of_mem _ ht)

/-- **A time cut is a recut followed by an exact cut.**  For every instant `t` of the span of a carried word
`w` there is a subdivision `w'` of `w` such that the carrier history of `w'` (same carrier) has the visits and
the step list of the carrier history of `w`, and decomposes EXACTLY at `t`, through the present `g t`. -/
theorem recut_then_exact_cut (g : ℝ → V) (w : SegWord K) (a : ℝ) (h : Carries D π g a w) (t : ℝ)
    (h1 : a ≤ t) (h2 : t ≤ endT a w) :
    ∃ (w' : SegWord K) (hr : Refines a w' w),
      (∀ τ x, (carrierHist (Ev := Ev) g w' a (carries_restrict hr h)).Visits τ x ↔
        (carrierHist (Ev := Ev) g w a h).Visits τ x) ∧
      (carrierHist (Ev := Ev) g w' a (carries_restrict hr h)).stepList =
        (carrierHist (Ev := Ev) g w a h).stepList ∧
      ∃ (h₁ : Hist D Ev a t (g a) (g t)) (h₂ : Hist D Ev t (endT a w') (g t) (g (endT a w'))),
        h₁.append h₂ = carrierHist g w' a (carries_restrict hr h) := by
  obtain ⟨w', hr, hc⟩ := exists_refines_cut w a t h1 h2
  have h2' : t ≤ endT a w' := by rw [refines_endT hr]; exact h2
  obtain ⟨m, h₁, h₂, e⟩ :=
    (exact_cut_iff_listed_cut (Ev := Ev) g w' a (carries_restrict hr h) t).2 ⟨h1, h2', hc⟩
  have hm : m = g t := exact_cut_middle g w' a (carries_restrict hr h) h₁ h₂ e
  subst hm
  exact ⟨w', hr, (recut_same_visits hr h).1, (recut_same_visits hr h).2, h₁, h₂, e⟩

/-! ## Separation: the recut equivalence does not give an exact decomposition -/

/-- Strictly inside the first cell there is no exact decomposition of the carrier history. -/
theorem no_exact_cut_inside_cell (g : ℝ → V) (b : ℝ) (q : ℝ → K) (w : SegWord K) (a : ℝ)
    (h : Carries D π g a ((b, q) :: w)) {t : ℝ} (hat : a < t) (htb : t < b) :
    ¬ ∃ (m : V) (h₁ : Hist D Ev a t (g a) m)
        (h₂ : Hist D Ev t (endT a ((b, q) :: w)) m (g (endT a ((b, q) :: w)))),
        h₁.append h₂ = carrierHist g ((b, q) :: w) a h := by
  intro hex
  obtain ⟨-, -, hc⟩ := (exact_cut_iff_listed_cut (Ev := Ev) g ((b, q) :: w) a h t).1 hex
  rcases hc with e | hm
  · exact absurd e (ne_of_gt hat)
  · rcases List.mem_cons.1 (show t ∈ b :: cuts w from hm) with e | hm'
    · exact absurd e (ne_of_lt htb)
    · exact absurd (carries_le_cuts w b (carries_cons.1 h).2.2.2 t hm') (not_le.2 htb)

/-- **The separation.**  Strictly inside a cell: a subdivision listing `t` as a cut has EXACTLY the same
realizations between the same presents as the original word (the older equivalence `realizes_refines_iff`),
and its carrier history decomposes exactly at `t`; the carrier history of the original word does not.  So the
older recut equivalence, which holds at fixed presents, is an equivalence of presentations and not an
equality of histories: it cannot be read as an exact decomposition. -/
theorem recut_equivalent_not_exact (g : ℝ → V) (b : ℝ) (q : ℝ → K) (w : SegWord K) (a : ℝ)
    (h : Carries D π g a ((b, q) :: w)) {t : ℝ} (hat : a < t) (htb : t < b) :
    (∃ (w' : SegWord K) (hr : Refines a w' ((b, q) :: w)),
        t ∈ cuts w' ∧
        (∀ x y, Realizes D π (pieces a w') x y ↔ Realizes D π (pieces a ((b, q) :: w)) x y) ∧
        ∃ (h₁ : Hist D Ev a t (g a) (g t)) (h₂ : Hist D Ev t (endT a w') (g t) (g (endT a w'))),
          h₁.append h₂ = carrierHist g w' a (carries_restrict hr h)) ∧
      ¬ ∃ (m : V) (h₁ : Hist D Ev a t (g a) m)
          (h₂ : Hist D Ev t (endT a ((b, q) :: w)) m (g (endT a ((b, q) :: w)))),
          h₁.append h₂ = carrierHist g ((b, q) :: w) a h := by
  refine ⟨?_, no_exact_cut_inside_cell g b q w a h hat htb⟩
  have hr : Refines a ((t, q) :: (b, q) :: w) ((b, q) :: w) :=
    Refines.cut (le_of_lt hat) (le_of_lt htb) (fun _ _ _ => rfl) (refines_refl _ t)
  have hc : t ∈ cuts ((t, q) :: (b, q) :: w) :=
    (show t ∈ t :: cuts ((b, q) :: w) from List.mem_cons_self ..)
  have hbe : b ≤ endT b w := carries_le_endT (carries_cons.1 h).2.2.2
  have h2 : t ≤ endT a ((t, q) :: (b, q) :: w) := (show t ≤ endT b w from le_trans (le_of_lt htb) hbe)
  obtain ⟨m, h₁, h₂, e⟩ :=
    (exact_cut_iff_listed_cut (Ev := Ev) g _ a (carries_restrict hr h) t).2
      ⟨le_of_lt hat, h2, Or.inr hc⟩
  have hm : m = g t := exact_cut_middle g _ a (carries_restrict hr h) h₁ h₂ e
  subst hm
  exact ⟨_, hr, hc, fun x y => realizes_refines_iff hr, h₁, h₂, e⟩

/-- The identity profile carries the one-cell word `[0, 2]` of the historical `trackDyn id`. -/
theorem track_carries : Carries (trackDyn id) (id : ℝ → ℝ) (id : ℝ → ℝ) 0 [(2, (id : ℝ → ℝ))] :=
  ⟨by norm_num, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, trivial⟩

/-- **A concrete instance of the separation** on the historical `trackDyn id` (no events, `O = Empty`): the
one-segment history on `[0, 2]` has no exact decomposition at `1`, while the recut `[0, 1], [1, 2]` has the
same realizations and an exact decomposition at `1` through the present `1`. -/
theorem track_separation :
    (∃ (w' : SegWord ℝ) (hr : Refines 0 w' [(2, (id : ℝ → ℝ))]),
        (1 : ℝ) ∈ cuts w' ∧
        (∀ x y, Realizes (trackDyn id) id (pieces 0 w') x y ↔
          Realizes (trackDyn id) id (pieces 0 [(2, (id : ℝ → ℝ))]) x y) ∧
        ∃ (h₁ : Hist (trackDyn id) (fun (_ : Empty) _ _ => False) 0 1 (id 0) (id 1))
          (h₂ : Hist (trackDyn id) (fun (_ : Empty) _ _ => False) 1 (endT 0 w') (id 1) (id (endT 0 w'))),
          h₁.append h₂ = carrierHist id w' 0 (carries_restrict hr track_carries)) ∧
      ¬ ∃ (m : ℝ) (h₁ : Hist (trackDyn id) (fun (_ : Empty) _ _ => False) 0 1 (id 0) m)
          (h₂ : Hist (trackDyn id) (fun (_ : Empty) _ _ => False) 1 (endT 0 [(2, (id : ℝ → ℝ))]) m
            (id (endT 0 [(2, (id : ℝ → ℝ))]))),
          h₁.append h₂ = carrierHist id [(2, (id : ℝ → ℝ))] 0 track_carries :=
  recut_equivalent_not_exact (Ev := fun (_ : Empty) _ _ => False) id 2 id [] 0 track_carries
    (by norm_num) (by norm_num)

/-! ## One event: the history of an `EvCarry`, and what `evCarry_recut` keeps -/

/-- The carrier history with its end time named. -/
def carrierHistTo (g : ℝ → V) (w : SegWord K) (a c : ℝ) (e : endT a w = c) (h : Carries D π g a w) :
    Hist D Ev a c (g a) (g c) :=
  e ▸ carrierHist g w a h

theorem carrierHistTo_visits (g : ℝ → V) (w : SegWord K) (a c : ℝ) (e : endT a w = c)
    (h : Carries D π g a w) (t : ℝ) (x : V) :
    (carrierHistTo (Ev := Ev) g w a c e h).Visits t x ↔ a ≤ t ∧ t ≤ c ∧ x = g t := by
  subst e
  exact carrierHist_visits g w a h t x

theorem carrierHistTo_stepList (g : ℝ → V) (w : SegWord K) (a c : ℝ) (e : endT a w = c)
    (h : Carries D π g a w) : (carrierHistTo (Ev := Ev) g w a c e h).stepList = [] := by
  subst e
  exact carrierHist_stepList g w a h

variable {a b : ℝ} {w w' v v' : SegWord K} {o : O} {g g' : ℝ → V}

/-- **The actual history of an `EvCarry`**: the carrier history of the first block, the typed step of `o`
between the carriers' presents at `b`, the carrier history of the second block. -/
def evHist (hb : endT a w = b) (hc : EvCarry D Ev π a w b o v g g') :
    Hist D Ev a (endT b v) (g a) (g' (endT b v)) :=
  (carrierHistTo g w a b hb hc.pre).append (Hist.evt o hc.ev (carrierHist g' v b hc.post))

/-- It has exactly one occurrence: `o` at `b`, from `g b` to `g' b`. -/
theorem evHist_stepList (hb : endT a w = b) (hc : EvCarry D Ev π a w b o v g g') :
    (evHist hb hc).stepList = [⟨b, o, g b, g' b⟩] := by
  unfold evHist
  rw [BookIII.History.append_stepList, carrierHistTo_stepList]
  show (⟨b, o, g b, g' b⟩ : Step ℝ O V) :: (carrierHist (Ev := Ev) g' v b hc.post).stepList = _
  rw [carrierHist_stepList]

/-- What it visits. -/
theorem evHist_visits (hb : endT a w = b) (hc : EvCarry D Ev π a w b o v g g') (t : ℝ) (x : V) :
    (evHist hb hc).Visits t x ↔
      (a ≤ t ∧ t ≤ b ∧ x = g t) ∨ (t = b ∧ x = g b) ∨ (b ≤ t ∧ t ≤ endT b v ∧ x = g' t) := by
  unfold evHist
  rw [BookIII.History.visits_append_iff, carrierHistTo_visits]
  show _ ∨ ((t = b ∧ x = g b) ∨ (carrierHist (Ev := Ev) g' v b hc.post).Visits t x) ↔ _
  rw [carrierHist_visits]

/-- **`evCarry_recut`, read on histories.**  Recutting either block of an `EvCarry` (the older equivalence)
gives a history with the same visits and the same step list — the single occurrence with its two actual
junction presents. -/
theorem evCarry_recut_hist (hb : endT a w = b) (hr₁ : Refines a w' w) (hr₂ : Refines b v' v)
    (hc : EvCarry D Ev π a w b o v g g') :
    ∃ (hc' : EvCarry D Ev π a w' b o v' g g') (hb' : endT a w' = b),
      (∀ t x, (evHist hb' hc').Visits t x ↔ (evHist hb hc).Visits t x) ∧
        (evHist hb' hc').stepList = (evHist hb hc).stepList :=
  ⟨(evCarry_recut hr₁ hr₂).2 hc, (refines_endT hr₁).trans hb,
    fun t x => by rw [evHist_visits, evHist_visits, refines_endT hr₂],
    by rw [evHist_stepList, evHist_stepList]⟩

/-- **In every presentation the cut at the event is exact**, through the present before the event, with no
occurrence in the first part and the one occurrence in the second.  Recutting moves interior cuts between
"refining" and "exact"; it never touches this joint. -/
theorem evHist_joint_exact (hb : endT a w = b) (hc : EvCarry D Ev π a w b o v g g') :
    ∃ (h₁ : Hist D Ev a b (g a) (g b)) (h₂ : Hist D Ev b (endT b v) (g b) (g' (endT b v))),
      h₁.append h₂ = evHist hb hc ∧ h₁.stepList = [] ∧ h₂.stepList = [⟨b, o, g b, g' b⟩] :=
  ⟨carrierHistTo g w a b hb hc.pre, Hist.evt o hc.ev (carrierHist g' v b hc.post), rfl,
    carrierHistTo_stepList g w a b hb hc.pre,
    (show (⟨b, o, g b, g' b⟩ : Step ℝ O V) :: (carrierHist (Ev := Ev) g' v b hc.post).stepList = _ by
      rw [carrierHist_stepList])⟩

/-- Changing the name of the stop present along an equality changes neither the step list nor the visits. -/
theorem cast_stop {a c : ℝ} {x y y' : V} (e : y = y') (H : Hist D Ev a c x y) :
    ∃ H' : Hist D Ev a c x y', H'.stepList = H.stepList ∧ ∀ t p, H'.Visits t p ↔ H.Visits t p := by
  subst e
  exact ⟨H, rfl, fun _ _ => Iff.rfl⟩

/-- **`EvJoin` and each of its recuts have histories with one step list and the same visits.**  From the
older `EvJoin` through `x y z u` and subdivisions of both blocks: actual histories of the original and of the
recut presentation, between the same outer presents, each with the single occurrence `⟨b, o, y, z⟩`, visiting
the same presents at the same times. -/
theorem evJoin_recut_hist (hb : endT a w = b) (hr₁ : Refines a w' w) (hr₂ : Refines b v' v)
    {x y z u : V} (h : EvJoin D Ev π a w b o v x y z u) :
    ∃ (H : Hist D Ev a (endT b v) x u) (H' : Hist D Ev a (endT b v') x u),
      H.stepList = [⟨b, o, y, z⟩] ∧ H'.stepList = [⟨b, o, y, z⟩] ∧
        ∀ t p, H'.Visits t p ↔ H.Visits t p := by
  obtain ⟨g, g', hc, rfl, rfl, rfl, rfl⟩ := h.carry hb
  obtain ⟨hc', hb', hv, hs⟩ := evCarry_recut_hist hb hr₁ hr₂ hc
  obtain ⟨H', hs', hv'⟩ := cast_stop (congrArg g' (refines_endT hr₂)) (evHist hb' hc')
  exact ⟨evHist hb hc, H', evHist_stepList hb hc, hs'.trans (evHist_stepList hb' hc'),
    fun t p => (hv' t p).trans (hv t p)⟩

end

end Cascade.Port.Recut
