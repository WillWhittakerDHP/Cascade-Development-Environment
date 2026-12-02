import BookIII.History.Log
import BookIII.Draft.History
import ASIDyn.Dynamics16.Interp.Furnace

/-!
# BookIII.History.Places — the places of a history at one clock reading

The draft's Corollary 9.5, as checked statements over the historical `Hist`.  Order-only.

At a clock reading `t` of the span carrying `m` occurrences, in list order `s₁, …, sₘ`
(`occsAt h t`), a history visits the presents of the **column**

  `s₁.pre, s₁.post, s₂.post, …, sₘ.post`      (`column`, `m + 1` entries when `m ≥ 1`)

and no other (`visits_iff_mem_column`); consecutive occurrences share their middle present
(`occsAt_linked`), and the column starts at the present before the first of them.  With no occurrence at `t`
exactly one present is visited (`visits_unique_of_no_occurrence`, the source's theorem, with
`Hist.visits_exists` for existence — which is where "`t` lies in the span" is used).

A **place** is a position in the column, not a present: the same present can stand at two places
(`column_fireThenRel`: five places at clock `4`, four presents; `repeated_present_two_places`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.History

open ASIMath ASIMath.Inquiry ASIMath.Dynamics

universe u v z

section Places
variable {T : Type u} {V : Type v} {O : Type z} [LE T] [Std.IsLinearOrder T] [DecidableEq T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

/-- **The occurrences stamped `t`**, in the order of the history. -/
def occsAt {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : List (Step T O V) :=
  h.stepList.filter fun s => decide (s.time = t)

theorem mem_occsAt {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} {s : Step T O V} :
    s ∈ occsAt h t ↔ s ∈ h.stepList ∧ s.time = t := by
  simp [occsAt]

theorem occsAt_ne_nil_iff {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : occsAt h t ≠ [] ↔ h.StepAt t := by
  constructor
  · intro hne
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨s, ((mem_occsAt h).1 hs).1, ((mem_occsAt h).1 hs).2⟩
  · rintro ⟨s, hs, ht⟩ he
    have : s ∈ occsAt h t := (mem_occsAt h).2 ⟨hs, ht⟩
    rw [he] at this
    exact absurd this List.not_mem_nil

/-- Consecutive members of a list of occurrences share their middle present. -/
def Linked : List (Step T O V) → Prop
  | [] => True
  | [_] => True
  | s :: s' :: l => s.post = s'.pre ∧ Linked (s' :: l)

theorem linked_cons {s : Step T O V} {L : List (Step T O V)} (hhead : ∀ s' l, L = s' :: l → s.post = s'.pre)
    (hL : Linked L) : Linked (s :: L) := by
  cases L with
  | nil => trivial
  | cons s' l => exact ⟨hhead s' l rfl, hL⟩

/-- **The chain at one clock reading**, with its anchor: the occurrences stamped `t` are linked, and if `t` is
the start time the first of them leaves from the start present. -/
theorem occsAt_linked_and_head : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T),
    Linked (occsAt h t) ∧ (t = a → ∀ s' l, occsAt h t = s' :: l → s'.pre = x)
  | _, _, _, _, Hist.done _ _ _, _ => ⟨trivial, fun _ _ _ e => by cases e⟩
  | a, _, _, _, Hist.seg (b := b) p hab hp hx rest, t => by
    obtain ⟨ih1, ih2⟩ := occsAt_linked_and_head rest t
    refine ⟨ih1, fun hta s' l e => ?_⟩
    have e' : occsAt rest t = s' :: l := e
    have hs' : s' ∈ occsAt rest t := by rw [e']; exact List.mem_cons_self
    obtain ⟨hmem, htime⟩ := (mem_occsAt rest).1 hs'
    have hbs : b ≤ s'.time := (Hist.stepList_time rest hmem).1
    rw [htime, hta] at hbs
    have hb : b = a := tle_antisymm hbs hab
    exact (ih2 (hta.trans hb.symm) s' l e').trans ((congrArg p hb).trans hx)
  | a, _, x, _, Hist.evt (z := z) o hE rest, t => by
    obtain ⟨ih1, ih2⟩ := occsAt_linked_and_head rest t
    by_cases hta : a = t
    · have e : occsAt (Hist.evt o hE rest) t = ⟨a, o, x, z⟩ :: occsAt rest t := by
        show List.filter _ (⟨a, o, x, z⟩ :: rest.stepList) = _
        rw [List.filter_cons_of_pos (by simpa using hta)]
        rfl
      rw [e]
      refine ⟨linked_cons (fun s' l e' => (ih2 hta.symm s' l e').symm) ih1, fun _ s' l e' => ?_⟩
      rw [← (List.cons.inj e').1]
    · have e : occsAt (Hist.evt o hE rest) t = occsAt rest t := by
        show List.filter _ (⟨a, o, x, z⟩ :: rest.stepList) = _
        rw [List.filter_cons_of_neg (by simpa using hta)]
        rfl
      rw [e]
      exact ⟨ih1, fun h' => absurd h'.symm hta⟩

/-- **Consecutive occurrences at one clock reading share their middle present.** -/
theorem occsAt_linked {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : Linked (occsAt h t) :=
  (occsAt_linked_and_head h t).1

/-- **The column of places** of a list of occurrences: the present before the first, then the present after
each.  Empty for no occurrence. -/
def columnOf : List (Step T O V) → List V
  | [] => []
  | s :: l => s.pre :: (s :: l).map Step.post

/-- The column of a history at a clock reading carrying occurrences. -/
def column {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : List V := columnOf (occsAt h t)

theorem columnOf_length (L : List (Step T O V)) (hL : L ≠ []) : (columnOf L).length = L.length + 1 := by
  cases L with
  | nil => exact absurd rfl hL
  | cons s l => simp [columnOf]

/-- In a linked list, the sides of the members are the entries of the column. -/
theorem side_iff_mem_columnOf : ∀ (L : List (Step T O V)), Linked L → ∀ v : V,
    (∃ s, s ∈ L ∧ (v = s.pre ∨ v = s.post)) ↔ v ∈ columnOf L
  | [], _, v => by simp [columnOf]
  | [s], _, v => by simp [columnOf]
  | s :: s' :: l, hL, v => by
    have ih := side_iff_mem_columnOf (s' :: l) hL.2 v
    have hlink : s.post = s'.pre := hL.1
    constructor
    · rintro ⟨r, hr, hv⟩
      rcases List.mem_cons.1 hr with rfl | hr'
      · rcases hv with rfl | rfl
        · simp [columnOf]
        · simp [columnOf]
      · have := ih.1 ⟨r, hr', hv⟩
        simp only [columnOf, List.map_cons, List.mem_cons] at this ⊢
        rcases this with e | e | e
        · exact Or.inr (Or.inl (e.trans hlink.symm))
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr e))
    · intro hv
      simp only [columnOf, List.map_cons, List.mem_cons] at hv
      rcases hv with e | e | e | e
      · exact ⟨s, List.mem_cons_self, Or.inl e⟩
      · exact ⟨s, List.mem_cons_self, Or.inr e⟩
      · exact ⟨s', List.mem_cons_of_mem _ List.mem_cons_self, Or.inr e⟩
      · have : v ∈ columnOf (s' :: l) := by
          simp only [columnOf, List.map_cons, List.mem_cons]
          exact Or.inr (Or.inr e)
        obtain ⟨r, hr, hv'⟩ := ih.2 this
        exact ⟨r, List.mem_cons_of_mem _ hr, hv'⟩

/-- **The places at a clock reading carrying occurrences (draft 9.5).**  The presents a history visits at `t`
are exactly the entries of its column there. -/
theorem visits_iff_mem_column {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} (hst : h.StepAt t) (v : V) :
    h.Visits t v ↔ v ∈ column h t := by
  rw [Hist.visits_iff_side h hst v, column, ← side_iff_mem_columnOf (occsAt h t) (occsAt_linked h t) v]
  constructor
  · rintro ⟨s, hs, ht, hv⟩; exact ⟨s, (mem_occsAt h).2 ⟨hs, ht⟩, hv⟩
  · rintro ⟨s, hs, hv⟩; exact ⟨s, ((mem_occsAt h).1 hs).1, ((mem_occsAt h).1 hs).2, hv⟩

/-- The number of places at a clock reading carrying `m ≥ 1` occurrences is `m + 1`. -/
theorem column_length {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} (hst : h.StepAt t) :
    (column h t).length = (occsAt h t).length + 1 :=
  columnOf_length _ ((occsAt_ne_nil_iff h t).2 hst)

/-- **With no occurrence at `t`, exactly one present is visited there** — for `t` in the span.  (Existence is
`Hist.visits_exists`, uniqueness the source's `Hist.visits_unique_of_no_step`.) -/
theorem visits_unique_of_no_occurrence {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} (h1 : a ≤ t)
    (h2 : t ≤ c) (hn : ¬ h.StepAt t) : ∃ v, h.Visits t v ∧ ∀ v', h.Visits t v' → v' = v := by
  obtain ⟨v, hv⟩ := Hist.visits_exists h h1 h2
  exact ⟨v, hv, fun v' hv' => Hist.visits_unique_of_no_step h hn hv' hv⟩

/-- Outside the span nothing is visited: the premise "`t` lies in the span" cannot be dropped. -/
theorem no_visit_outside_span {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} (ht : ¬ (a ≤ t ∧ t ≤ c))
    (v : V) : ¬ h.Visits t v := fun hv => ht (Hist.visits_time h hv)

/-- The column starts at the start present when `t` is the start time. -/
theorem column_head_of_start {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V} {l : List (Step T O V)}
    (e : occsAt h a = s :: l) : s.pre = x :=
  (occsAt_linked_and_head h a).2 rfl s l e

end Places

/-! ## A present at two places -/

namespace Furnace

open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace

/-- **Five places, four presents.**  At clock `4` the fire-then-release history stands at `s0`, `s1`, `sR`,
`sQ` and again `s0`. -/
theorem column_fireThenRel : column fireThenRelHist 4 = [s0, s1, sR, sQ, s0] := by
  simp [column, occsAt, columnOf, Hist.stepList, fireThenRelHist, hold]

theorem column_relThenFire : column relThenFireHist 4 = [s0, sQ, s0, s1, sR] := by
  simp [column, occsAt, columnOf, Hist.stepList, relThenFireHist, hold]

/-- **The same present at two distinct places of one clock reading.**  So places are positions `(t, j)`, and a
count of the presents seen at `t` undercounts them. -/
theorem repeated_present_two_places :
    (column fireThenRelHist 4)[0]? = some s0 ∧ (column fireThenRelHist 4)[4]? = some s0 ∧
      (column fireThenRelHist 4).length = 5 ∧ (column fireThenRelHist 4).dedup.length = 4 := by
  rw [column_fireThenRel]
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

/-- The two histories have the same presents at clock `4` up to order, and different last places: the place
from which the continuation is admitted. -/
theorem last_places_differ :
    (column relThenFireHist 4).getLast? = some sR ∧ (column fireThenRelHist 4).getLast? = some s0 := by
  rw [column_relThenFire, column_fireThenRel]
  exact ⟨rfl, rfl⟩

end Furnace

end Cascade.History
