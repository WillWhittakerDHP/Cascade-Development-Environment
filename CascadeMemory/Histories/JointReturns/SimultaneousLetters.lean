import CascadeMemory.Histories.JointReturns.UnavoidableCuts
import Mathlib.Data.List.Duplicate

/-!
# Private letters of the two parts at one instant

A joint word puts all occurrences in one order.  If private occurrences of the two parts may also share an instant, a
joint history is a course of consistent cuts in which one step may advance both parts (`JointCourse`); the cuts of a
joint word are such a course (`jointCourse_of_realizes`).

A possible return is the same for courses as for words (`possibleReturn_iff_courses`), and so are a state certain to
recur (`certainState_iff_courses`) and a return at fixed cuts (`identifiedReturn_iff_courses`).  A return certain for
courses is certain for words (`certainReturn_of_courses`), but not conversely
(`Examples.Simultaneous.certainReturn_lost`).  By `exists_word_refining` a simultaneous step can be taken in either
order, and for a given joint state one of the orders does not pass through it, unless the state already holds both
before and after the step.

Each part makes its own occurrences one at a time; for several occurrences of one part at one instant see
`Histories/Time/SharedInstants.lean`.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts

variable {L X Y : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- One instant: each part makes at most one occurrence, and some part makes one. -/
def CutStep (c d : ℕ × ℕ) : Prop := c < d ∧ d.1 ≤ c.1 + 1 ∧ d.2 ≤ c.2 + 1

/-- A step made by a single letter: if both parts advance, the letter is shared. -/
def LetterStep (u v : List L) (c d : ℕ × ℕ) : Prop :=
  CutStep c d ∧ (c.1 < d.1 → c.2 < d.2 → ¬ ConsistentCut A B u v (d.1, c.2))

/-- Consistent cuts from the first to the last, one instant after another. -/
structure JointCourse (u v : List L) (l : List (ℕ × ℕ)) : Prop where
  head : l.head? = some (0, 0)
  last : l.getLast? = some (u.length, v.length)
  chain : l.IsChain CutStep
  consistent : ∀ c ∈ l, ConsistentCut A B u v c

/-- The joint states at the cuts of a course. -/
def states (sA : ℕ → X) (sB : ℕ → Y) (l : List (ℕ × ℕ)) : List (X × Y) := l.map fun c => (sA c.1, sB c.2)

/-- The cuts passed along `w`, from the cut `c`. -/
def cutsFrom : List L → ℕ × ℕ → List (ℕ × ℕ)
  | [], c => [c]
  | a :: w, c => c :: cutsFrom w (c.1 + if A a then 1 else 0, c.2 + if B a then 1 else 0)

theorem cutsFrom_eq (w : List L) (c : ℕ × ℕ) :
    cutsFrom A B w c = (List.range (w.length + 1)).map fun k => c + cutAt A B w k := by
  induction w generalizing c with
  | nil => simp [cutsFrom, cutAt]
  | cons a w ih =>
    rw [cutsFrom, ih, List.length_cons, List.range_succ_eq_map (n := w.length + 1), List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp [cutAt]) (List.map_congr_left fun k _ => ?_)
    by_cases hA : A a <;> by_cases hB : B a <;>
      simp [cutAt, Prod.ext_iff, proj_cons_pos, proj_cons_neg, hA, hB, add_assoc, add_comm 1]

theorem duplicate_states_iff {sA : ℕ → X} {sB : ℕ → Y} {w : List L} {p : X × Y} :
    List.Duplicate p (states sA sB (cutsFrom A B w 0)) ↔
      ∃ k₁ k₂, ReturnAt A B sA sB w k₁ k₂ ∧ jointState A B sA sB w k₁ = p := by
  have e : states sA sB (cutsFrom A B w 0) = (List.range (w.length + 1)).map (jointState A B sA sB w) := by
    rw [cutsFrom_eq, states, List.map_map]
    exact List.map_congr_left fun k _ => by simp [jointState, cutAt]
  rw [e, List.duplicate_iff_exists_distinct_get]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩, h, e1, e2⟩
    simp only [List.length_map, List.length_range] at hm hn
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at e1 e2
    exact ⟨m, n, ⟨h, by omega, e1.symm.trans e2⟩, e1.symm⟩
  · rintro ⟨m, n, ⟨h, hn, e⟩, e1⟩
    exact ⟨⟨m, by simp; omega⟩, ⟨n, by simp; omega⟩, h, by simp [e1], by simp [← e, e1]⟩

theorem mem_cutsFrom_iff {w u v : List L} (hw : Realizes A B w u v) {c : ℕ × ℕ} (hc : IsCut u v c) :
    c ∈ cutsFrom A B w 0 ↔ PassesThrough A B w u v c := by
  simp only [cutsFrom_eq, List.mem_map, List.mem_range, zero_add, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact passes_cutAt A B hw hk
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, hk, by simp [cutAt, h1, h2, List.length_take_of_le hc.1, List.length_take_of_le hc.2]⟩

theorem jointCourse_of_realizes {w u v : List L} (hw : Realizes A B w u v) :
    JointCourse A B u v (cutsFrom A B w 0) := by
  refine ⟨by cases w <;> rfl, ?_, ?_, ?_⟩
  · simp [cutsFrom_eq, List.range_succ, cutAt_length A B hw]
  · have : ∀ (w : List L) c, (∀ a ∈ w, A a ∨ B a) → (cutsFrom A B w c).IsChain CutStep := by
      intro w
      induction w with
      | nil => intro c _; simp [cutsFrom]
      | cons a w ih =>
        intro c h
        have h1 : CutStep c (c.1 + if A a then 1 else 0, c.2 + if B a then 1 else 0) := by
          have := h a List.mem_cons_self
          by_cases hA : A a <;> by_cases hB : B a <;> simp_all [CutStep, Prod.lt_iff]
        have h2 := ih (c.1 + if A a then 1 else 0, c.2 + if B a then 1 else 0) fun b hb => h b (.tail _ hb)
        cases w <;> exact .cons_cons h1 h2
    exact this w 0 hw.1
  · simp only [cutsFrom_eq, List.mem_map, List.mem_range, zero_add, Nat.lt_succ_iff]
    rintro _ ⟨k, hk, rfl⟩
    exact consistent_of_passes A B (isCut_cutAt A B hw k) (passes_cutAt A B hw hk)

theorem insert_state {Z : Type} {p m s : Z} {l l' : List Z} (h1 : p ∈ l → p ∈ l')
    (h2 : List.Duplicate p l → List.Duplicate p l') (h : m ≠ p ∨ s = p ∧ p ∈ l') :
    (p ∈ s :: m :: l → p ∈ s :: l') ∧ (List.Duplicate p (s :: m :: l) → List.Duplicate p (s :: l')) := by
  have := @eq_comm _ p m
  have := @eq_comm _ p s
  simp only [List.mem_cons, List.duplicate_cons_iff]
  tauto

theorem exists_word_refining {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b) (sA : ℕ → X) (sB : ℕ → Y)
    (p : X × Y) : ∀ (l : List (ℕ × ℕ)) (c : ℕ × ℕ), (c :: l).getLast? = some (u.length, v.length) →
      (c :: l).IsChain CutStep → (∀ d ∈ c :: l, ConsistentCut A B u v d) →
      ∃ w, Realizes A B w (u.drop c.1) (v.drop c.2) ∧
        (p ∈ states sA sB (cutsFrom A B w c) → p ∈ states sA sB (c :: l)) ∧
        (List.Duplicate p (states sA sB (cutsFrom A B w c)) → List.Duplicate p (states sA sB (c :: l))) ∧
        ((c :: l).IsChain (LetterStep A B u v) → cutsFrom A B w c = c :: l)
  | [], c, hl, _, _ => by
    obtain rfl : c = (u.length, v.length) := by simpa using hl
    exact ⟨[], (realizes_nil A B).2 (by simp), id, id, fun _ => rfl⟩
  | d :: l, (i, j), hl, hc, hk => by
    obtain ⟨w, hw, h1, h2, h3⟩ := exists_word_refining hu hv sA sB p l d (by simpa using hl) hc.tail
      fun x hx => hk x (.tail _ hx)
    have hcd : CutStep (i, j) d := by cases hc; assumption
    have kc := hk (i, j) (.head _)
    have kd := hk d (.tail _ (.head _))
    have next : ∀ (l : List L) i (h : i < l.length), proj (fun a => A a ∧ B a) (l.take (i + 1)) =
        proj (fun a => A a ∧ B a) (l.take i) ++ proj (fun a => A a ∧ B a) [l[i]] := fun l i h => by
      rw [← proj_append, List.take_add_one, List.getElem?_eq_getElem h]; rfl
    have priv : ∀ a, proj (fun a => A a ∧ B a) [a] = [] ↔ ¬ (A a ∧ B a) := fun a => by
      by_cases h : A a ∧ B a
      · simp [proj_cons_pos (fun a => A a ∧ B a) h, h]
      · simp [proj_cons_neg (fun a => A a ∧ B a) h, h]
    -- a single letter leads from the cut to the next
    have one : ∀ a, (a ∈ u ∨ a ∈ v) → Realizes A B (a :: w) (u.drop i) (v.drop j) →
        (i + if A a then 1 else 0, j + if B a then 1 else 0) = d →
        ∃ w, Realizes A B w (u.drop i) (v.drop j) ∧
        (p ∈ states sA sB (cutsFrom A B w (i, j)) → p ∈ states sA sB ((i, j) :: d :: l)) ∧
        (List.Duplicate p (states sA sB (cutsFrom A B w (i, j))) → List.Duplicate p (states sA sB ((i, j) :: d :: l))) ∧
        (((i, j) :: d :: l).IsChain (LetterStep A B u v) → cutsFrom A B w (i, j) = (i, j) :: d :: l) :=
      fun a _ hr e => by
        refine ⟨a :: w, hr, ?_, ?_, fun h => ?_⟩
        · simp only [cutsFrom, e, states, List.map_cons, List.mem_cons] at h1 ⊢; exact Or.imp_right h1
        · simp only [cutsFrom, e, states, List.map_cons, List.duplicate_cons_iff] at h1 h2 ⊢
          exact Or.imp (And.imp_right h1) h2
        · simp only [cutsFrom, e, h3 h.tail]
    obtain ⟨d1, d2⟩ := d
    obtain ⟨hlt, hd1, hd2⟩ := hcd
    simp only at hd1 hd2 hw
    have hb1 : d1 ≤ u.length := kd.1.1
    have hb2 : d2 ≤ v.length := kd.1.2
    have kc' : proj (fun a => A a ∧ B a) (u.take i) = proj (fun a => A a ∧ B a) (v.take j) := kc.2
    have kd' : proj (fun a => A a ∧ B a) (u.take d1) = proj (fun a => A a ∧ B a) (v.take d2) := kd.2
    have cases : (d1 = i + 1 ∧ d2 = j) ∨ (d1 = i ∧ d2 = j + 1) ∨ (d1 = i + 1 ∧ d2 = j + 1) := by
      rw [Prod.lt_iff] at hlt; simp only at hlt; omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA := hu _ (List.getElem_mem (show i < u.length by omega))
      rw [next u i (by omega), kc', List.append_right_eq_self, priv] at kd'
      have hB : ¬ B u[i] := fun h => kd' ⟨hA, h⟩
      refine one u[i] (.inl (List.getElem_mem _)) ?_ (by simp [hA, hB])
      rw [realizes_cons, List.drop_eq_getElem_cons (show i < u.length by omega)]
      simpa [hA, hB] using hw
    · have hB := hv _ (List.getElem_mem (show j < v.length by omega))
      rw [next v j (by omega), kc', eq_comm, List.append_right_eq_self, priv] at kd'
      have hA : ¬ A v[j] := fun h => kd' ⟨h, hB⟩
      refine one v[j] (.inr (List.getElem_mem _)) ?_ (by simp [hA, hB])
      rw [realizes_cons, List.drop_eq_getElem_cons (show j < v.length by omega)]
      simpa [hA, hB] using hw
    · have hA := hu _ (List.getElem_mem (show i < u.length by omega))
      have hB := hv _ (List.getElem_mem (show j < v.length by omega))
      have eu := List.drop_eq_getElem_cons (show i < u.length by omega)
      have ev := List.drop_eq_getElem_cons (show j < v.length by omega)
      rw [next u i (by omega), next v j (by omega), kc', List.append_cancel_left_eq] at kd'
      by_cases hs : A u[i] ∧ B u[i]
      · have hs' : A v[j] ∧ B v[j] := by
          by_contra h; rw [(priv _).2 h, priv] at kd'; exact kd' hs
        rw [proj_cons_pos (fun a => A a ∧ B a) hs, proj_cons_pos (fun a => A a ∧ B a) hs'] at kd'
        have e : v[j] = u[i] := by simpa [eq_comm] using kd'
        refine one u[i] (.inl (List.getElem_mem _)) ?_ (by simp [hs.1, hs.2])
        rw [realizes_cons, eu, ev, e]
        simpa [hs.1, hs.2] using hw
      · have hB' : ¬ B u[i] := fun h => hs ⟨hA, h⟩
        rw [(priv _).2 hs, eq_comm, priv] at kd'
        have hA' : ¬ A v[j] := fun h => kd' ⟨h, hB⟩
        have no : ¬ ((i, j) :: (i + 1, j + 1) :: l).IsChain (LetterStep A B u v) := fun h => by
          have : LetterStep A B u v (i, j) (i + 1, j + 1) := by cases h; assumption
          refine this.2 (by simp) (by simp) ⟨⟨hb1, by simp; omega⟩, ?_⟩
          show proj _ (u.take (i + 1)) = proj _ (v.take j)
          rw [next u i (by omega), (priv _).2 hs, kc', List.append_nil]
        obtain ⟨m, w', hm, e, hr⟩ : ∃ (m : ℕ × ℕ) (w' : List L),
            ((sA m.1, sB m.2) ≠ p ∨ (sA i, sB j) = p ∧ (sA (i + 1), sB (j + 1)) = p) ∧
            cutsFrom A B w' (i, j) = (i, j) :: m :: cutsFrom A B w (i + 1, j + 1) ∧
            Realizes A B w' (u.drop i) (v.drop j) := by
          by_cases q : (sA (i + 1), sB j) = p
          · refine ⟨(i, j + 1), v[j] :: u[i] :: w, ?_, by simp [cutsFrom, hA, hB, hA', hB'], ?_⟩
            · subst q
              simp only [Prod.mk.injEq, ne_eq]
              tauto
            · rw [realizes_cons, realizes_cons, eu, ev]
              simpa [hA, hB, hA', hB'] using hw
          · refine ⟨(i + 1, j), u[i] :: v[j] :: w, .inl q, by simp [cutsFrom, hA, hB, hA', hB'], ?_⟩
            rw [realizes_cons, realizes_cons, eu, ev]
            simpa [hA, hB, hA', hB'] using hw
        have := insert_state h1 h2 (hm.imp_right fun h => ⟨h.1, by simp [states, h.2]⟩)
        exact ⟨w', hr, by rw [e]; exact this.1, by rw [e]; exact this.2, fun h => (no h).elim⟩

variable {A B} {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b) (sA : ℕ → X) (sB : ℕ → Y)
include hu hv

theorem exists_word_of_course {l : List (ℕ × ℕ)} (hl : JointCourse A B u v l) (p : X × Y) :
    ∃ w, Realizes A B w u v ∧ (p ∈ states sA sB (cutsFrom A B w 0) → p ∈ states sA sB l) ∧
      (List.Duplicate p (states sA sB (cutsFrom A B w 0)) → List.Duplicate p (states sA sB l)) ∧
      (l.IsChain (LetterStep A B u v) → cutsFrom A B w 0 = l) := by
  obtain ⟨h0, h1, h2, h3⟩ := hl
  obtain _ | ⟨c, l⟩ := l
  · simp at h0
  obtain rfl : c = (0, 0) := by simpa using h0
  exact exists_word_refining A B hu hv sA sB p l (0, 0) h1 h2 h3

theorem certainState_iff_courses :
    CertainState A B u v sA sB ↔ ∃ p, ∀ l, JointCourse A B u v l → List.Duplicate p (states sA sB l) := by
  refine exists_congr fun p => ⟨fun h l hl => ?_, fun h w hw =>
    (duplicate_states_iff A B).1 (h _ (jointCourse_of_realizes A B hw))⟩
  obtain ⟨w, hw, -, hd, -⟩ := exists_word_of_course hu hv sA sB hl p
  exact hd ((duplicate_states_iff A B).2 (h w hw))

theorem unavoidable_iff_courses {c : ℕ × ℕ} (hc : IsCut u v c) :
    Unavoidable A B u v c ↔ ∀ l, JointCourse A B u v l → c ∈ l := by
  refine ⟨fun h l hl => ?_, fun h => ⟨hc, fun w hw =>
    (mem_cutsFrom_iff A B hw hc).1 (h _ (jointCourse_of_realizes A B hw))⟩⟩
  obtain ⟨w, hw, hm, -⟩ := exists_word_of_course hu hv id id hl c
  simpa [states] using hm (by simpa [states] using (mem_cutsFrom_iff A B hw hc).2 (h.2 w hw))

theorem identifiedReturn_iff_courses :
    IdentifiedReturn A B u v sA sB ↔ ∃ c₁ c₂ : ℕ × ℕ, c₁ < c₂ ∧ IsCut u v c₁ ∧ IsCut u v c₂ ∧
      sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 ∧ ∀ l, JointCourse A B u v l → c₁ ∈ l ∧ c₂ ∈ l := by
  refine exists₂_congr fun c₁ c₂ => and_congr_right fun _ => and_congr_right fun h₁ => and_congr_right fun h₂ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have e₁ := unavoidable_iff_courses hu hv h₁
  have e₂ := unavoidable_iff_courses hu hv h₂
  simp only [Unavoidable, h₁, h₂, true_and] at e₁ e₂
  simp only [Set.mem_setOf_eq, forall_and, e₁, e₂]

theorem possibleReturn_iff_courses (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) :
    PossibleReturn A B u v sA sB ↔ ∃ l, JointCourse A B u v l ∧ ¬ (states sA sB l).Nodup := by
  constructor
  · rintro ⟨w, hw, k₁, k₂, h⟩
    exact ⟨_, jointCourse_of_realizes A B hw,
      List.exists_duplicate_iff_not_nodup.1 ⟨_, (duplicate_states_iff A B).2 ⟨k₁, k₂, h, rfl⟩⟩⟩
  · rintro ⟨l, hl, hn⟩
    have hp : l.Pairwise (· < ·) := (hl.chain.imp fun _ _ h => h.1).pairwise
    rw [states, List.Nodup, List.pairwise_map] at hn
    by_contra h
    refine hn (hp.imp_of_mem fun {c d} hc hd hlt e => h ((joint_return_iff A B hu hv hj sA sB).2
      ⟨c, d, hlt.le, hlt.ne, hl.consistent c hc, hl.consistent d hd, congrArg Prod.fst e, congrArg Prod.snd e⟩))

omit hu hv in
theorem certainReturn_of_courses (h : ∀ l, JointCourse A B u v l → ¬ (states sA sB l).Nodup) :
    CertainReturn A B u v sA sB := fun _ hw =>
  let ⟨_, hp⟩ := List.exists_duplicate_iff_not_nodup.2 (h _ (jointCourse_of_realizes A B hw))
  let ⟨k₁, k₂, hr, _⟩ := (duplicate_states_iff A B).1 hp
  ⟨k₁, k₂, hr⟩

end Cascade.Histories.JointReturns.UnavoidableCuts

namespace Cascade.Histories.JointReturns.UnavoidableCuts.Examples.Simultaneous

open OrderedCuts

theorem certainReturn_lost :
    CertainReturn (fun b : Bool => b = true) (fun b => b = false) [true] [false] (fun _ => 0) id ∧
      ∃ l, JointCourse (fun b : Bool => b = true) (fun b => b = false) [true] [false] l ∧
        (states (fun _ => 0) id l).Nodup := by
  refine ⟨fun w hw => ?_, [(0, 0), (1, 1)], ⟨rfl, rfl, by simp [CutStep, Prod.lt_iff], ?_⟩, by simp [states]⟩
  · have hm : ∀ w ∈ merges (fun b : Bool => b = true) (fun b => b = false) 2 [true] [false],
        w = [true, false] ∨ w = [false, true] := by decide
    rcases hm w ((realizes_iff_mem_merges _ _).1 hw) with rfl | rfl
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide⟩
  · simp [ConsistentCut, IsCut, proj]

end Cascade.Histories.JointReturns.UnavoidableCuts.Examples.Simultaneous
