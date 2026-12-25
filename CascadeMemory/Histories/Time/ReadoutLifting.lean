import CascadeMemory.Histories.Time.AnsweringHistories
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Repeating a timed history from another value with the same readout

Let `π` read the values of timed histories.  A family of behaviours lifts along `π` if, from every formed value with the
readout of its start, each has a behaviour of the family with the same readout at every instant (`SegLifts`); a relation
of steps lifts if each of its steps can be answered in the same way (`StepLifts`).

* If the segments lift, and the steps of each operation that occurs in a history do, then that history can be repeated
  from every formed value with the readout of its start: the same operations at the same dates, the same readouts before
  and after each of them, and the same readouts at every instant (`exists_hist_of_lifts`).  If operations lead to formed
  values, all histories can be repeated only if segments and steps lift (`hist_replay_iff_lifts`).
* If there are at least two instants, behaviours that are only required to be formed and to keep a bearer `β` lift
  exactly when the changes of formed values that keep the bearer do (`segLifts_const_iff`).
* A law admits a behaviour on an interval exactly when it does on each cell of a subdivision (`adm_iff_cells`), so
  subdivisions of one interval are interchangeable, and a history without steps is one segment
  (`exists_segment_of_no_step`).
* If the segments lift, a profile that is the readout of a behaviour on each cell is that of one on the whole interval
  (`exists_reading_iff_cells`).  If they do not, it need not be: the behaviours on two cells may agree in readout at the
  cut and differ in a value that no segment changes (`Examples.HiddenConstant.cells_without_whole`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

universe u v w

section Defs
variable {T : Type u} {V K : Type*} [LE T]

/-- The behaviours in `A` lift along `π`.  `A a c p` says that `p` is one of them on `[a, c]`, and `Φ` which values are
formed. -/
def SegLifts (Φ : V → Prop) (A : T → T → (T → V) → Prop) (π : V → K) : Prop := SegAnswers A Φ A fun x' x => π x' = π x

/-- The steps in `R` lift along `π`. -/
def StepLifts (Φ : V → Prop) (R : V → V → Prop) (π : V → K) : Prop := StepAnswers R Φ R fun x' x => π x' = π x

end Defs

section Replay
variable {T : Type u} {V : Type v} {O : Type w} {K : Type*} {π : V → K}

theorem exists_hist_of_lifts [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}
    (hD : SegLifts D.Φ D.L.Adm π) {a c : T} {x y : V} (h : Hist D Ev a c x y)
    (hE : ∀ e ∈ h.ops, StepLifts D.Φ (Ev e.2) π) {x' : V} (hx' : D.Φ x') (hπ : π x' = π x) :
    ∃ y', ∃ h' : Hist D Ev a c x' y', h'.stepList.map (Step.map π) = h.stepList.map (Step.map π) ∧
      (∀ t k, (∃ v, h'.Visits t v ∧ π v = k) ↔ ∃ v, h.Visits t v ∧ π v = k) ∧ π y' = π y := by
  obtain ⟨y', hy, h', h1, h2⟩ := h.exists_same_readouts (E := D) (Ev' := Ev) (σ := π) (fun _ h => h)
    (fun _ _ h _ _ => h) hD hE hx' hπ
  exact ⟨y', h', h1, Hist.visits_readout_iff h2, hy⟩

variable [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}

theorem exists_segment_of_no_step {a c : T} {x y : V} (h : Hist D Ev a c x y) (e : h.ops = []) :
    ∃ p, D.L.Adm a c p ∧ p a = x ∧ p c = y ∧ ∀ t v, h.Visits t v ↔ (a ≤ t ∧ t ≤ c) ∧ v = p t := by
  have main : ∃ p, D.L.Adm a c p ∧ p a = x ∧ p c = y ∧ ∀ t, a ≤ t → t ≤ c → h.Visits t (p t) := by
    induction h with
    | done a x hx => exact ⟨_, D.unit a x hx, rfl, rfl, fun t h1 h2 => ⟨h2.antisymm h1, rfl⟩⟩
    | @seg a b c x y p hab hp hx r ih =>
      obtain ⟨q, hq, hqb, hqc, hv⟩ := ih e
      classical
      have right {t} (ht : b ≤ t) : (Iic b).piecewise p q t = q t := by
        rcases ht.eq_or_lt with rfl | ht
        · exact (piecewise_eq_of_mem _ _ _ le_rfl).trans hqb.symm
        · exact piecewise_eq_of_notMem _ _ _ ht.not_ge
      refine ⟨(Iic b).piecewise p q, (D.L.adm_piecewise_iff hab r.le hqb.symm).2 ⟨hp, hq⟩,
        (piecewise_eq_of_mem _ _ _ hab).trans hx, (right r.le).trans hqc, fun t h1 h2 => ?_⟩
      rcases le_total t b with h | h
      · exact .inl ⟨h1, h, piecewise_eq_of_mem _ _ _ h⟩
      · exact .inr (right h ▸ hv t h h2)
    | evt => simp [Hist.ops] at e
  obtain ⟨p, hp, ha, hc, hv⟩ := main
  refine ⟨p, hp, ha, hc, fun t v => ⟨fun h' => ?_, fun ⟨⟨h1, h2⟩, h3⟩ => h3 ▸ hv t h1 h2⟩⟩
  have ht := h.visits_time h'
  exact ⟨ht, h.visits_unique_of_no_step (by simp [h.stepAt_iff_ops, e]) h' (hv t ht.1 ht.2)⟩

theorem hist_replay_iff_lifts [Nonempty T] (hE : ∀ o x y, Ev o x y → D.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (x' : V), D.Φ x' → π x' = π x →
      ∃ y', ∃ h' : Hist D Ev a c x' y', h'.stepList.map (Step.map π) = h.stepList.map (Step.map π) ∧
        (∀ t k, (∃ v, h'.Visits t v ∧ π v = k) ↔ ∃ v, h.Visits t v ∧ π v = k) ∧ π y' = π y) ↔
      SegLifts D.Φ D.L.Adm π ∧ ∀ o, StepLifts D.Φ (Ev o) π := by
  refine ⟨fun H => ⟨fun a c p hac hp x' hx' hπ => ?_, fun o x y ho x' hx' hπ => ?_⟩,
    fun ⟨h₁, h₂⟩ a c x y h x' hx' hπ => exists_hist_of_lifts h₁ h (fun e _ => h₂ e.2) hx' hπ⟩
  · obtain ⟨y', h', h1, h2, -⟩ := H a c _ _ (.seg p hac hp rfl (.done c _ (D.formed hp c hac le_rfl))) x' hx' hπ
    have e : h'.ops = [] := by
      rw [← h'.stepList_stamp, List.map_eq_nil_iff.1 (h1.trans rfl)]; rfl
    obtain ⟨p', hp', hx, -, hv⟩ := exists_segment_of_no_step h' e
    refine ⟨p', hp', hx, fun t h3 h4 => ?_⟩
    obtain ⟨v, hv', hk⟩ := (h2 t _).1 ⟨_, (hv t _).2 ⟨⟨h3, h4⟩, rfl⟩, rfl⟩
    rcases hv' with ⟨-, -, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hk.symm
  · obtain ⟨a⟩ := ‹Nonempty T›
    obtain ⟨y', h', h1, -, h3⟩ := H a a x y (.evt o ho (.done a y (hE o x y ho))) x' hx' hπ
    obtain ⟨s, hs, e⟩ := List.map_eq_singleton_iff.1 (h1.trans (List.map_singleton ..))
    have ha : h'.StepAt a := by
      have := h'.stepList_time (s := s) (by simp [hs])
      exact ⟨s, by simp [hs], le_antisymm this.2 this.1⟩
    obtain ⟨s₁, m₁, -, e₁⟩ := h'.start_is_pre ha
    obtain ⟨s₂, m₂, -, e₂⟩ := h'.stop_is_post ha
    rw [hs, List.mem_singleton] at m₁ m₂
    subst m₁ m₂ e₁ e₂
    have ho' := h'.stepList_ev (s := s₂) (by simp [hs])
    rw [show s₂.op = o from congrArg Step.op e] at ho'
    exact ⟨_, ho', hE _ _ _ ho', h3⟩

theorem segLifts_const_iff {β : V → O} [Nontrivial T] {Φ : V → Prop} :
    let D := SegmentLaw.ofFormed (T := T) Φ (.const β) fun _ _ _ _ _ _ => rfl
    SegLifts D.Φ D.L.Adm π ↔ StepLifts Φ (fun x y => Φ x ∧ Φ y ∧ β y = β x) π := by
  classical
  constructor
  · rintro H x y ⟨hx, hy, hβ⟩ x' hx' hπ
    obtain ⟨a, b, hab⟩ := exists_pair_lt T
    obtain ⟨p, hp, rfl, he⟩ := H (p := fun t => if t ≤ a then x else y) hab.le
      ⟨fun t _ _ => by dsimp only; split_ifs <;> assumption,
        fun t _ _ => by dsimp only; rw [if_pos le_rfl]; split_ifs <;> [rfl; exact hβ]⟩ x' hx' (by simpa using hπ)
    exact ⟨p b, ⟨hx', hp.1 b hab.le le_rfl, hp.2 b hab.le le_rfl⟩, hp.1 b hab.le le_rfl,
      (he b hab.le le_rfl).trans (by rw [if_neg hab.not_ge])⟩
  · intro H a c p hac hp x' hx' hπ
    have key (t : T) : ∃ y', (a ≤ t → t ≤ c → Φ y' ∧ β y' = β x' ∧ π y' = π (p t)) ∧ (t = a → y' = x') := by
      by_cases ht : a ≤ t ∧ t ≤ c
      · by_cases e : t = a
        · subst e
          exact ⟨x', fun _ _ => ⟨hx', rfl, hπ⟩, fun _ => rfl⟩
        · obtain ⟨y', h1, h2, h3⟩ := H ⟨hp.1 a le_rfl hac, hp.1 t ht.1 ht.2, hp.2 t ht.1 ht.2⟩ x' hx' hπ
          exact ⟨y', fun _ _ => ⟨h2, h1.2.2, h3⟩, fun h => absurd h e⟩
      · exact ⟨x', fun h1 h2 => absurd ⟨h1, h2⟩ ht, fun _ => rfl⟩
    choose q hq hqa using key
    exact ⟨q, ⟨fun t h1 h2 => (hq t h1 h2).1, fun t h1 h2 => (hq t h1 h2).2.1.trans (congrArg β (hqa a rfl).symm)⟩,
      hqa a rfl, fun t h1 h2 => (hq t h1 h2).2.2⟩

end Replay

section Cells
variable {T : Type u} {V : Type v} {K : Type*} [LinearOrder T]

theorem adm_iff_cells (L : IntervalLaw T V) {n : ℕ} {c : Fin (n + 2) → T} (hc : Monotone c) {p : T → V} :
    L.Adm (c 0) (c (Fin.last _)) p ↔ ∀ i : Fin (n + 1), L.Adm (c i.castSucc) (c i.succ) p := by
  refine ⟨fun h i => L.mono (hc (Fin.zero_le _)) (hc (Fin.castSucc_le_succ i)) (hc (Fin.le_last _)) h, fun h => ?_⟩
  induction n with
  | zero => exact h 0
  | succ n ih =>
    exact L.glue (hc (Fin.zero_le _)) (hc (Fin.castSucc_le_succ _))
      (ih (c := fun i => c i.castSucc) (fun _ _ h => hc h) fun i => h i.castSucc) (h (Fin.last _))

theorem exists_reading_iff_cells {D : SegmentLaw T V} {π : V → K} (hD : SegLifts D.Φ D.L.Adm π) {n : ℕ}
    {c : Fin (n + 2) → T} (hc : Monotone c) {q : T → K} :
    (∃ p, D.L.Adm (c 0) (c (Fin.last _)) p ∧ ∀ t, c 0 ≤ t → t ≤ c (Fin.last _) → π (p t) = q t) ↔
      ∀ i : Fin (n + 1), ∃ p, D.L.Adm (c i.castSucc) (c i.succ) p ∧
        ∀ t, c i.castSucc ≤ t → t ≤ c i.succ → π (p t) = q t := by
  constructor
  · rintro ⟨p, hp, h⟩ i
    exact ⟨p, (adm_iff_cells D.L hc).1 hp i, fun t h1 h2 =>
      h t ((hc (Fin.zero_le _)).trans h1) (h2.trans (hc (Fin.le_last _)))⟩
  · intro h
    induction n with
    | zero => exact h 0
    | succ n ih =>
      obtain ⟨p, hp, hpq⟩ := ih (c := fun i => c i.castSucc) (fun _ _ h => hc h) fun i => h i.castSucc
      obtain ⟨r, hr, hrq⟩ := h (Fin.last _)
      have h01 : c 0 ≤ c (Fin.last (n + 1)).castSucc := hc (Fin.zero_le _)
      have h12 : c (Fin.last (n + 1)).castSucc ≤ c (Fin.last (n + 1)).succ := hc (Fin.castSucc_le_succ _)
      obtain ⟨r', hr', e, he⟩ := hD h12 hr (p (c (Fin.last (n + 1)).castSucc)) (D.formed hp _ h01 le_rfl)
        ((hpq _ h01 le_rfl).trans (hrq _ le_rfl h12).symm)
      classical
      refine ⟨(Iic (c (Fin.last (n + 1)).castSucc)).piecewise p r',
        (D.L.adm_piecewise_iff h01 h12 e.symm).2 ⟨hp, hr'⟩, fun t h1 h2 => ?_⟩
      by_cases ht : t ≤ c (Fin.last (n + 1)).castSucc
      · rw [piecewise_eq_of_mem _ _ _ ht]
        exact hpq t h1 ht
      · rw [piecewise_eq_of_notMem _ _ _ ht]
        exact (he t (not_le.1 ht).le h2).trans (hrq t (not_le.1 ht).le h2)

end Cells

namespace Examples.HiddenConstant

/-- The values are a level in `{0, 1, 2}` and a constant that no segment changes; the level `0` is formed only with the
constant `false` and the level `2` only with `true`. -/
def D : SegmentLaw ℕ (Fin 3 × Bool) :=
  .ofFormed (fun v => (v.1 = 0 → v.2 = false) ∧ (v.1 = 2 → v.2 = true)) (.const Prod.snd) fun _ _ _ _ _ _ => rfl

/-- The level rises by one at each instant. -/
def q (t : ℕ) : Fin 3 := if t = 0 then 0 else if t = 1 then 1 else 2

theorem cells_without_whole :
    (∃ p, D.L.Adm 0 1 p ∧ ∀ t, 0 ≤ t → t ≤ 1 → (p t).1 = q t) ∧
      (∃ p, D.L.Adm 1 2 p ∧ ∀ t, 1 ≤ t → t ≤ 2 → (p t).1 = q t) ∧
      ¬ ∃ p, D.L.Adm 0 2 p ∧ ∀ t, 0 ≤ t → t ≤ 2 → (p t).1 = q t := by
  refine ⟨⟨fun t => (q t, false), ⟨fun t h1 h2 => ?_, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩,
    ⟨fun t => (q t, true), ⟨fun t h1 h2 => ?_, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩, ?_⟩
  · interval_cases t <;> simp [q]
  · interval_cases t <;> simp [q]
  · rintro ⟨p, ⟨hΦ, hc⟩, hq⟩
    have h0 := (hΦ 0 le_rfl (by omega)).1 (hq 0 le_rfl (by omega))
    have h2 := (hΦ 2 (by omega) le_rfl).2 (hq 2 (by omega) le_rfl)
    have h := hc 2 (by omega) le_rfl
    simp_all

theorem not_segLifts : ¬ SegLifts D.Φ D.L.Adm (Prod.fst : Fin 3 × Bool → Fin 3) := fun h => by
  exact cells_without_whole.2.2 ((exists_reading_iff_cells (n := 1) h (c := ![0, 1, 2]) (by decide)).2
    (Fin.forall_fin_two.2 ⟨cells_without_whole.1, cells_without_whole.2.1⟩))

end Examples.HiddenConstant

end Cascade.Histories.Time
