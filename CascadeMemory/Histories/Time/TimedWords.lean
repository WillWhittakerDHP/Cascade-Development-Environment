import CascadeMemory.Dynamics.Runs.Returns
import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.Histories.Time.SegmentedHistories
import Mathlib.Data.List.ReduceOption

/-!
# Timed histories as words

A timed history is a run, ending in a formed value, of an untimed system whose states are a date with a value and whose
labels are a dated operation or the passing of time (`exists_hist_iff_run`). A key of the date and the value that is a
simulation of this system transports every timed history, with its dated operations and its ending key
(`exists_hist_of_keySim`). The converse holds when the key keeps the date and operations lead to formed values
(`hist_transport_iff_keySim`), and can fail if only the first holds (`hist_transport_not_keySim_of_unformed`) or only
the second (`hist_transport_not_keySim_of_merged_dates`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Dynamics.Bisimulation (LTS)
open Dynamics.Runs (Run)
open _root_.Cascade.Histories.Equivalence (KeySim)

variable {T V O : Type} [LE T]

/-- Time passes along an admissible segment (`none`), or a dated operation occurs at its date (`some`). -/
def timed (D : SegmentLaw T V) (Ev : O → V → V → Prop) : LTS (T × V) (Option (T × O)) where
  step
  | none, s, s' => s.1 ≤ s'.1 ∧ ∃ p, D.L.Adm s.1 s'.1 p ∧ p s.1 = s.2 ∧ p s'.1 = s'.2
  | some (t, o), s, s' => t = s.1 ∧ s'.1 = s.1 ∧ Ev o s.2 s'.2

theorem exists_hist_iff_run {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c : T} {x y : V} {l : List (T × O)} :
    (∃ h : Hist D Ev a c x y, h.ops = l) ↔ D.Φ y ∧ ∃ w, w.reduceOption = l ∧ Run (timed D Ev) (a, x) w (c, y) := by
  constructor
  · rintro ⟨h, rfl⟩
    induction h with
    | done a x hx => exact ⟨hx, [], rfl, .nil _⟩
    | seg p hab hp hx rest ih =>
      obtain ⟨hy, w, hw, hr⟩ := ih
      exact ⟨hy, none :: w, hw, .cons ⟨hab, p, hp, hx, rfl⟩ hr⟩
    | @evt a _ _ z _ o h rest ih =>
      obtain ⟨hy, w, hw, hr⟩ := ih
      exact ⟨hy, some (a, o) :: w, congrArg (_ :: ·) hw, .cons (y := (a, z)) ⟨rfl, rfl, h⟩ hr⟩
  · rintro ⟨hy, w, rfl, hr⟩
    generalize hs : (a, x) = s at hr
    generalize hz : (c, y) = z at hr
    induction hr generalizing a x with
    | nil s =>
      cases hs.trans hz.symm
      exact ⟨.done _ _ hy, rfl⟩
    | @cons s s' z e w h _ ih =>
      subst hs
      obtain ⟨b, v⟩ := s'
      obtain ⟨r, hr⟩ := ih rfl hz
      match e, h with
      | none, ⟨hab, p, hp, hx, hv⟩ =>
        obtain rfl : p b = v := hv
        exact ⟨.seg p hab hp hx r, hr⟩
      | some (t, o), ⟨ht, hb, h⟩ =>
        obtain rfl : t = a := ht
        obtain rfl : b = t := hb
        exact ⟨.evt o h r, congrArg (_ :: ·) hr⟩

theorem exists_hist_of_keySim {T V O K : Type} [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {κ : T × V → K}
    (hκ : KeySim (timed D Ev) κ) {a a' c : T} {x x' y : V} (hk : κ (a, x) = κ (a', x')) (h : Hist D Ev a c x y) :
    ∃ c' y', ∃ h' : Hist D Ev a' c' x' y', h'.ops = h.ops ∧ κ (c, y) = κ (c', y') := by
  obtain ⟨hy, w, hw, hr⟩ := exists_hist_iff_run.1 ⟨h, rfl⟩
  obtain ⟨⟨c₁, y₁⟩, hr₁, hk₁⟩ := (Equivalence.transport_iff_keySim _ κ).2 hκ _ _ w _ hk hr
  obtain ⟨⟨c', y'⟩, hs, hk'⟩ := hκ _ _ none (c, y) hk₁ ⟨le_rfl, _, D.unit c y hy, rfl, rfl⟩
  have hs' := hs
  obtain ⟨hc, p, hp, -, e⟩ := hs
  have hy' : D.Φ y' := by
    have := D.formed hp c' hc le_rfl
    rwa [show p c' = y' from e] at this
  obtain ⟨h', e'⟩ := exists_hist_iff_run.2 ⟨hy', w ++ [none], rfl, hr₁.append (.single hs')⟩
  exact ⟨c', y', h', by simpa [List.reduceOption_append, hw] using e', hk'⟩

theorem hist_transport_iff_keySim {T V O K : Type} [PartialOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}
    {κ : T × V → K}
    (hd : ∀ s s', κ s = κ s' → s.1 = s'.1) (hE : ∀ o x y, Ev o x y → D.Φ y) :
    (∀ a a' c x x' y, κ (a, x) = κ (a', x') → ∀ h : Hist D Ev a c x y,
      ∃ c' y', ∃ h' : Hist D Ev a' c' x' y', h'.ops = h.ops ∧ κ (c, y) = κ (c', y')) ↔ KeySim (timed D Ev) κ := by
  refine ⟨fun H => ?_, fun hκ a a' c x x' y hk h => exists_hist_of_keySim hκ hk h⟩
  have wait {a c x y} (h : Hist D Ev a c x y) (e : h.ops = []) : (timed D Ev).step none (a, x) (c, y) := by
    induction h with
    | done a x hx => exact ⟨le_rfl, _, D.unit a x hx, rfl, rfl⟩
    | seg p hab hp hx r ih =>
      obtain ⟨hbc, q, hq, hqb, hqc⟩ := ih e
      classical
      refine ⟨hab.trans hbc, fun t => if t ≤ _ then p t else q t, D.L.glue hab hbc
        (D.L.ext (fun t _ h => (if_pos h).symm) hp) (D.L.ext (fun t h _ => ?_) hq), (if_pos hab).trans hx, ?_⟩
      · split_ifs with h'
        · exact (h'.antisymm h) ▸ hqb
        · rfl
      · dsimp only at hbc ⊢
        split_ifs with h'
        · exact (h'.antisymm hbc) ▸ hqb.symm.trans (h'.antisymm hbc ▸ hqc)
        · exact hqc
    | evt => simp [Hist.ops] at e
  have still {a c x y} (h : Hist D Ev a c x y) (hc : c = a) (e : h.ops = []) : x = y := by
    obtain ⟨-, p, -, h₁, h₂⟩ := wait h e
    subst hc
    exact h₁.symm.trans h₂
  have event {a c x y t o} (h : Hist D Ev a c x y) (hc : c = a) (e : h.ops = [(t, o)]) : Ev o x y := by
    induction h with
    | done => simp [Hist.ops] at e
    | seg p hab hp hx r ih =>
      obtain rfl := hab.antisymm (r.le.trans hc.le)
      exact hx ▸ ih hc e
    | evt o' h' r _ =>
      simp only [Hist.ops, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨-, rfl⟩, e⟩ := e
      exact still r hc e ▸ h'
  rintro ⟨a, x⟩ ⟨a', x'⟩ e ⟨c, y⟩ hk hs
  match e, hs with
  | none, ⟨hac, p, hp, hx, hy⟩ =>
    obtain rfl : p c = y := hy
    obtain ⟨c', y', h', e, hk'⟩ := H _ _ _ _ _ _ hk (.seg p hac hp hx (.done c _ (D.formed hp c hac le_rfl)))
    exact ⟨_, wait h' e, hk'⟩
  | some (t, o), ⟨ht, hc, h⟩ =>
    obtain rfl : c = a := hc
    obtain ⟨c', y', h', e, hk'⟩ := H _ _ _ _ _ _ hk (.evt o h (.done c y (hE o x y h)))
    have hc' : c' = a' := (hd _ _ hk').symm.trans (hd _ _ hk)
    exact ⟨(a', y'), ⟨ht.trans (hd _ _ hk), rfl, event h' hc' e⟩, hc' ▸ hk'⟩

theorem hist_transport_not_keySim_of_unformed :
    ∃ (D : SegmentLaw Unit Bool) (Ev : Unit → Bool → Bool → Prop) (κ : Unit × Bool → Unit),
      (∀ s s', κ s = κ s' → s.1 = s'.1) ∧
      (∀ a a' c x x' y, κ (a, x) = κ (a', x') → ∀ h : Hist D Ev a c x y,
        ∃ c' y', ∃ h' : Hist D Ev a' c' x' y', h'.ops = h.ops ∧ κ (c, y) = κ (c', y')) ∧ ¬ KeySim (timed D Ev) κ := by
  let D : SegmentLaw Unit Bool :=
    { L := ⟨fun _ _ _ => False, fun _ h => h, fun _ _ h _ => h, fun _ _ _ h => h⟩
      Φ := fun _ => False
      formed := fun h => h.elim
      unit := fun _ _ h => h }
  refine ⟨D, fun _ x _ => x = true, fun _ => (), fun _ _ _ => rfl, fun a a' c x x' y _ h => ?_, fun H => ?_⟩
  · exact (exists_hist_iff_run.1 ⟨h, rfl⟩).1.elim
  · obtain ⟨_, h, -⟩ := H ((), true) ((), false) (some ((), ())) ((), true) rfl ⟨rfl, rfl, rfl⟩
    exact Bool.false_ne_true h.2.2

theorem hist_transport_not_keySim_of_merged_dates :
    ∃ (D : SegmentLaw (Fin 2) Bool) (Ev : Unit → Bool → Bool → Prop) (κ : Fin 2 × Bool → Fin 2 × Bool),
      (∀ o x y, Ev o x y → D.Φ y) ∧
      (∀ a a' c x x' y, κ (a, x) = κ (a', x') → ∀ h : Hist D Ev a c x y,
        ∃ c' y', ∃ h' : Hist D Ev a' c' x' y', h'.ops = h.ops ∧ κ (c, y) = κ (c', y')) ∧ ¬ KeySim (timed D Ev) κ := by
  let D : SegmentLaw (Fin 2) Bool :=
    { L :=
        { Adm := fun a b p => a < b → p b = true
          ext := fun {a b p q} e h hab => (e b hab.le le_rfl) ▸ h hab
          glue := fun {a b c p} hab hbc h h' hac => by
            rcases hbc.eq_or_lt with rfl | hbc
            · exact h hac
            · exact h' hbc
          mono := fun {a b a' b' p} h1 h2 h3 h hab => by
            obtain rfl : b' = b := by omega
            exact h (h1.trans_lt hab) }
      Φ := fun _ => True
      formed := fun _ _ _ _ => trivial
      unit := fun _ _ _ h => (lt_irrefl _ h).elim }
  let Ev : Unit → Bool → Bool → Prop := fun _ x y => x = true ∧ y = true
  let κ : Fin 2 × Bool → Fin 2 × Bool := fun s => if s = (0, false) then (1, true) else s
  -- Waiting takes `(0, false)` to `(1, true)`, so what starts at the second can start at the first.
  have wait {c y} (h : Hist D Ev 1 c true y) : ∃ h' : Hist D Ev 0 c false y, h'.ops = h.ops :=
    ⟨.seg (fun t => decide (t = 1)) (by decide) (fun _ => by simp) (by simp) h, rfl⟩
  have start {a c x y} (h : Hist D Ev a c x y) :
      (a = 1 → x = true → c = 1 ∧ y = true) ∧ (a = 0 → x = false → (c = 0 ∧ y = false ∧ h.ops = []) ∨
        ∃ h' : Hist D Ev 1 c true y, h'.ops = h.ops) := by
    induction h with
    | done a x hx => exact ⟨fun h h' => ⟨h, h'⟩, fun h h' => .inl ⟨h, h', rfl⟩⟩
    | @seg a b c x y p hab hp hx r ih =>
      refine ⟨fun h h' => ?_, fun h h' => ?_⟩
      · obtain rfl : b = a := by omega
        exact ih.1 h (hx.trans h')
      · rcases hab.eq_or_lt with rfl | hab
        · exact ih.2 h (hx.trans h')
        · obtain rfl : b = 1 := by omega
          have copy : ∀ v, v = true → ∀ r : Hist D Ev 1 c v y, ∃ h' : Hist D Ev 1 c true y, h'.ops = r.ops := by
            rintro _ rfl r
            exact ⟨r, rfl⟩
          exact .inr (copy _ (hp hab) r)
    | evt o h r ih =>
      refine ⟨fun h1 _ => ih.1 h1 h.2, fun _ h' => ?_⟩
      exact (Bool.false_ne_true (h'.symm.trans h.1)).elim
  refine ⟨D, Ev, κ, fun _ _ _ _ => trivial, fun a a' c x x' y hk h => ?_, fun H => ?_⟩
  · have cases : (a, x) = (a', x') ∨ (a, x) = (0, false) ∧ (a', x') = (1, true) ∨
        (a, x) = (1, true) ∧ (a', x') = (0, false) := by
      revert hk
      generalize (a, x) = s
      generalize (a', x') = s'
      revert s s'
      decide
    rcases cases with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · cases e
      exact ⟨c, y, h, rfl, rfl⟩
    · cases e
      cases e'
      rcases (start h).2 rfl rfl with ⟨rfl, rfl, e⟩ | ⟨h', e⟩
      · exact ⟨1, true, .done 1 true trivial, e.symm, by decide⟩
      · exact ⟨c, y, h', e, rfl⟩
    · cases e
      cases e'
      obtain ⟨h', e⟩ := wait h
      exact ⟨c, y, h', e, rfl⟩
  · obtain ⟨_, h, -⟩ := H (1, true) (0, false) (some (1, ())) (1, true) (by decide) ⟨rfl, rfl, rfl, rfl⟩
    exact absurd h.1 (by decide)

end Cascade.Histories.Time
