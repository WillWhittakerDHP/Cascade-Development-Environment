import CascadeMemory.Histories.JointReturns.SharedOccurrences
import CascadeMemory.Histories.Time.ReadoutLifting
import CascadeMemory.Histories.Time.SimultaneousSteps

/-!
# Timed histories of two coupled parts

Two parts live on one time line.  They take the operations of both alphabets together, one part keeps its value at an
operation outside its alphabet (`JointReturns.sync`), and a condition may bind their values at every instant
(`SegmentLaw.couple`).

* Let a map of values carry formed values to formed values and admissible segments to admissible segments, and let each
  step become a step of a second kind, or leave the image as it is.  Then the image of a history is a history with the
  corresponding log, and it visits exactly the images of the values visited (`Hist.exists_map`).
* So a joint history projects to a history of each part, with the operations of its alphabet and the same values
  (`Hist.exists_fst`, `Hist.exists_snd`).
* Without a binding condition, histories of the parts with these operations come from a joint history exactly when the
  operations are listed in order of time (`exists_hist_couple_iff`).  The parts may be cut into segments at different
  instants.  With a binding condition the values between operations matter as well
  (`exists_joint_hist_iff` in `GapBehaviours.lean`).
* A history whose first operation is dated `t` is an uneventful history up to `t`, the operation, and the rest
  (`exists_hist_cons_iff`); an uneventful history is a single segment (`exists_hist_nil_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open JointReturns (sync proj)

universe u v v₁ v₂ w

/-- The readout `f` of the behaviour is admitted. -/
def IntervalLaw.comap {T : Type u} {V : Type v} {W : Type w} [LE T] (f : V → W) (L : IntervalLaw T W) :
    IntervalLaw T V where
  Adm a b p := L.Adm a b fun t => f (p t)
  ext h := L.ext fun t h1 h2 => congrArg f (h t h1 h2)
  glue := L.glue
  mono := L.mono

/-- Each part follows its own law, and `C` binds their values at every instant. -/
def SegmentLaw.couple {T : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [LinearOrder T] (D₁ : SegmentLaw T V₁)
    (D₂ : SegmentLaw T V₂) (C : V₁ → V₂ → Prop) : SegmentLaw T (V₁ × V₂) where
  L := ((D₁.L.comap Prod.fst).inf (D₂.L.comap Prod.snd)).inf (.always fun x => C x.1 x.2)
  Φ x := D₁.Φ x.1 ∧ D₂.Φ x.2 ∧ C x.1 x.2
  formed h t h1 h2 := ⟨D₁.formed h.1.1 t h1 h2, D₂.formed h.1.2 t h1 h2, h.2 t h1 h2⟩
  unit a _ hx := ⟨⟨D₁.unit a _ hx.1, D₂.unit a _ hx.2.1⟩, fun _ _ _ => hx.2.2⟩

section One
variable {T V O : Type*}

section Append
variable [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a b c t : T} {x y z : V}

theorem exists_hist_append {u v : List (T × O)} (h₁ : ∃ h : Hist D Ev a b x z, h.ops = u)
    (h₂ : ∃ h : Hist D Ev b c z y, h.ops = v) : ∃ h : Hist D Ev a c x y, h.ops = u ++ v := by
  obtain ⟨h₁, rfl⟩ := h₁
  obtain ⟨h₂, rfl⟩ := h₂
  exact ⟨h₁.append h₂, h₁.ops_append h₂⟩

theorem exists_hist_cons_iff (hΦ : ∀ o x z, Ev o x z → D.Φ x) {o : O} {l : List (T × O)} :
    (∃ h : Hist D Ev a c x y, h.ops = (t, o) :: l) ↔ ∃ z z', (∃ h : Hist D Ev a t x z, h.ops = []) ∧ Ev o z z' ∧
      ∃ h : Hist D Ev t c z' y, h.ops = l := by
  constructor
  · rintro ⟨h, e⟩
    obtain ⟨z, z', p, r, h1, h2, h3, -⟩ := h.exists_first_step hΦ e
    exact ⟨z, z', ⟨p, h2⟩, h1, r, h3⟩
  · rintro ⟨z, z', h, hE, r, e⟩
    exact exists_hist_append h ⟨.evt o hE r, congrArg (_ :: ·) e⟩

end Append

variable [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c t : T} {x y : V}

theorem Hist.exists_map {W O' : Type*} {D' : SegmentLaw T W} {Ev' : O' → W → W → Prop} (f : V → W)
    (part : O → Option O') (hΦ : ∀ x, D.Φ x → D'.Φ (f x))
    (hL : ∀ a c p, a ≤ c → D.L.Adm a c p → D'.L.Adm a c fun t => f (p t))
    (hstep : ∀ o x y, Ev o x y → ∀ o', part o = some o' → Ev' o' (f x) (f y))
    (hnone : ∀ o x y, Ev o x y → part o = none → f y = f x) (h : Hist D Ev a c x y) :
    ∃ h' : Hist D' Ev' a c (f x) (f y), h'.ops = h.ops.filterMap (fun e => (part e.2).map (e.1, ·)) ∧
      ∀ t w, h'.Visits t w ↔ ∃ v, h.Visits t v ∧ f v = w := by
  induction h with
  | done a x hx =>
    exact ⟨.done a _ (hΦ x hx), rfl, fun t w => ⟨fun h => ⟨x, ⟨h.1, rfl⟩, h.2.symm⟩, fun ⟨v, h, e⟩ =>
      ⟨h.1, e.symm.trans (congrArg f h.2)⟩⟩⟩
  | seg p hab hp hx rest ih =>
    obtain ⟨r, e, hv⟩ := ih
    refine ⟨.seg (fun t => f (p t)) hab (hL _ _ p hab hp) (congrArg f hx) r, e, fun t w => ?_⟩
    simp only [Hist.Visits, hv, or_and_right, exists_or]
    exact or_congr_left ⟨fun ⟨h1, h2, h3⟩ => ⟨p t, ⟨h1, h2, rfl⟩, h3.symm⟩, fun ⟨v, ⟨h1, h2, h3⟩, e⟩ =>
      ⟨h1, h2, e.symm.trans (congrArg f h3)⟩⟩
  | @evt a c x z y o ho rest ih =>
    obtain ⟨r, e, hv⟩ := ih
    have hx (t : T) (w : W) : (t = a ∧ w = f x) ↔ ∃ v, (t = a ∧ v = x) ∧ f v = w :=
      ⟨fun h => ⟨x, ⟨h.1, rfl⟩, h.2.symm⟩, fun ⟨v, h, e⟩ => ⟨h.1, e.symm.trans (congrArg f h.2)⟩⟩
    rcases ho' : part o with _ | o'
    · have hz := hnone o x z ho ho'
      rw [← hz]
      refine ⟨r, by simp [Hist.ops, ho', e], fun t w => ?_⟩
      simp only [Hist.Visits, or_and_right, exists_or, ← hv, ← hx, ← hz]
      exact ⟨.inr, fun h => h.elim (fun ⟨e, e'⟩ => by subst e; subst e'; exact r.visits_start) id⟩
    · refine ⟨.evt o' (hstep o x z ho o' ho') r, by simp [Hist.ops, ho', e], fun t w => ?_⟩
      simp only [Hist.Visits, or_and_right, exists_or, ← hv, ← hx]

theorem exists_hist_nil_iff :
    (∃ h : Hist D Ev a c x y, h.ops = []) ↔ a ≤ c ∧ ∃ p, D.L.Adm a c p ∧ p a = x ∧ p c = y := by
  constructor
  · rintro ⟨h, e⟩
    obtain ⟨p, hp, hx, hy, -⟩ := exists_segment_of_no_step h e
    exact ⟨h.le, p, hp, hx, hy⟩
  · rintro ⟨hac, p, hp, rfl, rfl⟩
    exact ⟨.seg p hac hp rfl (.done c _ (D.formed hp c hac le_rfl)), rfl⟩

theorem exists_hist_split (hΦ : ∀ o x z, Ev o x z → D.Φ x) {l : List (T × O)} (h1 : a ≤ t)
    (h2 : t ≤ c) (hl : ∀ e ∈ l, t ≤ e.1) (h : ∃ h : Hist D Ev a c x y, h.ops = l) :
    ∃ z, (∃ h : Hist D Ev a t x z, h.ops = []) ∧ ∃ h : Hist D Ev t c z y, h.ops = l := by
  have cut {c y} (h2 : t ≤ c) (h : ∃ h : Hist D Ev a c x y, h.ops = []) :
      ∃ z, (∃ h : Hist D Ev a t x z, h.ops = []) ∧ ∃ h : Hist D Ev t c z y, h.ops = [] := by
    obtain ⟨-, p, hp, hx, hy⟩ := exists_hist_nil_iff.1 h
    exact ⟨p t, exists_hist_nil_iff.2 ⟨h1, p, D.L.mono le_rfl h1 h2 hp, hx, rfl⟩,
      exists_hist_nil_iff.2 ⟨h2, p, D.L.mono h1 h2 le_rfl hp, rfl, hy⟩⟩
  match l with
  | [] => exact cut h2 h
  | (t', o) :: l =>
    obtain ⟨z, z', hw, hE, r⟩ := (exists_hist_cons_iff hΦ).1 h
    obtain ⟨m, hm, hr⟩ := cut (hl _ List.mem_cons_self) hw
    exact ⟨m, hm, (exists_hist_cons_iff hΦ).2 ⟨z, z', hr, hE, r⟩⟩

end One

section Two
variable {T V₁ V₂ O : Type} [LinearOrder T] {D₁ : SegmentLaw T V₁} {D₂ : SegmentLaw T V₂}
  {Ev₁ : O → V₁ → V₁ → Prop} {Ev₂ : O → V₂ → V₂ → Prop} {A B : O → Prop} [DecidablePred A] [DecidablePred B]
  {a c : T} {x y : V₁ × V₂}

omit [LinearOrder T] [DecidablePred B] in
theorem filterMap_ite_eq_proj (l : List (T × O)) :
    l.filterMap (fun e => (if A e.2 then some e.2 else none).map (e.1, ·)) = proj (fun e : T × O => A e.2) l := by
  induction l with
  | nil => rfl
  | cons e l ih => by_cases hA : A e.2 <;> simp_all [proj]

omit [DecidablePred B] in
theorem Hist.exists_fst {C : V₁ → V₂ → Prop} (h : Hist (D₁.couple D₂ C) (sync ⟨Ev₁⟩ ⟨Ev₂⟩ A B).step a c x y) :
    ∃ h₁ : Hist D₁ Ev₁ a c x.1 y.1, h₁.ops = proj (fun e : T × O => A e.2) h.ops ∧
      ∀ t v, h₁.Visits t v ↔ ∃ w, h.Visits t (v, w) := by
  obtain ⟨h₁, e, hv⟩ := Hist.exists_map (D := D₁.couple D₂ C) (D' := D₁) (Ev' := Ev₁) Prod.fst
    (fun o => if A o then some o else none)
    (fun _ h => h.1) (fun _ _ _ _ h => h.1.1)
    (fun o x y ho o₁ e => by split_ifs at e with hA; cases e; exact ho.1 hA)
    (fun o x y ho e => ho.2.1 (by simpa using e)) h
  exact ⟨h₁, e.trans (filterMap_ite_eq_proj _), fun t v => (hv t v).trans (by simp)⟩

omit [DecidablePred A] in
theorem Hist.exists_snd {C : V₁ → V₂ → Prop} (h : Hist (D₁.couple D₂ C) (sync ⟨Ev₁⟩ ⟨Ev₂⟩ A B).step a c x y) :
    ∃ h₂ : Hist D₂ Ev₂ a c x.2 y.2, h₂.ops = proj (fun e : T × O => B e.2) h.ops ∧
      ∀ t w, h₂.Visits t w ↔ ∃ v, h.Visits t (v, w) := by
  obtain ⟨h₂, e, hv⟩ := Hist.exists_map (D := D₁.couple D₂ C) (D' := D₂) (Ev' := Ev₂) Prod.snd
    (fun o => if B o then some o else none)
    (fun _ h => h.2.1) (fun _ _ _ _ h => h.1.2)
    (fun o x y ho o₂ e => by split_ifs at e with hB; cases e; exact ho.2.2.1 hB)
    (fun o x y ho e => ho.2.2.2 (by simpa using e)) h
  exact ⟨h₂, e.trans (filterMap_ite_eq_proj _), fun t v => (hv t v).trans (by simp)⟩

theorem exists_hist_couple_iff (h₁ : ∀ o x z, Ev₁ o x z → D₁.Φ x) (h₂ : ∀ o x z, Ev₂ o x z → D₂.Φ x)
    {l : List (T × O)} (hl : ∀ e ∈ l, A e.2 ∨ B e.2) :
    (∃ h : Hist (D₁.couple D₂ fun _ _ => True) (sync ⟨Ev₁⟩ ⟨Ev₂⟩ A B).step a c x y, h.ops = l) ↔
      l.Pairwise (·.1 ≤ ·.1) ∧
        (∃ h : Hist D₁ Ev₁ a c x.1 y.1, h.ops = proj (fun e : T × O => A e.2) l) ∧
        ∃ h : Hist D₂ Ev₂ a c x.2 y.2, h.ops = proj (fun e : T × O => B e.2) l := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.ops_sorted, h.exists_fst.imp fun _ h => h.1, h.exists_snd.imp fun _ h => h.1⟩
  rintro ⟨hs, H₁, H₂⟩
  have both {a c x y} (r₁ : ∃ h : Hist D₁ Ev₁ a c x.1 y.1, h.ops = [])
      (r₂ : ∃ h : Hist D₂ Ev₂ a c x.2 y.2, h.ops = []) :
      ∃ h : Hist (D₁.couple D₂ fun _ _ => True) (sync ⟨Ev₁⟩ ⟨Ev₂⟩ A B).step a c x y, h.ops = [] := by
    obtain ⟨hac, p, hp, hx, hy⟩ := exists_hist_nil_iff.1 r₁
    obtain ⟨-, q, hq, hx', hy'⟩ := exists_hist_nil_iff.1 r₂
    exact exists_hist_nil_iff.2 ⟨hac, fun t => (p t, q t), ⟨⟨hp, hq⟩, fun _ _ _ => trivial⟩, Prod.ext hx hx',
      Prod.ext hy hy'⟩
  induction l generalizing a x with
  | nil => exact both H₁ H₂
  | cons e l ih =>
    obtain ⟨t, o⟩ := e
    obtain ⟨ht, hs⟩ := List.pairwise_cons.1 hs
    have ih {a x} := @ih a x (fun e he => hl e (List.mem_cons_of_mem _ he)) hs
    -- both parts have come to the date of the first operation
    suffices ∃ z z', (∃ h : Hist D₁ Ev₁ a t x.1 z.1, h.ops = []) ∧ (∃ h : Hist D₂ Ev₂ a t x.2 z.2, h.ops = []) ∧
        (sync ⟨Ev₁⟩ ⟨Ev₂⟩ A B).step o z z' ∧
        (∃ h : Hist D₁ Ev₁ t c z'.1 y.1, h.ops = proj (fun e : T × O => A e.2) l) ∧
        ∃ h : Hist D₂ Ev₂ t c z'.2 y.2, h.ops = proj (fun e : T × O => B e.2) l by
      obtain ⟨z, z', w₁, w₂, hE, r₁, r₂⟩ := this
      obtain ⟨r, e⟩ := ih r₁ r₂
      exact exists_hist_append (both w₁ w₂) ⟨.evt o hE r, congrArg (_ :: ·) e⟩
    have later (P : O → Prop) [DecidablePred P] : ∀ e ∈ proj (fun e : T × O => P e.2) l, t ≤ e.1 := fun e he =>
      ht e (List.mem_of_mem_filter he)
    by_cases hA : A o <;> by_cases hB : B o
    · rw [JointReturns.proj_cons_pos (a := (t, o)) (fun e : T × O => A e.2) hA] at H₁
      rw [JointReturns.proj_cons_pos (a := (t, o)) (fun e : T × O => B e.2) hB] at H₂
      obtain ⟨z₁, z₁', w₁, e₁, r₁⟩ := (exists_hist_cons_iff h₁).1 H₁
      obtain ⟨z₂, z₂', w₂, e₂, r₂⟩ := (exists_hist_cons_iff h₂).1 H₂
      exact ⟨(z₁, z₂), (z₁', z₂'), w₁, w₂, ⟨fun _ => e₁, fun h => (h hA).elim, fun _ => e₂, fun h => (h hB).elim⟩,
        r₁, r₂⟩
    · rw [JointReturns.proj_cons_pos (a := (t, o)) (fun e : T × O => A e.2) hA] at H₁
      rw [JointReturns.proj_cons_neg (a := (t, o)) (fun e : T × O => B e.2) hB] at H₂
      obtain ⟨z₁, z₁', w₁, e₁, r₁⟩ := (exists_hist_cons_iff h₁).1 H₁
      obtain ⟨z₂, w₂, r₂⟩ := exists_hist_split h₂ w₁.choose.le r₁.choose.le (later B) H₂
      exact ⟨(z₁, z₂), (z₁', z₂), w₁, w₂, ⟨fun _ => e₁, fun h => (h hA).elim, fun h => (hB h).elim, fun _ => rfl⟩,
        r₁, r₂⟩
    · rw [JointReturns.proj_cons_neg (a := (t, o)) (fun e : T × O => A e.2) hA] at H₁
      rw [JointReturns.proj_cons_pos (a := (t, o)) (fun e : T × O => B e.2) hB] at H₂
      obtain ⟨z₂, z₂', w₂, e₂, r₂⟩ := (exists_hist_cons_iff h₂).1 H₂
      obtain ⟨z₁, w₁, r₁⟩ := exists_hist_split h₁ w₂.choose.le r₂.choose.le (later A) H₁
      exact ⟨(z₁, z₂), (z₁, z₂'), w₁, w₂, ⟨fun h => (hA h).elim, fun _ => rfl, fun _ => e₂, fun h => (h hB).elim⟩,
        r₁, r₂⟩
    · exact ((hl _ List.mem_cons_self).elim hA hB).elim

end Two

end Cascade.Histories.Time
