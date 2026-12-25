import CascadeMemory.Histories.Time.CoupledHistories
import CascadeMemory.Histories.Time.ReadoutLifting

/-!
# Lifting and shared values for two coupled parts

Two parts have their own laws for segments, and a condition `C` binds their values at every instant
(`SegmentLaw.couple`).  In a joint step both parts take part at once, and the condition holds before and after it
(`pairStep`); a part that does nothing takes part by the relation `Eq`.

* The two segments may be given on different subdivisions of the interval (`couple_adm_iff_cells`).  The condition is
  needed at every instant: at the cuts alone it is not enough
  (`JointReturns.Examples.InteriorDisagreement.no_joint_history`).
* Let `C` depend only on readouts `π₁`, `π₂` of the parts.  The joint segments lift along the pair of readouts
  exactly when the segments of each part that some segment of the other can accompany do (`segLifts_couple_iff`), and so
  for joint steps (`stepLifts_pairStep_iff`).  With `exists_hist_of_lifts` this repeats a joint history from another
  pair of values.  The steps of a part that nothing accompanies need not lift
  (`Examples.UnaccompaniedStep.joint_lifts_alone_not`).
* A quantity that no step changes has one value at each instant (`visits_eq_of_steps_keep`).  So if `C` says that a
  quantity of the first part equals one of the second, and every step leaves one of the two parts as it is, then the
  common value has no jump at a step (`shared_value_unique`): a sequence of such steps at one instant never changes it.
  Only a segment does, or a step in which both parts change.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v w

variable {T : Type u} {V₁ V₂ K₁ K₂ : Type*} {O : Type w}

/-- Both parts take part in the step, and the pair is in `Φ` before and after it. -/
def pairStep (Φ : V₁ × V₂ → Prop) (A₁ : V₁ → V₁ → Prop) (A₂ : V₂ → V₂ → Prop) (x y : V₁ × V₂) : Prop :=
  A₁ x.1 y.1 ∧ A₂ x.2 y.2 ∧ Φ x ∧ Φ y

section Lifting
variable [LinearOrder T] {D₁ : SegmentLaw T V₁} {D₂ : SegmentLaw T V₂}

theorem couple_adm_iff_cells {C : V₁ → V₂ → Prop} {m n : ℕ} {c : Fin (m + 2) → T} {d : Fin (n + 2) → T}
    (hc : Monotone c) (hd : Monotone d) (h0 : d 0 = c 0) (h1 : d (Fin.last _) = c (Fin.last _)) {p : T → V₁ × V₂} :
    (D₁.couple D₂ C).L.Adm (c 0) (c (Fin.last _)) p ↔
      (∀ i : Fin (m + 1), D₁.L.Adm (c i.castSucc) (c i.succ) fun t => (p t).1) ∧
      (∀ i : Fin (n + 1), D₂.L.Adm (d i.castSucc) (d i.succ) fun t => (p t).2) ∧
      ∀ t, c 0 ≤ t → t ≤ c (Fin.last _) → C (p t).1 (p t).2 := by
  rw [← adm_iff_cells D₁.L hc, ← adm_iff_cells D₂.L hd, h0, h1]
  exact and_assoc

variable {π₁ : V₁ → K₁} {π₂ : V₂ → K₂} {J : K₁ → K₂ → Prop}

theorem segLifts_couple_iff :
    let D := D₁.couple D₂ fun x y => J (π₁ x) (π₂ y)
    SegLifts D.Φ D.L.Adm (Prod.map π₁ π₂) ↔
      SegLifts D₁.Φ (fun a c p => ∃ q : T → V₂, D.L.Adm a c fun t => (p t, q t)) π₁ ∧
      SegLifts D₂.Φ (fun a c q => ∃ p : T → V₁, D.L.Adm a c fun t => (p t, q t)) π₂ := by
  intro D
  constructor
  · refine fun H => ⟨?_, ?_⟩
    · rintro a c p hac ⟨q, hp⟩ x' hx' hπ
      have hf := D.formed hp a le_rfl hac
      obtain ⟨p', hp', e, h⟩ := H hac hp (x', q a) ⟨hx', hf.2.1, by dsimp only; rw [hπ]; exact hf.2.2⟩
        (Prod.ext hπ rfl)
      exact ⟨fun t => (p' t).1, ⟨fun t => (p' t).2, hp'⟩, congrArg Prod.fst e, fun t h1 h2 =>
        congrArg Prod.fst (h t h1 h2)⟩
    · rintro a c q hac ⟨p, hp⟩ x' hx' hπ
      have hf := D.formed hp a le_rfl hac
      obtain ⟨p', hp', e, h⟩ := H hac hp (p a, x') ⟨hf.1, hx', by dsimp only; rw [hπ]; exact hf.2.2⟩
        (Prod.ext rfl hπ)
      exact ⟨fun t => (p' t).2, ⟨fun t => (p' t).1, hp'⟩, congrArg Prod.snd e, fun t h1 h2 =>
        congrArg Prod.snd (h t h1 h2)⟩
  · rintro ⟨H₁, H₂⟩ a c p hac hp x' hx' hπ
    obtain ⟨p₁, ⟨_, h₁⟩, e₁, k₁⟩ := H₁ hac ⟨fun t => (p t).2, hp⟩ x'.1 hx'.1 (congrArg Prod.fst hπ)
    obtain ⟨p₂, ⟨_, h₂⟩, e₂, k₂⟩ := H₂ hac ⟨fun t => (p t).1, hp⟩ x'.2 hx'.2.1 (congrArg Prod.snd hπ)
    refine ⟨fun t => (p₁ t, p₂ t), ⟨⟨h₁.1.1, h₂.1.2⟩, fun t h1 h2 => ?_⟩, Prod.ext e₁ e₂, fun t h1 h2 =>
      Prod.ext (k₁ t h1 h2) (k₂ t h1 h2)⟩
    dsimp only
    rw [k₁ t h1 h2, k₂ t h1 h2]
    exact hp.2 t h1 h2

end Lifting

theorem stepLifts_pairStep_iff {Φ₁ : V₁ → Prop} {Φ₂ : V₂ → Prop} {A₁ : V₁ → V₁ → Prop} {A₂ : V₂ → V₂ → Prop}
    {π₁ : V₁ → K₁} {π₂ : V₂ → K₂} {J : K₁ → K₂ → Prop} :
    let Φ (x : V₁ × V₂) : Prop := Φ₁ x.1 ∧ Φ₂ x.2 ∧ J (π₁ x.1) (π₂ x.2)
    StepLifts Φ (pairStep Φ A₁ A₂) (Prod.map π₁ π₂) ↔
      StepLifts Φ₁ (fun x y => ∃ u v, pairStep Φ A₁ A₂ (x, u) (y, v)) π₁ ∧
      StepLifts Φ₂ (fun u v => ∃ x y, pairStep Φ A₁ A₂ (x, u) (y, v)) π₂ := by
  intro Φ
  constructor
  · refine fun H => ⟨?_, ?_⟩
    · rintro x y ⟨u, v, h⟩ x' hx' hπ
      obtain ⟨⟨y', v'⟩, h', hy, e⟩ := H h (x', u) ⟨hx', h.2.2.1.2.1, by dsimp only; rw [hπ]; exact h.2.2.1.2.2⟩
        (Prod.ext hπ rfl)
      exact ⟨y', ⟨u, v', h'⟩, hy.1, congrArg Prod.fst e⟩
    · rintro u v ⟨x, y, h⟩ u' hu' hπ
      obtain ⟨⟨y', v'⟩, h', hy, e⟩ := H h (x, u') ⟨h.2.2.1.1, hu', by dsimp only; rw [hπ]; exact h.2.2.1.2.2⟩
        (Prod.ext rfl hπ)
      exact ⟨v', ⟨x, y', h'⟩, hy.2.1, congrArg Prod.snd e⟩
  · rintro ⟨H₁, H₂⟩ x y h x' hx' hπ
    obtain ⟨y₁, ⟨_, _, h₁⟩, f₁, k₁⟩ := H₁ ⟨x.2, y.2, h⟩ x'.1 hx'.1 (congrArg Prod.fst hπ)
    obtain ⟨y₂, ⟨_, _, h₂⟩, f₂, k₂⟩ := H₂ ⟨x.1, y.1, h⟩ x'.2 hx'.2.1 (congrArg Prod.snd hπ)
    have hy : Φ (y₁, y₂) := ⟨f₁, f₂, by dsimp only; rw [k₁, k₂]; exact h.2.2.2.2.2⟩
    exact ⟨(y₁, y₂), ⟨h₁.1, h₂.2.1, hx', hy⟩, hy, Prod.ext k₁ k₂⟩

section Shared
variable {V A : Type*}

theorem visits_eq_of_steps_keep [PartialOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} (f : V → A) {a c : T}
    {x y : V} (h : Hist D Ev a c x y) (hf : ∀ s ∈ h.stepList, f s.post = f s.pre) {t : T} {v v' : V}
    (hv : h.Visits t v) (hv' : h.Visits t v') : f v = f v' := by
  have start {a c : T} {x y : V} (h : Hist D Ev a c x y) (hf : ∀ s ∈ h.stepList, f s.post = f s.pre) {v : V}
      (hv : h.Visits a v) : f v = f x := by
    induction h with
    | done => exact congrArg f hv.2
    | @seg a b _ _ _ p hab _ hx rest ih =>
      rcases hv with ⟨-, -, e⟩ | hv
      · exact congrArg f (e.trans hx)
      · obtain rfl := (rest.visits_time hv).1.antisymm hab
        exact (ih hf hv).trans (congrArg f hx)
    | evt o _ rest ih =>
      rcases hv with ⟨-, e⟩ | hv
      · exact congrArg f e
      · exact (ih (fun s hs => hf s (List.mem_cons_of_mem _ hs)) hv).trans (hf _ List.mem_cons_self)
  induction h with
  | done => exact congrArg f (hv.2.trans hv'.2.symm)
  | @seg _ b _ _ _ p _ _ _ rest ih =>
    have at_b {w} (h2 : t ≤ b) (hw : rest.Visits t w) : f w = f (p t) := by
      obtain rfl := h2.antisymm (rest.visits_time hw).1
      exact start rest hf hw
    rcases hv with ⟨-, h2, e⟩ | hv <;> rcases hv' with ⟨-, h2', e'⟩ | hv'
    exacts [congrArg f (e.trans e'.symm), e ▸ (at_b h2 hv').symm, e' ▸ at_b h2' hv, ih hf hv hv']
  | evt _ _ rest ih =>
    have hr s hs := hf s (List.mem_cons_of_mem _ hs)
    have at_a {w} (hw : rest.Visits _ w) := (start rest hr hw).trans (hf _ List.mem_cons_self)
    rcases hv with ⟨rfl, rfl⟩ | hv <;> rcases hv' with ⟨e, rfl⟩ | hv'
    exacts [rfl, (at_a hv').symm, by subst e; exact at_a hv, ih hr hv hv']

theorem shared_value_unique [LinearOrder T] {D₁ : SegmentLaw T V₁} {D₂ : SegmentLaw T V₂} {f : V₁ → A} {g : V₂ → A}
    {Ev : O → V₁ × V₂ → V₁ × V₂ → Prop} (hΦ : ∀ o x y, Ev o x y → (D₁.couple D₂ fun x y => f x = g y).Φ x)
    {a c : T} {x y : V₁ × V₂} (h : Hist (D₁.couple D₂ fun x y => f x = g y) Ev a c x y)
    (hone : ∀ s ∈ h.stepList, s.post.1 = s.pre.1 ∨ s.post.2 = s.pre.2) {t : T} {v v' : V₁ × V₂}
    (hv : h.Visits t v) (hv' : h.Visits t v') : f v.1 = f v'.1 := by
  refine visits_eq_of_steps_keep (fun v : V₁ × V₂ => f v.1) h (fun s hs => ?_) hv hv'
  have hpre := (h.visits_formed hΦ (h.stepList_visits hs).1).2.2
  have hpost := (h.visits_formed hΦ (h.stepList_visits hs).2).2.2
  exact (hone s hs).elim (fun e => congrArg f e) fun e => hpost.trans ((congrArg g e).trans hpre.symm)

end Shared

namespace Examples.UnaccompaniedStep

/-- The value of the second part is a hidden bit and a level; the level `2` is formed only with the bit `true`. -/
def Φ₂ (x : Bool × Fin 3) : Prop := x.2 = 2 → x.1 = true

/-- The first part supplies the level `0` or `1`, which the second is to have. -/
def level (b : Bool) : Fin 3 := if b then 1 else 0

/-- The formed pairs. -/
def Φ (x : Bool × (Bool × Fin 3)) : Prop := True ∧ Φ₂ x.2 ∧ level x.1 = x.2.2

theorem joint_lifts_alone_not :
    StepLifts Φ (pairStep Φ (fun x y => x = false ∧ y = true) fun x y => y.1 = x.1) (Prod.map id Prod.snd) ∧
      ¬ StepLifts Φ₂ (fun x y => Φ₂ x ∧ Φ₂ y ∧ y.1 = x.1) Prod.snd := by
  constructor
  · rintro ⟨x, b, k⟩ ⟨y, b', k'⟩ ⟨⟨h1, h2⟩, -, -, -, -, h3⟩ ⟨x', b₁, k₁⟩ hx' hπ
    obtain rfl : y = true := h2
    obtain rfl : 1 = k' := h3
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hy : Φ (true, b₁, 1) := ⟨trivial, fun h => absurd h h12, rfl⟩
    exact ⟨(true, b₁, 1), ⟨⟨(congrArg Prod.fst hπ).trans h1, rfl⟩, rfl, hx', hy⟩, hy, rfl⟩
  · intro H
    obtain ⟨⟨b, k⟩, ⟨-, h1, h2⟩, -, h3⟩ := H (x := (true, 0)) (y := (true, 2)) ⟨nofun, fun _ => rfl, rfl⟩
      (false, 0) nofun rfl
    exact Bool.false_ne_true (h2.symm.trans (h1 h3))

end Examples.UnaccompaniedStep

end Cascade.Histories.Time
