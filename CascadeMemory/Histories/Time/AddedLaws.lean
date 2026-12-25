import CascadeMemory.Histories.Time.ReadoutLifting

/-!
# Lifting when a further law is imposed

Let a family of behaviours lift along a readout `π`, and let a further condition `J` be imposed on them.  The rest still
lifts, for every family and every set of formed values, exactly when `J` passes from each behaviour to every other with
the same readouts and another start (`segLifts_and_iff`).  In particular a law that reads behaviours through `π` alone
keeps lifting, and so does a condition on steps that reads their two values through `π` (`SegLifts.inf`,
`StepLifts.and`).

A law that reads more can destroy it.  In the example the second component is kept, and the readout is the first.  All
segments lift.  If `(true, true)` is forbidden, they do not: the readout can turn `true` from `(false, false)` and not
from `(false, true)` (`Examples.HiddenPart.lifts_and_not`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v

variable {T : Type u} {V : Type v} {K : Type*} {π : V → K}

theorem segLifts_and_iff [Preorder T] {J : T → T → (T → V) → Prop} :
    (∀ (Φ : V → Prop) (A : T → T → (T → V) → Prop), SegLifts Φ A π → SegLifts Φ (fun a c p => A a c p ∧ J a c p) π) ↔
      ∀ a c p p', a ≤ c → (∀ t, a ≤ t → t ≤ c → π (p' t) = π (p t)) → p' a ≠ p a → J a c p → J a c p' := by
  constructor
  · intro H a c p p' hac he hne hp
    have hA : SegLifts (fun x => x = p a ∨ x = p' a) (fun a' c' q => (a' = a ∧ c' = c) ∧ (q = p ∨ q = p')) π := by
      rintro a c q - ⟨⟨rfl, rfl⟩, hq⟩ x' hx' -
      have hq' t (h1 : a ≤ t) (h2 : t ≤ c) : π (q t) = π (p t) := by
        rcases hq with rfl | rfl
        exacts [rfl, he t h1 h2]
      rcases hx' with rfl | rfl
      · exact ⟨p, ⟨⟨rfl, rfl⟩, .inl rfl⟩, rfl, fun t h1 h2 => (hq' t h1 h2).symm⟩
      · exact ⟨p', ⟨⟨rfl, rfl⟩, .inr rfl⟩, rfl, fun t h1 h2 => (he t h1 h2).trans (hq' t h1 h2).symm⟩
    obtain ⟨q, ⟨⟨-, hq⟩, hJ⟩, hqa, -⟩ := H _ _ hA hac ⟨⟨⟨rfl, rfl⟩, .inl rfl⟩, hp⟩ (p' a) (.inr rfl) (he a le_rfl hac)
    rcases hq with rfl | rfl
    exacts [absurd hqa.symm hne, hJ]
  · rintro H Φ A hA a c p hac ⟨hp, hJ⟩ x' hx' hπ
    by_cases e : x' = p a
    · exact ⟨p, ⟨hp, hJ⟩, e.symm, fun _ _ _ => rfl⟩
    · obtain ⟨p', hp', ha, he⟩ := hA hac hp x' hx' hπ
      exact ⟨p', ⟨hp', H a c p p' hac he (ha.trans_ne e) hJ⟩, ha, he⟩

theorem SegLifts.inf [LinearOrder T] {Φ : V → Prop} {L : IntervalLaw T V} (h : SegLifts Φ L.Adm π)
    {J : IntervalLaw T V}
    (hJ : ∀ a c p p', (∀ t, a ≤ t → t ≤ c → π (p' t) = π (p t)) → J.Adm a c p → J.Adm a c p') :
    SegLifts Φ (L.inf J).Adm π :=
  segLifts_and_iff.2 (fun a c p p' _ he _ => hJ a c p p' he) Φ L.Adm h

theorem StepLifts.and {Φ : V → Prop} {R J : V → V → Prop} (h : StepLifts Φ R π)
    (hJ : ∀ x y x' y', π x' = π x → π y' = π y → J x y → J x' y') : StepLifts Φ (fun x y => R x y ∧ J x y) π := by
  rintro x y ⟨hR, hxy⟩ x' hx' hπ
  obtain ⟨y', hR', hy', e⟩ := h hR x' hx' hπ
  exact ⟨y', ⟨hR', hJ x y x' y' hπ e hxy⟩, hy', e⟩

namespace Examples.HiddenPart

/-- The second component is kept. -/
def L : IntervalLaw ℕ (Bool × Bool) := .const Prod.snd

/-- `(true, true)` is forbidden throughout. -/
def J : IntervalLaw ℕ (Bool × Bool) := .always (· ≠ (true, true))

theorem lifts_and_not :
    SegLifts (fun _ => True) L.Adm Prod.fst ∧ ¬ SegLifts (fun _ => True) (L.inf J).Adm Prod.fst := by
  constructor
  · intro a c p _ hp x' _ hπ
    exact ⟨fun t => ((p t).1, x'.2), fun _ _ _ => rfl, Prod.ext hπ.symm rfl, fun _ _ _ => rfl⟩
  · intro h
    obtain ⟨p, ⟨hc, hJ⟩, h0, hp⟩ := h (a := 0) (c := 1) (p := fun t => (decide (t = 1), false)) zero_le_one
      ⟨fun _ _ _ => rfl, fun _ _ _ => by simp⟩ (false, true) trivial rfl
    have h1 := hp 1 zero_le_one le_rfl
    have h2 := hc 1 zero_le_one le_rfl
    rw [h0] at h2
    exact hJ 1 zero_le_one le_rfl (Prod.ext (h1.trans rfl) h2)

end Examples.HiddenPart

end Cascade.Histories.Time
