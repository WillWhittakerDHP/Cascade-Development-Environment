import Mathlib.Data.Set.Piecewise
import Mathlib.Order.Interval.Set.Defs

/-!
# Laws on intervals of time

An interval law admits or refuses a behaviour on each closed interval, reads it there alone, passes to subintervals and
glues at a shared instant (`IntervalLaw`).  A condition required at every instant is one, and at a single instant it is
the condition itself (`always_self_iff`); so are a readout kept from the start of the interval (`const`) and the
conjunction of two laws (`inf`).  Two behaviours that agree at `c`, the first followed up to `c` and the second from
there, are admitted together exactly when each is on its own part (`adm_piecewise_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

universe u v

/-- `Adm a b p` says that the law admits the behaviour `p` on `[a, b]`. -/
structure IntervalLaw (T : Type u) (V : Type v) [LE T] where
  Adm : T → T → (T → V) → Prop
  ext : ∀ {a b : T} {p q : T → V}, (∀ t, a ≤ t → t ≤ b → p t = q t) → Adm a b p → Adm a b q
  glue : ∀ {a b c : T} {p : T → V}, a ≤ b → b ≤ c → Adm a b p → Adm b c p → Adm a c p
  mono : ∀ {a b a' b' : T} {p : T → V}, a ≤ a' → a' ≤ b' → b' ≤ b → Adm a b p → Adm a' b' p

namespace IntervalLaw
variable {T : Type u} {V : Type v} {A : Type*} [LinearOrder T]

/-- `Φ` holds at every instant of the interval, its ends included. -/
def always (Φ : V → Prop) : IntervalLaw T V where
  Adm a b p := ∀ t, a ≤ t → t ≤ b → Φ (p t)
  ext h hp t h1 h2 := h t h1 h2 ▸ hp t h1 h2
  glue _ _ h₁ h₂ t h1 h2 := (le_total t _).elim (h₁ t h1) fun h => h₂ t h h2
  mono h1 _ h3 hp t ht1 ht2 := hp t (h1.trans ht1) (ht2.trans h3)

theorem always_self_iff {Φ : V → Prop} {a : T} {p : T → V} : (always Φ).Adm a a p ↔ Φ (p a) :=
  ⟨fun h => h a le_rfl le_rfl, fun h _ h1 h2 => le_antisymm h1 h2 ▸ h⟩

/-- The readout `f` keeps the value that it has at the start of the interval. -/
def const (f : V → A) : IntervalLaw T V where
  Adm a b p := ∀ t, a ≤ t → t ≤ b → f (p t) = f (p a)
  ext h hp t h1 h2 := by rw [← h t h1 h2, ← h _ le_rfl (h1.trans h2), hp t h1 h2]
  glue hab _ h₁ h₂ t h1 h2 := (le_total t _).elim (h₁ t h1) fun h => (h₂ t h h2).trans (h₁ _ hab le_rfl)
  mono h1 h2 h3 hp t ht1 ht2 := (hp t (h1.trans ht1) (ht2.trans h3)).trans (hp _ h1 (h2.trans h3)).symm

/-- Both laws hold. -/
def inf (L M : IntervalLaw T V) : IntervalLaw T V where
  Adm a b p := L.Adm a b p ∧ M.Adm a b p
  ext h hp := ⟨L.ext h hp.1, M.ext h hp.2⟩
  glue hab hbc h₁ h₂ := ⟨L.glue hab hbc h₁.1 h₂.1, M.glue hab hbc h₁.2 h₂.2⟩
  mono h1 h2 h3 hp := ⟨L.mono h1 h2 h3 hp.1, M.mono h1 h2 h3 hp.2⟩

theorem adm_piecewise_iff (L : IntervalLaw T V) {a c b : T} [∀ t, Decidable (t ∈ Iic c)] {p q : T → V}
    (hac : a ≤ c) (hcb : c ≤ b) (h : p c = q c) : L.Adm a b ((Iic c).piecewise p q) ↔ L.Adm a c p ∧ L.Adm c b q := by
  have left t (_ : a ≤ t) (ht : t ≤ c) : (Iic c).piecewise p q t = p t := piecewise_eq_of_mem _ _ _ ht
  have right t (ht : c ≤ t) (_ : t ≤ b) : (Iic c).piecewise p q t = q t := by
    rcases ht.eq_or_lt with rfl | ht
    · exact (piecewise_eq_of_mem _ _ _ le_rfl).trans h
    · exact piecewise_eq_of_notMem _ _ _ ht.not_ge
  exact ⟨fun H => ⟨L.ext left (L.mono le_rfl hac hcb H), L.ext right (L.mono hac hcb le_rfl H)⟩, fun H =>
    L.glue hac hcb (L.ext (fun t h1 h2 => (left t h1 h2).symm) H.1) (L.ext (fun t h1 h2 => (right t h1 h2).symm) H.2)⟩

end IntervalLaw

end Cascade.Histories.Time
