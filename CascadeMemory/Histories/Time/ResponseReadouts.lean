import CascadeMemory.Histories.Time.CoupledHistories
import CascadeMemory.Histories.Time.PrescribedIncrements
import CascadeMemory.Histories.Time.ReadoutLifting
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Readouts of a system whose response depends on a drive and a hidden parameter

The values are pairs `(b, u)` of a parameter `b`, which no segment changes, and a drive `u`, whose behaviours a law `J`
gives (`SegmentLaw.driven`).  The response is a function `f b u`.  A context may confine the values to `C` at every
instant (`SegmentLaw.confine`).

* The segments lift along the parameter's class `k b`, the drive and the present response exactly when, for two
  parameters of one class, equal responses at the start of a behaviour of the drive are equal at its end
  (`segLifts_response_iff`).  If `J` joins any two formed drives, this says that two response curves of one class that
  meet are equal (`segLifts_response_iff_curves`).
* The segments that stay in `C` lift along `k b` and the drive exactly when a behaviour of the drive that keeps one
  parameter of a class in `C` keeps every other one there that it finds there at the start (`segLifts_confine_iff`).
* They lift along the parameter alone exactly when what the drive can do in `C` over a given interval does not depend
  on its start (`segLifts_parameter_iff`), as when the drive may rest (`segLifts_parameter_of_rest`).  A drive that has
  to rise, with a bound on it, is a case where they do not (`Examples.forced_rise_not_segLifts`).
* A step changes the parameter by `g` and keeps the drive.  Within `C` it lifts along the parameter alone exactly when,
  if it is possible at one drive, it is possible at every drive in `C` (`stepLifts_parameter_iff`).  If the step raises
  no response, this holds of every upper bound on the response (`stepLifts_of_upper_bound`), and it can fail of a lower
  bound (`Examples.lower_bound_not_stepLifts`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v w

section Defs
variable {T : Type u} [LinearOrder T]

/-- The values `(b, u)` in which no segment changes `b`, and `u` follows the law `J`. -/
def SegmentLaw.driven {U : Type v} (J : SegmentLaw T U) (B : Type w) : SegmentLaw T (B × U) where
  L := (IntervalLaw.const Prod.fst).inf (J.L.comap Prod.snd)
  Φ x := J.Φ x.2
  formed h := J.formed h.2
  unit a x hx := ⟨fun _ _ _ => rfl, J.unit a x.2 hx⟩

/-- The segments of `D` whose values are in `C` at every instant. -/
def SegmentLaw.confine {V : Type v} (D : SegmentLaw T V) (C : V → Prop) : SegmentLaw T V where
  L := D.L.inf (.always C)
  Φ x := D.Φ x ∧ C x
  formed h t h1 h2 := ⟨D.formed h.1 t h1 h2, h.2 t h1 h2⟩
  unit a x hx := ⟨D.unit a x hx.1, fun _ _ _ => hx.2⟩

end Defs

section Segments
variable {T : Type u} [LinearOrder T] {U : Type v} {B : Type w} {K A : Type*} {J : SegmentLaw T U} {k : B → K}
  {C : B × U → Prop}

theorem driven_adm_pair {a c : T} {b : B} {q : T → U} :
    (J.driven B).L.Adm a c (fun t => (b, q t)) ↔ J.L.Adm a c q :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ _ => rfl, h⟩⟩

theorem segLifts_response_iff {f : B → U → A} :
    SegLifts (J.driven B).Φ (J.driven B).L.Adm (fun x => (k x.1, x.2, f x.1 x.2)) ↔
      ∀ b b', k b = k b' → ∀ a c q, a ≤ c → J.L.Adm a c q → f b (q a) = f b' (q a) → f b (q c) = f b' (q c) := by
  constructor
  · intro H b b' hk a c q hac hq h
    obtain ⟨p, hp, h0, he⟩ := H hac (driven_adm_pair (b := b).2 hq) (b', q a) (J.formed hq a le_rfl hac)
      (by simp only [hk, h])
    have h1 := he c hac le_rfl
    simp only [Prod.mk.injEq] at h1
    rw [← h1.2.2, h1.2.1, hp.1 c hac le_rfl, h0]
  · rintro H a c p hac ⟨hb, hq⟩ ⟨b', u'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl, h3⟩ := h
    refine ⟨fun t => (b', (p t).2), driven_adm_pair.2 hq, rfl, fun t h4 h5 => ?_⟩
    have := H (p a).1 b' h1.symm a t (fun t => (p t).2) h4 (J.L.mono le_rfl h4 h5 hq) h3.symm
    simp only [Prod.mk.injEq, true_and]
    rw [hb t h4 h5]
    exact ⟨h1, this.symm⟩

theorem segLifts_response_iff_curves {f : B → U → A}
    (hJ : ∀ u u', J.Φ u → J.Φ u' → ∃ a c q, a ≤ c ∧ J.L.Adm a c q ∧ q a = u ∧ q c = u') :
    SegLifts (J.driven B).Φ (J.driven B).L.Adm (fun x => (k x.1, x.2, f x.1 x.2)) ↔
      ∀ b b', k b = k b' → (∃ u, J.Φ u ∧ f b u = f b' u) → ∀ u, J.Φ u → f b u = f b' u := by
  rw [segLifts_response_iff]
  constructor
  · rintro H b b' hk ⟨u, hu, h⟩ u' hu'
    obtain ⟨a, c, q, hac, hq, rfl, rfl⟩ := hJ u u' hu hu'
    exact H b b' hk a c q hac hq h
  · intro H b b' hk a c q hac hq h
    exact H b b' hk ⟨_, J.formed hq a le_rfl hac, h⟩ _ (J.formed hq c hac le_rfl)

theorem segLifts_confine_iff :
    SegLifts ((J.driven B).confine C).Φ ((J.driven B).confine C).L.Adm (fun x => (k x.1, x.2)) ↔
      ∀ b b', k b = k b' → ∀ a c q, a ≤ c → J.L.Adm a c q → (∀ t, a ≤ t → t ≤ c → C (b, q t)) → C (b', q a) →
        C (b', q c) := by
  constructor
  · intro H b b' hk a c q hac hq hC h
    obtain ⟨p, hp, h0, he⟩ := H (p := fun t => (b, q t)) hac ⟨driven_adm_pair.2 hq, hC⟩ (b', q a)
      ⟨J.formed hq a le_rfl hac, h⟩ (by simp only [hk])
    have h1 := he c hac le_rfl
    simp only [Prod.mk.injEq] at h1
    have h2 := hp.2 c hac le_rfl
    have h3 : (p c).1 = b' := (hp.1.1 c hac le_rfl).trans (by rw [h0])
    rwa [← Prod.eta (p c), h3, h1.2] at h2
  · rintro H a c p hac ⟨⟨hb, hq⟩, hC⟩ ⟨b', u'⟩ hx h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    refine ⟨fun t => (b', (p t).2), ⟨driven_adm_pair.2 hq, fun t h4 h5 => ?_⟩, rfl, fun t h4 h5 => ?_⟩
    · refine H (p a).1 b' h1.symm a t (fun t => (p t).2) h4 (J.L.mono le_rfl h4 h5 hq) (fun s h6 h7 => ?_) hx.2
      rw [← hb s h6 (h7.trans h5)]
      exact hC s h6 (h7.trans h5)
    · simp only [hb t h4 h5, h1]

theorem segLifts_parameter_iff :
    SegLifts ((J.driven B).confine C).Φ ((J.driven B).confine C).L.Adm Prod.fst ↔
      ∀ b a c, a ≤ c → (∃ q, J.L.Adm a c q ∧ ∀ t, a ≤ t → t ≤ c → C (b, q t)) → ∀ u, J.Φ u → C (b, u) →
        ∃ q, J.L.Adm a c q ∧ q a = u ∧ ∀ t, a ≤ t → t ≤ c → C (b, q t) := by
  constructor
  · rintro H b a c hac ⟨q, hq, hC⟩ u hu hCu
    obtain ⟨p, hp, h0, he⟩ := H (p := fun t => (b, q t)) hac ⟨driven_adm_pair.2 hq, hC⟩ (b, u) ⟨hu, hCu⟩ rfl
    exact ⟨fun t => (p t).2, hp.1.2, congrArg Prod.snd h0, fun t h1 h2 => by
      have := hp.2 t h1 h2
      rwa [← Prod.eta (p t), he t h1 h2] at this⟩
  · rintro H a c p hac ⟨⟨hb, hq⟩, hC⟩ ⟨b', u'⟩ hx h
    dsimp only at h
    subst h
    obtain ⟨q, h1, h2, h3⟩ := H (p a).1 a c hac ⟨fun t => (p t).2, hq, fun t h1 h2 => by
      rw [← hb t h1 h2]; exact hC t h1 h2⟩ u' hx.1 hx.2
    exact ⟨fun t => ((p a).1, q t), ⟨driven_adm_pair.2 h1, h3⟩, by simp only [h2], fun t h4 h5 => (hb t h4 h5).symm⟩

theorem segLifts_parameter_of_rest (hr : ∀ a c u, a ≤ c → J.Φ u → J.L.Adm a c fun _ => u) :
    SegLifts ((J.driven B).confine C).Φ ((J.driven B).confine C).L.Adm Prod.fst :=
  segLifts_parameter_iff.2 fun _ a c hac _ u hu hC => ⟨fun _ => u, hr a c u hac hu, rfl, fun _ _ _ => hC⟩

end Segments

section Steps
variable {U : Type v} {B : Type w} {Φ : B × U → Prop} {C : B × U → Prop} {g : B → B}

theorem stepLifts_parameter_iff :
    StepLifts C (fun x y => C x ∧ C y ∧ y = (g x.1, x.2)) Prod.fst ↔
      ∀ b, (∃ u, C (b, u) ∧ C (g b, u)) → ∀ u, C (b, u) → C (g b, u) := by
  constructor
  · rintro H b ⟨u, h1, h2⟩ u' h'
    obtain ⟨y, ⟨-, -, rfl⟩, h3, -⟩ := H (x := (b, u)) (y := (g b, u)) ⟨h1, h2, rfl⟩ (b, u') h' rfl
    exact h3
  · rintro H ⟨b, u⟩ _ ⟨h1, h2, rfl⟩ ⟨b', u'⟩ h' h
    dsimp only at h
    subst h
    have h3 := H b' ⟨u, h1, h2⟩ u' h'
    exact ⟨_, ⟨h', h3, rfl⟩, h3, rfl⟩

theorem stepLifts_of_upper_bound {R : Type*} [Preorder R] {f : B → U → R} (hg : ∀ b u, f (g b) u ≤ f b u) (θ : R) :
    let C : B × U → Prop := fun x => f x.1 x.2 ≤ θ
    StepLifts C (fun x y => C x ∧ C y ∧ y = (g x.1, x.2)) Prod.fst :=
  stepLifts_parameter_iff.2 fun b _ u h => (hg b u).trans h

end Steps

namespace Examples

theorem forced_rise_not_segLifts :
    let D := ((SegmentLaw.along (id : ℤ → ℤ)).driven Unit).confine fun x => x.2 ≤ 5
    ¬ SegLifts D.Φ D.L.Adm Prod.fst := by
  intro D H
  obtain ⟨q, hq, h0, hC⟩ := segLifts_parameter_iff.1 H () 0 3 (by norm_num)
    ⟨id, IntervalLaw.along_adm_iff.2 ⟨0, fun t _ _ => (zero_add _).symm⟩, fun t _ h => by dsimp only [id]; omega⟩
    4 trivial (by norm_num)
  obtain ⟨v, hv⟩ := IntervalLaw.along_adm_iff.1 hq
  have h1 := hv 0 le_rfl (by norm_num)
  have h2 := hv 3 (by norm_num) le_rfl
  have h3 := hC 3 (by norm_num) le_rfl
  simp only [id] at h1 h2 h3
  omega

theorem lower_bound_not_stepLifts :
    let f : ℕ → ℚ → ℚ := fun b u => u / (b + 1)
    let C : ℕ × ℚ → Prop := fun x => 1 ≤ f x.1 x.2
    (∀ b u, 0 ≤ u → f (b + 1) u ≤ f b u) ∧ ¬ StepLifts C (fun x y => C x ∧ C y ∧ y = (x.1 + 1, x.2)) Prod.fst := by
  refine ⟨fun b u hu => ?_, fun H => ?_⟩
  · have hb : (0 : ℚ) < b + 1 := by positivity
    exact div_le_div_of_nonneg_left hu hb (by push_cast; linarith)
  · have := (stepLifts_parameter_iff (g := (· + 1))).1 H 0 ⟨2, by norm_num, by norm_num⟩ 1 (by norm_num)
    norm_num at this

end Examples

end Cascade.Histories.Time
