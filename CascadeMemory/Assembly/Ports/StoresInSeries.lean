import CascadeMemory.Assembly.Ports.SeriesComposition

/-!
# Series composition instant by instant, and a store in series

Laws on the port states at one instant, read over a span of time, compose in series instant by instant
(`comp_pointwise`).  Two stores in series are one store of the sum of their capacities (`comp_store`).  A store of
nonzero capacity between two branches, of which the first has nonzero conductance, does not reduce in this way: no
family of laws on the outer port states at single instants, even one that varies with time, says which outer histories
are possible (`store_between_not_pointwise`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Relation

theorem comp_pointwise {T P Q R : Type*} (L : T → P → Q → Prop) (M : T → Q → R → Prop) :
    Comp (fun (p : T → P) (q : T → Q) => ∀ t, L t (p t) (q t)) (fun q (r : T → R) => ∀ t, M t (q t) (r t)) =
      fun p r => ∀ t, Comp (L t) (M t) (p t) (r t) := by
  ext p r
  simp only [Comp, ← forall_and, Classical.skolem]

variable {K : Type*} [Field K] {a g h : K}

/-- A store of capacity `a` between the histories `p` and `q` of its two ports (value, flow).  Both ports are at its
level, and over each step its content grows by what enters at `p` less what leaves at `q`. -/
def store (a : K) (p q : ℕ → K × K) : Prop :=
  ∀ t, (p t).1 = (q t).1 ∧ a * ((p (t + 1)).1 - (p t).1) = (p t).2 - (q t).2

theorem comp_store (a b : K) : Comp (store a) (store b) = store (a + b) := by
  ext p r
  constructor
  · rintro ⟨q, h, h'⟩ t
    have e := (h (t + 1)).1
    obtain ⟨h1, h2⟩ := h t
    obtain ⟨h3, h4⟩ := h' t
    exact ⟨h1.trans h3, by rw [← h1, ← e] at h4; linear_combination h2 + h4⟩
  · intro h
    refine ⟨fun t => ((p t).1, (p t).2 - a * ((p (t + 1)).1 - (p t).1)), fun t => ⟨rfl, by simp⟩,
      fun t => ⟨(h t).1, ?_⟩⟩
    linear_combination (h t).2

theorem store_between_not_pointwise (ha : a ≠ 0) (hg : g ≠ 0) :
    ¬ ∃ L : ℕ → K × K → K × K → Prop,
      Comp (Comp (fun p q : ℕ → K × K => ∀ t, conductor g (p t) (q t)) (store a))
          (fun p q : ℕ → K × K => ∀ t, conductor h (p t) (q t)) =
        fun p q => ∀ t, L t (p t) (q t) := by
  rintro ⟨L, hL⟩
  -- the pair at rest at the level `x`, for every `x`
  have rest (x : K) (t : ℕ) : L t (x, 0) (x, 0) :=
    (congrFun₂ hL (fun _ => (x, 0)) fun _ => (x, 0)).mp
      ⟨fun _ => (x, 0), ⟨fun _ => (x, 0), by simp [conductor], by simp [store]⟩, by simp [conductor]⟩ t
  -- at rest at the level `0` first, and at the level `1` from then on
  let p : ℕ → K × K := fun t => (if t = 0 then 0 else 1, 0)
  obtain ⟨q, ⟨r, h1, h2⟩, h3⟩ := (congrFun₂ hL p p).mpr fun t => rest _ t
  have hr (t : ℕ) : (r t).2 = 0 ∧ (r t).1 = (p t).1 := by
    obtain ⟨e, e'⟩ := h1 t
    have : g * ((p t).1 - (r t).1) = 0 := e'.symm
    exact ⟨e.symm, (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hg)).symm⟩
  have := (h2 0).2
  rw [(hr 0).1, (hr 0).2, (hr 1).2, (h3 0).1] at this
  simp [p, ha] at this

end Cascade.Assembly.Ports
