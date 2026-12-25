import CascadeMemory.Correspondence.Harel.Configurations
import Mathlib.Data.Set.Card

/-!
# Root values of the two-region fragment in any model

In any list model of `Y19` the ordered root values over a mode pair `(a, d)` are the pairs of a member of `μ a` and a
member of `μ d` (`means_root_iff_mem`).  When the atomic blobs have disjoint members, a value determines its mode pair,
and the numbers of distinct members of the atoms give the number of root values.  Every mode pair has a value exactly
when every atom has a member, and exactly one value when every atom has exactly one member; these two need no
disjointness.

In every disjoint model the two entries of a root value are distinct domain elements (`root_entries_ne`), so over a
one-element domain the root means nothing (`one_element_root_empty`, `one_element_setMeans_empty`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel.Configurations

open Cascade FinHigraph

variable {D : Type} (μ : Fin 8 → List D)

/-- The ordered pairs of a member of `c`'s `A`-mode and a member of its `D`-mode. -/
def valuesOver (c : Cfg) : Set (Value D) :=
  (fun p : D × D => .tup [.atom p.1, .atom p.2]) '' {d | d ∈ μ c.1.blob} ×ˢ {d | d ∈ μ c.2.blob}

theorem means_root_iff_mem (v : Value D) : OrdMeans Y19 μ 0 v ↔ ∃ c, v ∈ valuesOver μ c := by
  have h : ordMeaning Y19 μ 0 = ([((μ 3).map .atom ++ ((μ 4).map .atom ++ [])) ++ [],
      ((μ 5).map .atom ++ ((μ 6).map .atom ++ ((μ 7).map .atom ++ []))) ++ []].sections.map Value.tup) := rfl
  rw [← mem_ordMeaning Y19 μ Y19_acyclic, h]
  simp only [List.mem_map, List.mem_sections, valuesOver, Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩ := h
    simp only [List.append_nil, List.mem_append, List.mem_map] at h₁ h₂
    obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ := h₁ <;> obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := h₂
    exacts [⟨.B, .E, p, q, ⟨hp, hq⟩, rfl⟩, ⟨.B, .F, p, q, ⟨hp, hq⟩, rfl⟩, ⟨.B, .G, p, q, ⟨hp, hq⟩, rfl⟩,
      ⟨.C, .E, p, q, ⟨hp, hq⟩, rfl⟩, ⟨.C, .F, p, q, ⟨hp, hq⟩, rfl⟩, ⟨.C, .G, p, q, ⟨hp, hq⟩, rfl⟩]
  · rintro ⟨a, d, p, q, ⟨hp, hq⟩, rfl⟩
    refine ⟨_, .cons ?_ (.cons ?_ .nil), rfl⟩
    · cases a <;> simp only [AMode.blob] at hp <;> simp [hp]
    · cases d <;> simp only [DMode.blob] at hq <;> simp [hq]

theorem atomic_iff (P : Fin 8 → Prop) :
    (∀ x, Y19.sub x = [] → P x) ↔ (∀ a : AMode, P a.blob) ∧ ∀ d : DMode, P d.blob := by
  have : ∀ x, Y19.sub x = [] → (∃ a : AMode, a.blob = x) ∨ ∃ d : DMode, d.blob = x := by decide
  refine ⟨fun h => ⟨fun a => h _ (by cases a <;> rfl), fun d => h _ (by cases d <;> rfl)⟩, fun h x hx => ?_⟩
  rcases this x hx with ⟨a, rfl⟩ | ⟨d, rfl⟩
  exacts [h.1 a, h.2 d]

theorem valuesOver_nonempty_iff :
    (∀ c, (valuesOver μ c).Nonempty) ↔ ∀ x, Y19.sub x = [] → ∃ d, d ∈ μ x := by
  rw [atomic_iff]
  simp only [valuesOver, Set.image_nonempty, Set.prod_nonempty_iff]
  exact ⟨fun h => ⟨fun a => (h (a, .E)).1, fun d => (h (.B, d)).2⟩, fun h c => ⟨h.1 _, h.2 _⟩⟩

theorem valuesOver_existsUnique_iff :
    (∀ c, ∃! v, v ∈ valuesOver μ c) ↔ ∀ x, Y19.sub x = [] → ∃! d, d ∈ μ x := by
  have inj : Function.Injective fun p : D × D => Value.tup [.atom p.1, .atom p.2] := fun p q e => by
    simpa [Prod.ext_iff] using e
  have key (c : Cfg) : (∃! v, v ∈ valuesOver μ c) ↔ (∃! d, d ∈ μ c.1.blob) ∧ ∃! d, d ∈ μ c.2.blob := by
    constructor
    · rintro ⟨_, ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩, h⟩
      exact ⟨⟨p, hp, fun p' hp' => (Prod.ext_iff.1 (inj (h _ ⟨(p', q), ⟨hp', hq⟩, rfl⟩))).1⟩,
        ⟨q, hq, fun q' hq' => (Prod.ext_iff.1 (inj (h _ ⟨(p, q'), ⟨hp, hq'⟩, rfl⟩))).2⟩⟩
    · rintro ⟨⟨p, hp, h⟩, ⟨q, hq, h'⟩⟩
      refine ⟨_, ⟨(p, q), ⟨hp, hq⟩, rfl⟩, ?_⟩
      rintro _ ⟨⟨p', q'⟩, ⟨hp', hq'⟩, rfl⟩
      rw [h p' hp', h' q' hq']
  rw [atomic_iff]; simp only [key]
  exact ⟨fun h => ⟨fun a => (h (a, .E)).1, fun d => (h (.B, d)).2⟩, fun h c => ⟨h.1 _, h.2 _⟩⟩

variable (hdisj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y)
include hdisj

theorem root_entries_ne {v : Value D} (hv : OrdMeans Y19 μ 0 v) :
    ∃ d₁ d₂, v = .tup [.atom d₁, .atom d₂] ∧ d₁ ≠ d₂ := by
  obtain ⟨⟨a, d⟩, ⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := (means_root_iff_mem μ v).1 hv
  refine ⟨p, q, rfl, ?_⟩
  rintro rfl
  exact hdisj a.blob d.blob (by cases a <;> rfl) (by cases d <;> rfl) (by cases a <;> cases d <;> decide) p hp hq

theorem existsUnique_modes {v : Value D} (hv : OrdMeans Y19 μ 0 v) : ∃! c, v ∈ valuesOver μ c := by
  obtain ⟨c, hc⟩ := (means_root_iff_mem μ v).1 hv
  refine ⟨c, hc, fun c' hc' => ?_⟩
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := hc
  obtain ⟨⟨p', q'⟩, ⟨hp', hq'⟩, e⟩ := hc'
  simp only [Value.tup.injEq, List.cons.injEq, Value.atom.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  have key : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → ∀ d, d ∈ μ x → d ∈ μ y → x = y :=
    fun x y hx hy d h h' => by_contra fun hne => hdisj x y hx hy hne d h h'
  refine Prod.ext ?_ ?_
  · have := key _ _ (by cases c'.1 <;> rfl) (by cases c.1 <;> rfl) _ hp' hp
    revert this; generalize c'.1 = a; generalize c.1 = b; revert a b; decide
  · have := key _ _ (by cases c'.2 <;> rfl) (by cases c.2 <;> rfl) _ hq' hq
    revert this; generalize c'.2 = a; generalize c.2 = b; revert a b; decide

theorem ncard_root [DecidableEq D] : {v | OrdMeans Y19 μ 0 v}.ncard =
    (∑ a : AMode, (μ a.blob).toFinset.card) * ∑ d : DMode, (μ d.blob).toFinset.card := by
  have key : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
      Disjoint (μ x).toFinset (μ y).toFinset := fun x y hx hy hne =>
    Finset.disjoint_left.2 fun d h h' => hdisj x y hx hy hne d (by simpa using h) (by simpa using h')
  have : {v | OrdMeans Y19 μ 0 v} = (fun p : D × D => Value.tup [.atom p.1, .atom p.2]) ''
      ↑((Finset.univ.biUnion fun a : AMode => (μ a.blob).toFinset) ×ˢ
        Finset.univ.biUnion fun d : DMode => (μ d.blob).toFinset) := by
    ext v
    simp only [Set.mem_ofPred_eq, means_root_iff_mem, valuesOver, Set.mem_image, Set.mem_prod, Finset.mem_coe,
      Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, Prod.exists]
    exact ⟨fun ⟨a, d, p, q, h, e⟩ => ⟨p, q, ⟨⟨a, h.1⟩, ⟨d, h.2⟩⟩, e⟩,
      fun ⟨p, q, ⟨⟨a, h⟩, ⟨d, h'⟩⟩, e⟩ => ⟨a, d, p, q, ⟨h, h'⟩, e⟩⟩
  rw [this, Set.ncard_image_of_injective _ fun p q e => by simpa [Prod.ext_iff] using e, Set.ncard_coe_finset,
    Finset.card_product, Finset.card_biUnion, Finset.card_biUnion]
  · exact fun a _ b _ h => key _ _ (by cases a <;> rfl) (by cases b <;> rfl) (by revert a b; decide)
  · exact fun a _ b _ h => key _ _ (by cases a <;> rfl) (by cases b <;> rfl) (by revert a b; decide)

omit hdisj

theorem one_element_root_empty (μ : Fin 8 → List Unit)
    (hdisj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y)
    (v : Value Unit) : ¬ OrdMeans Y19 μ 0 v := fun hv => by
  obtain ⟨d₁, d₂, -, hne⟩ := root_entries_ne μ hdisj hv
  exact hne (Subsingleton.elim _ _)

open Cascade.Correspondence.Harel in
theorem one_element_setMeans_empty (μ : Fin 8 → List Unit)
    (hdisj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y) :
    PriorArt.Harel.meaningSet (toSource Y19) (toModel Y19 μ hdisj) 0 = ∅ := by
  ext w
  simp only [PriorArt.Harel.meaningSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hw
  obtain ⟨v, hv, -⟩ := (setMeans_iff_exists_ordMeans Y19 μ hdisj 0 w).mp hw
  exact one_element_root_empty μ hdisj v hv

end Cascade.Correspondence.Harel.Configurations
