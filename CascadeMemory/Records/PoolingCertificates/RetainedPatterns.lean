import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# Records that keep chosen patterns, and choices made before the reading

A record keeps the joint patterns on a collection `𝒮` of coordinate sets (`patterns`).  By `exists_certain_iff`, that
some action from a stock is acceptable under every reading is preserved among the subfamilies of `B` exactly when for
every action `a` there is an action `b` whose failures in `B` are each refuted, by a kept pattern, against the cases of
`B` where `a` is acceptable; `b` may have to differ from `a` (`exists_certain_needs_other_action`).

Let one coordinate `h` of the case assign the bay `bay (x h)`.  Over all cases, certainty that the assigned bay is good
needs the assignment joined to each bay it can name, in some kept pattern, and nothing more (`header_joined_iff`, where
the assignment does not name itself or always the same bay, and some values are good and some are not).

Some real number is within `δ` of every reading's value exactly when the values lie pairwise within `2 * δ`
(`exists_within_iff`).
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates

variable {I V : Type*}

theorem header_joined_iff (𝒮 : Set (Finset I)) {h : I} {bay : V → I} (hh : ∀ v, bay v ≠ h)
    (hv : ∀ v, ∃ v', bay v' ≠ bay v) {good : V → Prop} {g b : V} (hg : good g) (hb : ¬ good b) :
    (∀ F G : Family I V, FutureTests.Calculus.Same (patterns 𝒮) {x | F x} {x | G x} →
      (Certain F (fun x => good (x (bay (x h)))) ↔ Certain G fun x => good (x (bay (x h))))) ↔
      ∀ v, ∃ s ∈ 𝒮, h ∈ s ∧ bay v ∈ s := by
  classical
  have key := exists_certain_iff 𝒮 (fun _ => True) fun (_ : Unit) (x : Case I V) => good (x (bay (x h)))
  simp only [exists_const, forall_const] at key
  refine Iff.trans ⟨fun H F G _ _ => H F G, fun H F G => H F G (fun _ _ => trivial) fun _ _ => trivial⟩
    (key.trans ⟨fun H v => ?_, fun H x hx => ?_⟩)
  · obtain ⟨v', hv'⟩ := hv v
    obtain ⟨s, hs, r⟩ := H (fun i => if i = h then v else if i = bay v then b else g) (by simp [hh, hb])
    refine ⟨s, hs, by_contra fun hn => ?_, by_contra fun hn => ?_⟩
    · refine r (fun i => if i = h then v' else if i = bay v then b else g) (by simp [hh, hv', hg]) fun i hi => ?_
      simp [ne_of_mem_of_not_mem hi hn]
    · refine r (fun i => if i = h then v else g) (by simp [hh, hg]) fun i hi => ?_
      simp [ne_of_mem_of_not_mem hi hn]
  · obtain ⟨s, hs, h₁, h₂⟩ := H (x h)
    exact ⟨s, hs, fun y hy e => hx (by rw [← e h h₁, ← e _ h₂] at hy; exact hy)⟩

theorem exists_within_iff {X : Type*} (F : Set X) (q : X → ℝ) (δ : ℝ) :
    (∃ a, ∀ x ∈ F, |q x - a| ≤ δ) ↔ ∀ x ∈ F, ∀ y ∈ F, |q x - q y| ≤ 2 * δ := by
  constructor
  · rintro ⟨a, h⟩ x hx y hy
    have := abs_le.1 (h x hx); have := abs_le.1 (h y hy)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro h
    rcases F.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact ⟨0, by simp⟩
    have hb : BddAbove (q '' F) := ⟨q z + 2 * δ, by
      rintro _ ⟨x, hx, rfl⟩; linarith [(abs_le.1 (h x hx z hz)).2]⟩
    refine ⟨sSup (q '' F) - δ, fun x hx => abs_le.2 ⟨?_, ?_⟩⟩
    · have : sSup (q '' F) ≤ q x + 2 * δ := csSup_le ⟨_, z, hz, rfl⟩ (by
        rintro _ ⟨y, hy, rfl⟩; linarith [(abs_le.1 (h y hy x hx)).2])
      linarith
    · linarith [le_csSup hb ⟨x, hx, rfl⟩]

theorem exists_certain_needs_other_action (x₀ : Case I V) : ∃ C : Bool → Case I V → Prop,
    (∀ F G : Family I V, FutureTests.Calculus.Same (patterns ∅) {x | F x} {x | G x} →
      ((∃ a, Certain F (C a)) ↔ ∃ a, Certain G (C a))) ∧
      ¬ ∀ a, ∀ x, ¬ C a x → ∃ s ∈ (∅ : Set (Finset I)), ∀ y, C a y → ¬ ∀ i ∈ s, x i = y i :=
  ⟨fun a _ => a = true, fun _ _ _ => iff_of_true ⟨true, fun _ _ => rfl⟩ ⟨true, fun _ _ => rfl⟩,
    fun h => (h false x₀ Bool.false_ne_true).elim fun _ h => h.1⟩

end Cascade.Records.PoolingCertificates
