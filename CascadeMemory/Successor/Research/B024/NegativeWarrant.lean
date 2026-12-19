import Mathlib

/-!
# When a determined negative excludes a target possibility

A *determined negative* of a question `q` over an admitted family `Γ` is `Γ.Nonempty ∧ ∀ x ∈ Γ, ¬ q x`.
It says nothing about a subject until a *warrant* connects them: a correspondence `R` from target
possibilities `T` to represented ones such that every target positive has a represented positive
correspondent.  Then the negative excludes every target positive (`excludes`).

The two halves move in opposite directions.  A determined negative survives nonempty restriction
(`detNeg_restrict`) and can be lost by enlargement (`enlarge_loses_negative`); a warrant survives
enlargement (`warrant_enlarge`) and can be lost by restriction (`restrict_loses_warrant`).  A restriction
keeps the warrant when the accepted constraint is *sound for target positives* — it keeps every
represented possibility corresponding to a target positive (`warrant_restrict_sound`).  Warrants
compose along correspondences (`warrant_comp`).

The class-readout equation `Readout b k ↔ Allowed b ∧ Classified b k` is an instance: every negative
readout excludes the corresponding classification iff every classified bearer is allowed
(`readout_negatives_exclude_iff`).
-/

namespace PartialClassification.NegativeWarrant

variable {τ X Y : Type*}

/-- A determined negative of `q` over the admitted family `Γ`. -/
def DetNeg (Γ : Set X) (q : X → Prop) : Prop := Γ.Nonempty ∧ ∀ x ∈ Γ, ¬ q x

/-- Every target positive has a represented positive correspondent. -/
def Warrant (T : Set τ) (p : τ → Prop) (R : τ → X → Prop) (Γ : Set X) (q : X → Prop) : Prop :=
  ∀ t ∈ T, p t → ∃ x ∈ Γ, R t x ∧ q x

/-- A warranted negative excludes every target positive. -/
theorem excludes {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ : Set X} {q : X → Prop}
    (hw : Warrant T p R Γ q) (hn : ∀ x ∈ Γ, ¬ q x) : ∀ t ∈ T, ¬ p t := by
  intro t ht hp
  obtain ⟨x, hx, -, hq⟩ := hw t ht hp
  exact hn x hx hq

/-- A determined negative survives nonempty restriction. -/
theorem detNeg_restrict {Γ Γ' : Set X} {q : X → Prop} (hs : Γ' ⊆ Γ) (hne : Γ'.Nonempty)
    (h : DetNeg Γ q) : DetNeg Γ' q :=
  ⟨hne, fun x hx => h.2 x (hs hx)⟩

/-- A warrant survives enlargement. -/
theorem warrant_enlarge {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ Γ' : Set X}
    {q : X → Prop} (hs : Γ ⊆ Γ') (h : Warrant T p R Γ q) : Warrant T p R Γ' q := by
  intro t ht hp
  obtain ⟨x, hx, hr, hq⟩ := h t ht hp
  exact ⟨x, hs hx, hr, hq⟩

/-- Enlargement can lose a determined negative. -/
theorem enlarge_loses_negative :
    DetNeg ({false} : Set Bool) (fun b => b = true) ∧
      ¬ DetNeg (Set.univ : Set Bool) (fun b => b = true) := by
  refine ⟨⟨⟨false, rfl⟩, ?_⟩, ?_⟩
  · intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp
  · rintro ⟨-, h⟩; exact h true trivial rfl

/-- Restriction can lose a warrant: the restricted family is a correct determined negative of the
description, while the target positive it should exclude holds. -/
theorem restrict_loses_warrant :
    Warrant (Set.univ : Set Unit) (fun _ => True) (fun _ _ => True) (Set.univ : Set Bool)
        (fun b => b = true) ∧
      DetNeg ({false} : Set Bool) (fun b => b = true) ∧
      ¬ Warrant (Set.univ : Set Unit) (fun _ => True) (fun _ _ => True) ({false} : Set Bool)
        (fun b => b = true) := by
  refine ⟨fun _ _ _ => ⟨true, trivial, trivial, rfl⟩, enlarge_loses_negative.1, ?_⟩
  intro h
  obtain ⟨x, hx, -, hq⟩ := h () trivial trivial
  simp only [Set.mem_singleton_iff] at hx
  subst hx; cases hq

/-- A restriction by a constraint `A` that keeps every represented possibility corresponding to a
target positive keeps the warrant. -/
theorem warrant_restrict_sound {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ A : Set X}
    {q : X → Prop} (h : Warrant T p R Γ q)
    (hA : ∀ t ∈ T, p t → ∀ x ∈ Γ, R t x → q x → x ∈ A) : Warrant T p R (Γ ∩ A) q := by
  intro t ht hp
  obtain ⟨x, hx, hr, hq⟩ := h t ht hp
  exact ⟨x, ⟨hx, hA t ht hp x hx hr hq⟩, hr, hq⟩

/-- Warrants compose along correspondences: if every represented positive in `Γ` has a positive
correspondent in `Γ'`, a warrant into `Γ` gives one into `Γ'` along the composite correspondence. -/
theorem warrant_comp {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ : Set X} {q : X → Prop}
    {S : X → Y → Prop} {Γ' : Set Y} {q' : Y → Prop} (h : Warrant T p R Γ q)
    (h' : Warrant Γ q S Γ' q') :
    Warrant T p (fun t y => ∃ x ∈ Γ, R t x ∧ q x ∧ S x y) Γ' q' := by
  intro t ht hp
  obtain ⟨x, hx, hr, hq⟩ := h t ht hp
  obtain ⟨y, hy, hs, hq'⟩ := h' x hx hq
  exact ⟨y, hy, ⟨x, hx, hr, hq, hs⟩, hq'⟩

/-- A warranted determined negative transfers along a change of description `Γ ↦ Γ'` when every new
positive is accounted for by an old positive (the direction that matters), and `Γ'` is inhabited. -/
theorem detNeg_transfer {Γ : Set X} {q : X → Prop} {Γ' : Set Y} {q' : Y → Prop}
    {S : Y → X → Prop} (hacc : Warrant Γ' q' S Γ q) (hne : Γ'.Nonempty) (h : DetNeg Γ q) :
    DetNeg Γ' q' :=
  ⟨hne, fun y hy => excludes hacc h.2 y hy⟩

/-- Preserving every old case inside the new family does not transfer a negative. -/
theorem keeping_old_cases_insufficient :
    (fun b : Bool => b) '' ({false} : Set Bool) ⊆ (Set.univ : Set Bool) ∧
      DetNeg ({false} : Set Bool) (fun b => b = true) ∧
      ¬ DetNeg (Set.univ : Set Bool) (fun b => b = true) :=
  ⟨fun _ _ => trivial, enlarge_loses_negative⟩

/-- **Class readout.**  With `Readout b k ↔ Allowed b ∧ Classified b k`, every negative readout
excludes the corresponding classification iff every bearer in some class is allowed. -/
theorem readout_negatives_exclude_iff {B K : Type*} (Allowed : B → Prop)
    (Classified : B → K → Prop) (Readout : B → K → Prop)
    (hR : ∀ b k, Readout b k ↔ Allowed b ∧ Classified b k) :
    (∀ b k, ¬ Readout b k → ¬ Classified b k) ↔ ∀ b, (∃ k, Classified b k) → Allowed b := by
  constructor
  · rintro h b ⟨k, hk⟩
    by_contra ha
    exact h b k (fun hr => ha ((hR b k).1 hr).1) hk
  · intro h b k hn hk
    exact hn ((hR b k).2 ⟨h b ⟨k, hk⟩, hk⟩)

/-- The readout case is a warrant: target positives are classifications, represented positives
are readouts, along the identity. -/
theorem readout_warrant_iff {B K : Type*} (Allowed : B → Prop)
    (Classified : B → K → Prop) (Readout : B → K → Prop)
    (hR : ∀ b k, Readout b k ↔ Allowed b ∧ Classified b k) :
    Warrant (Set.univ : Set (B × K)) (fun t => Classified t.1 t.2) (fun t x => t = x)
        (Set.univ : Set (B × K)) (fun x => Readout x.1 x.2) ↔
      ∀ b, (∃ k, Classified b k) → Allowed b := by
  constructor
  · rintro h b ⟨k, hk⟩
    obtain ⟨x, -, rfl, hr⟩ := h (b, k) trivial hk
    exact ((hR _ _).1 hr).1
  · intro h t _ hc
    exact ⟨t, trivial, rfl, (hR _ _).2 ⟨h t.1 ⟨t.2, hc⟩, hc⟩⟩

end PartialClassification.NegativeWarrant
