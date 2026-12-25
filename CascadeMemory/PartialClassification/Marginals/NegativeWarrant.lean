import CascadeMemory.Answer.Polar.Statuses
import Mathlib

/-!
# When a determined negative excludes a target possibility

A *determined negative* of a question `q` over a family `Γ` is `Answer.Polar.Statuses.Excluded Γ q`: `Γ` is nonempty
and no member of it satisfies `q`.  A *warrant* is a correspondence `R` from target possibilities `T` to represented
ones such that every target positive has a represented positive correspondent.  With a warrant, a family without
positives excludes every target positive (`excludes`).

* A determined negative survives nonempty restriction (`Answer.Polar.Statuses.Excluded.anti`) and can be lost
  by enlargement (`enlarge_loses_negative`).
* A warrant survives enlargement (`warrant_enlarge`) and can be lost by restriction (`restrict_loses_warrant`).  A
  restriction that keeps every represented positive corresponding to a target positive keeps the warrant
  (`warrant_restrict_sound`).
* Warrants compose along correspondences (`warrant_comp`), and a determined negative passes to a new nonempty family
  each of whose positives corresponds to an old positive (`detNeg_transfer`).
* If `Readout b k ↔ Allowed b ∧ Classified b k`, every negative readout excludes the corresponding classification iff
  every classified bearer is allowed (`readout_negatives_exclude_iff`); that is a warrant along the identity
  (`readout_warrant_iff`).
-/

namespace Cascade.PartialClassification.NegativeWarrant

open Answer.Polar.Statuses (Excluded)

variable {τ X Y : Type*}

/-- Every target positive has a represented positive correspondent. -/
def Warrant (T : Set τ) (p : τ → Prop) (R : τ → X → Prop) (Γ : Set X) (q : X → Prop) : Prop :=
  ∀ t ∈ T, p t → ∃ x ∈ Γ, R t x ∧ q x

theorem Warrant.mono {T : Set τ} {p : τ → Prop} {R R' : τ → X → Prop} {Γ : Set X} {q : X → Prop}
    (hw : Warrant T p R Γ q) (h : ∀ t x, R t x → R' t x) : Warrant T p R' Γ q := fun t ht hp =>
  let ⟨x, hx, hR, hq⟩ := hw t ht hp; ⟨x, hx, h t x hR, hq⟩

theorem excludes {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ : Set X} {q : X → Prop}
    (hw : Warrant T p R Γ q) (hn : ∀ x ∈ Γ, ¬ q x) : ∀ t ∈ T, ¬ p t := by
  intro t ht hp
  obtain ⟨x, hx, -, hq⟩ := hw t ht hp
  exact hn x hx hq

theorem warrant_enlarge {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ Γ' : Set X}
    {q : X → Prop} (hs : Γ ⊆ Γ') (h : Warrant T p R Γ q) : Warrant T p R Γ' q := by
  intro t ht hp
  obtain ⟨x, hx, hr, hq⟩ := h t ht hp
  exact ⟨x, hs hx, hr, hq⟩

theorem enlarge_loses_negative :
    Excluded ({false} : Set Bool) (fun b => b = true) ∧
      ¬ Excluded (Set.univ : Set Bool) (fun b => b = true) := by
  refine ⟨⟨⟨false, rfl⟩, ?_⟩, ?_⟩
  · intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp
  · rintro ⟨-, h⟩; exact h true trivial rfl

theorem restrict_loses_warrant :
    Warrant (Set.univ : Set Unit) (fun _ => True) (fun _ _ => True) (Set.univ : Set Bool)
        (fun b => b = true) ∧
      Excluded ({false} : Set Bool) (fun b => b = true) ∧
      ¬ Warrant (Set.univ : Set Unit) (fun _ => True) (fun _ _ => True) ({false} : Set Bool)
        (fun b => b = true) := by
  refine ⟨fun _ _ _ => ⟨true, trivial, trivial, rfl⟩, enlarge_loses_negative.1, ?_⟩
  intro h
  obtain ⟨x, hx, -, hq⟩ := h () trivial trivial
  simp only [Set.mem_singleton_iff] at hx
  subst hx; cases hq

theorem warrant_restrict_sound {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ A : Set X}
    {q : X → Prop} (h : Warrant T p R Γ q)
    (hA : ∀ t ∈ T, p t → ∀ x ∈ Γ, R t x → q x → x ∈ A) : Warrant T p R (Γ ∩ A) q := by
  intro t ht hp
  obtain ⟨x, hx, hr, hq⟩ := h t ht hp
  exact ⟨x, ⟨hx, hA t ht hp x hx hr hq⟩, hr, hq⟩

theorem warrant_comp {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ : Set X} {q : X → Prop}
    {S : X → Y → Prop} {Γ' : Set Y} {q' : Y → Prop} (h : Warrant T p R Γ q)
    (h' : Warrant Γ q S Γ' q') :
    Warrant T p (fun t y => ∃ x ∈ Γ, R t x ∧ q x ∧ S x y) Γ' q' := by
  intro t ht hp
  obtain ⟨x, hx, hr, hq⟩ := h t ht hp
  obtain ⟨y, hy, hs, hq'⟩ := h' x hx hq
  exact ⟨y, hy, ⟨x, hx, hr, hq, hs⟩, hq'⟩

theorem detNeg_transfer {Γ : Set X} {q : X → Prop} {Γ' : Set Y} {q' : Y → Prop}
    {S : Y → X → Prop} (hacc : Warrant Γ' q' S Γ q) (hne : Γ'.Nonempty) (h : Excluded Γ q) :
    Excluded Γ' q' :=
  ⟨hne, fun y hy => excludes hacc h.2 y hy⟩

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

end Cascade.PartialClassification.NegativeWarrant
