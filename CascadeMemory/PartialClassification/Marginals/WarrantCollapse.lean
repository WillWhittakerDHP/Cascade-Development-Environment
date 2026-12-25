import Mathlib
import CascadeMemory.PartialClassification.Marginals.NegativeWarrant
import CascadeMemory.PartialClassification.Marginals.Basic

open Cascade.PartialClassification.Marginals (MarginalAdequate SameMarg marg)
open Cascade.PartialClassification.NegativeWarrant (Warrant)
open Cascade.Answer.Polar.Statuses (Excluded)

/-!
# What a warrant says at a fixed negative; granularity of marginal adequacy

1. At a fixed family on which `q` has no positive, the warrant is equivalent to the exclusion, for every correspondence
   `R` (`warrant_iff_excludes`).
2. Two cases of this: given the old negative, the hypothesis of `NegativeWarrant.detNeg_transfer` is equivalent to the
   new family having no positive; and a warranted empty family excludes every target positive.  An empty family
   has no two-sided warrant over an inhabited target (`two_sided_nonempty`).
3. The soundness condition of `warrant_restrict_sound` is sufficient, not necessary
   (`restrict_keeps_warrant_unsound`).
4. Marginal adequacy depends on the chosen coordinates: "exactly one of two classes" is not adequate at entry
   granularity (`exactlyOne_not_adequate_entry`) and is adequate when the bearer's signature is one coordinate
   (`adequate_of_unique`).
-/

namespace Cascade.PartialClassification.Marginals.WarrantCollapse

variable {τ X : Type*}

theorem warrant_iff_excludes {T : Set τ} {p : τ → Prop} (R : τ → X → Prop) {Γ : Set X}
    {q : X → Prop} (hn : ∀ x ∈ Γ, ¬ q x) :
    Warrant T p R Γ q ↔ ∀ t ∈ T, ¬ p t := by
  constructor
  · intro hw t ht hp
    obtain ⟨x, hx, -, hq⟩ := hw t ht hp
    exact hn x hx hq
  · intro h t ht hp
    exact absurd hp (h t ht)

theorem two_sided_nonempty {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ : Set X}
    {q : X → Prop} (hT : T.Nonempty) (h₁ : Warrant T p R Γ q)
    (h₂ : Warrant T (fun t => ¬ p t) R Γ (fun x => ¬ q x)) : Γ.Nonempty := by
  obtain ⟨t, ht⟩ := hT
  by_cases hp : p t
  · obtain ⟨x, hx, -⟩ := h₁ t ht hp; exact ⟨x, hx⟩
  · obtain ⟨x, hx, -⟩ := h₂ t ht hp; exact ⟨x, hx⟩

theorem restrict_keeps_warrant_unsound :
    let T : Set Unit := Set.univ
    let p : Unit → Prop := fun _ => True
    let R : Unit → Fin 3 → Prop := fun _ _ => True
    let Γ : Set (Fin 3) := Set.univ
    let A : Set (Fin 3) := {0, 1}
    let q : Fin 3 → Prop := fun x => x ≠ 0
    Warrant T p R Γ q ∧
      ¬ (∀ t ∈ T, p t → ∀ x ∈ Γ, R t x → q x → x ∈ A) ∧
      Warrant T p R (Γ ∩ A) q := by
  refine ⟨fun _ _ _ => ⟨1, trivial, trivial, by decide⟩, ?_,
    fun _ _ _ => ⟨1, ⟨trivial, by simp⟩, trivial, by decide⟩⟩
  intro h
  have := h () trivial trivial 2 trivial trivial (by decide)
  simp at this

/-! ### Granularity of marginal adequacy -/

variable {ι α : Type*}

theorem adequate_of_unique [Unique ι] (q : (ι → α) → Prop) : MarginalAdequate q := by
  classical
  refine (PartialClassification.Marginals.marginalAdequate_iff_mixClosed q).2
    fun x y z hx hy hz => ?_
  have key : ∀ w : ι → α, z default = w default → z = w := fun w h =>
    funext fun i => by rw [Subsingleton.elim i default]; exact h
  rcases hz default with h | h
  · rw [key x h]; exact hx
  · rw [key y h]; exact hy

/-- Entry granularity: "the bearer is in exactly one of two classes". -/
def exactlyOne (x : Fin 2 → Bool) : Prop := x 0 ≠ x 1

theorem exactlyOne_not_adequate_entry : ¬ MarginalAdequate exactlyOne := by
  intro h
  let Γ₁ : Set (Fin 2 → Bool) := {![true, false], ![false, true]}
  let Γ₂ : Set (Fin 2 → Bool) := {![false, false], ![true, true]}
  have hs : SameMarg Γ₁ Γ₂ := by
    intro i; ext a
    fin_cases i <;> cases a <;> simp [marg, Γ₁, Γ₂]
  have h2 : Excluded Γ₂ exactlyOne := by
    refine ⟨⟨![false, false], by simp [Γ₂]⟩, ?_⟩
    intro x hx
    simp only [Γ₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [exactlyOne]
  have h1 := ((h _ _ hs).2 h2).2 ![true, false] (by simp [Γ₁])
  exact h1 (by simp [exactlyOne])

theorem exactlyOne_adequate_bearer :
    MarginalAdequate (fun y : Unit → (Fin 2 → Bool) => exactlyOne (y ())) :=
  adequate_of_unique _

end Cascade.PartialClassification.Marginals.WarrantCollapse
