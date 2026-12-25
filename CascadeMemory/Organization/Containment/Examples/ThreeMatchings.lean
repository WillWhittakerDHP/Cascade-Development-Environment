import CascadeMemory.Organization.Containment.PairLaw

/-!
# Witnesses sharing at most one whole do not make negations jointly lawful

Four names `B`, `E`, `X`, `Y` have three perfect matchings, and each of `T₁`, `T₂`, `T₃` is included in the unions along
two of them (`Φ`). Each of two negations has a lawful faithful realization with the accepted inclusions, and its witness
can be taken in the wholes `T₁`, `B`, `E`, respectively `T₂`, `B`, `X`, which share only `B`. No lawful faithful
realization has both (`joint_negations_fail`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Containment.Examples.ThreeMatchings

/-- Seven pairwise incomparable names. -/
inductive N7 | T₁ | T₂ | T₃ | B | E | X | Y
  deriving DecidableEq

open N7

instance : Fintype N7 := ⟨{T₁, T₂, T₃, B, E, X, Y}, by intro x; cases x <;> simp⟩

instance : PartialOrder N7 where
  le := (· = ·)
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Each `Tᵢ` lies in two unions of two names. -/
def Φ : Set (Set N7 × Set N7) :=
  {({T₁}, {X, B}), ({T₁}, {Y, E}), ({T₂}, {B, E}), ({T₂}, {X, Y}), ({T₃}, {B, Y}), ({T₃}, {E, X})}

/-- Points `0, 1` split `B, E, X, Y` as `BE | XY`, points `2, 3` as `EX | BY`, points `4, 5` as `BX | EY`. -/
def rep (S₁ S₂ S₃ : Finset (Fin 6)) : N7 → Finset (Fin 6)
  | T₁ => S₁ | T₂ => S₂ | T₃ => S₃ | B => {0, 3, 4} | E => {0, 2, 5} | X => {1, 2, 4} | Y => {1, 3, 5}

theorem not_joint {U : Type} {F : N7 → Set U} (hF : Faithful F) (hL : PairLaw F)
    (hΦ : ∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) (h₁ : ¬ unionF F {T₁} ⊆ unionF F {X, Y})
    (h₂ : ¬ unionF F {T₂} ⊆ unionF F {E, Y}) : False := by
  have sep : ∀ g h, g ≠ h → ∃ x, x ∈ F g ∧ x ∉ F h := fun g h hne =>
    Set.not_subset.1 fun hs => hne ((hF g h).2 hs)
  have eq : ∀ {a b} g h, g ≠ h → a ∈ F g → b ∈ F g → a ∈ F h → b ∈ F h → a = b :=
    fun g h hne ha hb ha' hb' => by_contra fun hab => hne (hL g h _ _ hab ha hb ha' hb')
  simp only [Φ, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.subset_def,
    mem_unionF, exists_eq_or_imp, exists_eq_left, not_forall, not_or] at hΦ h₁ h₂
  obtain ⟨a, b, c, d, e, f⟩ := hΦ
  obtain ⟨p, hp, hpX, hpY⟩ := h₁
  obtain ⟨q, hq, hqE, hqY⟩ := h₂
  have hpB := (a p hp).resolve_left hpX
  have hpE := (b p hp).resolve_left hpY
  have hqB := (c q hq).resolve_right hqE
  have hqX := (d q hq).resolve_right hqY
  obtain ⟨p', hp', hpB'⟩ := sep T₁ B (by decide)
  obtain ⟨q', hq', hqB'⟩ := sep T₂ B (by decide)
  have hpX' := (a p' hp').resolve_right hpB'
  have hqE' := (c q' hq').resolve_left hqB'
  have hpY' := (b p' hp').resolve_right fun h => hpB' (eq T₁ E (by decide) hp hp' hpE h ▸ hpB)
  have hqY' := (d q' hq').resolve_left fun h => hqB' (eq T₂ X (by decide) hq hq' hqX h ▸ hqB)
  -- a member of `T₃` is one of the four, and it is not both of `p`, `p'`, nor both of `q`, `q'`
  have key : ∀ r ∈ F T₃, r = p ∨ r = p' ∨ r = q ∨ r = q' := fun r hr => by
    rcases e r hr with h | h <;> rcases f r hr with h' | h'
    · exact .inl (eq B E (by decide) h hpB h' hpE)
    · exact .inr (.inr (.inl (eq B X (by decide) h hqB h' hqX)))
    · exact .inr (.inr (.inr (eq Y E (by decide) h hqY' h' hqE')))
    · exact .inr (.inl (eq Y X (by decide) h hpY' h' hpX'))
  have hpp : ¬ (p ∈ F T₃ ∧ p' ∈ F T₃) := fun h => hpB' (eq T₁ T₃ (by decide) hp hp' h.1 h.2 ▸ hpB)
  have hqq : ¬ (q ∈ F T₃ ∧ q' ∈ F T₃) := fun h => hqB' (eq T₂ T₃ (by decide) hq hq' h.1 h.2 ▸ hqB)
  have h1 : p' ∈ F T₃ ∨ q' ∈ F T₃ := by
    obtain ⟨r, hr, hn⟩ := sep T₃ B (by decide)
    rcases key r hr with rfl | rfl | rfl | rfl <;> tauto
  have h2 : p' ∈ F T₃ ∨ q ∈ F T₃ := by
    obtain ⟨r, hr, hn⟩ := sep T₃ E (by decide)
    rcases key r hr with rfl | rfl | rfl | rfl <;> tauto
  have h3 : p ∈ F T₃ ∨ q' ∈ F T₃ := by
    obtain ⟨r, hr, hn⟩ := sep T₃ X (by decide)
    rcases key r hr with rfl | rfl | rfl | rfl <;> tauto
  have h4 : p ∈ F T₃ ∨ q ∈ F T₃ := by
    obtain ⟨r, hr, hn⟩ := sep T₃ Y (by decide)
    rcases key r hr with rfl | rfl | rfl | rfl <;> tauto
  tauto

theorem joint_negations_fail :
    (∃ (U : Type) (F : N7 → Set U) (x : U), Faithful F ∧ PairLaw F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
        ¬ unionF F {T₁} ⊆ unionF F {X, Y} ∧ {g | x ∈ F g} = {T₁, B, E}) ∧
    (∃ (U : Type) (F : N7 → Set U) (x : U), Faithful F ∧ PairLaw F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
        ¬ unionF F {T₂} ⊆ unionF F {E, Y} ∧ {g | x ∈ F g} = {T₂, B, X}) ∧
    ¬ ∃ (U : Type) (F : N7 → Set U), Faithful F ∧ PairLaw F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
        ¬ unionF F {T₁} ⊆ unionF F {X, Y} ∧ ¬ unionF F {T₂} ⊆ unionF F {E, Y} := by
  refine ⟨⟨Fin 6, fun g => rep {0, 1} {2, 3} {4, 5} g, 0, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨Fin 6, fun g => rep {2, 3} {4, 5} {0, 1} g, 4, ?_, ?_, ?_, ?_, ?_⟩,
    fun ⟨_, _, hF, hL, hΦ, h₁, h₂⟩ => not_joint hF hL hΦ h₁ h₂⟩
  all_goals first
    | (intro g h; rw [Finset.coe_subset]; show g = h ↔ _; revert g h; decide)
    | (intro g h a b; simp only [Finset.mem_coe]; revert g h a b; decide)
    | (ext g; cases g <;> simp [rep])
    | (simp only [Φ, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.subset_def,
        mem_unionF, exists_eq_or_imp, exists_eq_left, Finset.mem_coe]; decide)

end Cascade.Organization.Containment.Examples.ThreeMatchings
