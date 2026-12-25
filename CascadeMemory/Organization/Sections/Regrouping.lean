import CascadeMemory.Organization.Sections.BorneConditions
import CascadeMemory.Organization.Views.BooleanReadings
import CascadeMemory.Form.Splits.Closure.Basic

/-!
# What regrouping keeps of memberships, admission and wires

Regrouping the participants keeps their varying membership: an organization with conditions is a choice, in each
group, of an organization of that group with conditions (`regroupMembers`).  An admission remains a condition on each
group separately exactly when it splits along the grouping (`isBox_regroup_iff_splits`), that is, by
`Form.Splits.splits_iff_conj`, when it is a conjunction of conditions each reading one group.  With nonempty value
types, a relation between coordinates in two groups splits iff it is a product (`splits_rel_iff`); a wire that equates
them, with at least two values, is not one (`wire_not_isBox`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Sections

open Views.BooleanReadings Form.Splits

variable {B G : Type} (V : B → Type) (g : B → G)

/-- An organization of all participants with their conditions, as one organization with conditions in each group. -/
noncomputable def regroupMembers :
    (Σ m : Set B, Asg V m) ≃ ∀ k, Σ m : Set {b // g b = k}, Asg (fun b => V b.1) m :=
  (sigma_equiv_padded V).trans ((regroup (fun b => Option (V b)) g).trans
    (Equiv.piCongrRight fun k => (sigma_equiv_padded fun b : {b // g b = k} => V b.1).symm))

theorem mem_regroupMembers (x : Σ m : Set B, Asg V m) (k : G) (b : {b // g b = k}) :
    b ∈ (regroupMembers V g x k).1 ↔ b.1 ∈ x.1 := by
  change (pad V x.2 b.1).isSome = true ↔ _
  by_cases h : b.1 ∈ x.1 <;> simp [pad, h]

theorem isBox_regroup_iff_splits (C : Set (∀ b, V b)) : IsBox (regroup V g '' C) ↔ Splits g C := by
  constructor
  · rintro ⟨A, hA⟩ y hy
    have h : regroup V g (glue g y) ∈ Set.pi Set.univ A := fun k _ => by
      have h1 : regroup V g (y k) ∈ Set.pi Set.univ A := hA ▸ ⟨_, hy k, rfl⟩
      have h2 : regroup V g (glue g y) k = regroup V g (y k) k := by
        funext ⟨b, hb⟩; subst hb; rfl
      rw [h2]; exact h1 k trivial
    rw [← hA] at h
    obtain ⟨x, hx, he⟩ := h
    exact (regroup V g).injective he ▸ hx
  · intro h
    refine ⟨fun k => {z | ∃ x ∈ C, regroup V g x k = z}, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩ k _; exact ⟨x, hx, rfl⟩
    · choose x hx he using fun k => hy k trivial
      refine ⟨_, h x hx, funext fun k => ?_⟩
      rw [← he k]; funext ⟨b, hb⟩; subst hb; rfl

theorem splits_rel_iff {V : B → Type} [∀ b, Nonempty (V b)] {g : B → G} {b b' : B} (h : g b ≠ g b')
    (R : V b → V b' → Prop) :
    Splits g {x : ∀ b, V b | R (x b) (x b')} ↔ ∀ u v u' v', R u v → R u' v' → R u v' := by
  classical
  have hb : b ≠ b' := fun e => h (e ▸ rfl)
  constructor
  · intro H u v u' v' h1 h2
    let z : ∀ b, V b := fun b => Classical.arbitrary _
    let p (u : V b) (v : V b') : ∀ b, V b := Function.update (Function.update z b u) b' v
    have pb (u v) : p u v b = u := by simp [p, hb]
    have pb' (u v) : p u v b' = v := by simp [p]
    have := H (fun k => if k = g b then p u v else p u' v') fun k => by
      by_cases hk : k = g b
      · simpa [hk, pb, pb'] using h1
      · simpa [hk, pb, pb'] using h2
    simpa [glue, h.symm, pb, pb'] using this
  · exact fun H y hy => H _ _ _ _ (hy (g b)) (hy (g b'))

theorem wire_not_isBox {X : Type} [Nontrivial X] {b b' : B} (h : g b ≠ g b') :
    ¬ IsBox (regroup (fun _ => X) g '' {x | x b = x b'}) := by
  rw [isBox_regroup_iff_splits, splits_rel_iff (V := fun _ => X) h (· = ·)]
  obtain ⟨u, v, huv⟩ := exists_pair_ne X
  exact fun H => huv (H u u v v rfl rfl)

end Cascade.Organization.Sections
