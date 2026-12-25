import CascadeMemory.Form.Splits.ProfileTrees

/-!
# Response profiles at a node: order and restricted partners

Order response profiles pointwise by any order on the outcomes.  Raising the profiles of a node's
finitely many children raises the profile of the node (`node_profile_mono`), so the combining maps of
`node_profile_factors` are monotone.  `node_profile_congr` is the case of equality.

Let only the pairs in `Γ` of a node state and an exterior be admitted, and compare two states of a
child only where both are admitted.  The comparison still passes to the node at an exterior with which
every mixture of the two node states is admitted (`node_outcome_rel`).  So messages of the children that
are adequate one at a time are adequate together when admitted states with the same messages have only
admitted mixtures (`exists_node_decoder`); `Γ` need not be a product.  Without a condition on mixtures
this fails already for two children: `PromiseCut.const_pair_not_adequate`.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} {E O : Type*}

theorem node_outcome_rel (R : O → O → Prop) (hr : ∀ o, R o o) (ht : ∀ a b c, R a b → R b c → R a c)
    (Q : (∀ j, Y j) → E → O) (Γ : Set ((∀ j, Y j) × E)) (y y' : ∀ j, Y j) (e : E)
    (hΓ : ∀ s : Finset J, (s.piecewise y' y, e) ∈ Γ)
    (h : ∀ j z, (Function.update z j (y j), e) ∈ Γ → (Function.update z j (y' j), e) ∈ Γ →
      R (Q (Function.update z j (y j)) e) (Q (Function.update z j (y' j)) e)) :
    R (Q y e) (Q y' e) :=
  rel_of_update (Q := (Q · e)) R hr ht (Set.toFinite _) fun s j hj => by
    have h1 : Function.update (s.piecewise y' y) j (y j) = s.piecewise y' y := by simp [hj]
    have h2 := h j (s.piecewise y' y) (by rw [h1]; exact hΓ s) (by rw [← Finset.piecewise_insert]; exact hΓ _)
    rwa [h1] at h2

theorem node_profile_mono [Preorder O] (Q : (∀ j, Y j) → E → O) (y y' : ∀ j, Y j)
    (h : ∀ j, childProf Q j (y j) ≤ childProf Q j (y' j)) : nodeProf Q y ≤ nodeProf Q y' := fun e =>
  node_outcome_rel (· ≤ ·) le_refl (fun _ _ _ => le_trans) Q Set.univ y y' e (fun _ => trivial)
    fun j z _ _ => h j z e

theorem exists_node_decoder [Nonempty O] {M : J → Type*} (Q : (∀ j, Y j) → E → O)
    (Γ : Set ((∀ j, Y j) × E)) (m : ∀ j, Y j → M j)
    (hΓ : ∀ y y' e, (y, e) ∈ Γ → (y', e) ∈ Γ → (∀ j, m j (y j) = m j (y' j)) →
      ∀ s : Finset J, (s.piecewise y' y, e) ∈ Γ)
    (hm : ∀ j a a', m j a = m j a' → ∀ z e, (Function.update z j a, e) ∈ Γ →
      (Function.update z j a', e) ∈ Γ → Q (Function.update z j a) e = Q (Function.update z j a') e) :
    ∃ d : (∀ j, M j) → E → O, ∀ y e, (y, e) ∈ Γ → d (fun j => m j (y j)) e = Q y e := by
  classical
  refine ⟨fun μ e => if h : ∃ y, (y, e) ∈ Γ ∧ (fun j => m j (y j)) = μ then Q h.choose e
    else Classical.arbitrary O, fun y e hy => ?_⟩
  have h : ∃ y', (y', e) ∈ Γ ∧ (fun j => m j (y' j)) = fun j => m j (y j) := ⟨y, hy, rfl⟩
  have hj := congrFun h.choose_spec.2
  simp only [dif_pos h]
  exact node_outcome_rel Eq (fun _ => rfl) (fun _ _ _ => Eq.trans) Q Γ _ y e
    (hΓ _ y e h.choose_spec.1 hy hj) fun j z => hm j _ _ (hj j) z e

end Cascade.Form.Splits.ProfileTrees
