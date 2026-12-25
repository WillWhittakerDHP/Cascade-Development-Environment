import CascadeMemory.Form.Splits.Hull.LocalHull
import CascadeMemory.Organization.Laws.Separable

/-!
# Uniformity across bearers

A pointwise law is a separable law that treats all bearers alike (`pointwise_iff_separable_permInvariant`).  A
separable law becomes pointwise once each bearer carries, as a further perspective, a mark through which its allowed
set factors (`exists_pointwise_of_mark`), for instance the bearer itself.  A law can be permutation invariant and not
separable, or separable and not permutation invariant (`coupling_nonuniformity_independent`).  A law is separable iff
its model family is its own hull over single bearers (`separable_iff_hull_eq`).
-/

set_option autoImplicit false

namespace Cascade.Organization.SeparableLaws
open Organization.Laws _root_.Organization.Perspectives

variable {β P C : Type}

/-- The law does not distinguish bearers: permuting them preserves it. -/
def PermInvariant (L : Organization.Laws.Law β P C) : Prop :=
  ∀ (σ : Equiv.Perm β) (c : Classif β P C), L (fun p b => c p (σ b)) ↔ L c

theorem pointwise_iff_separable_permInvariant (L : Organization.Laws.Law β P C) :
    Pointwise L ↔ Separable L ∧ PermInvariant L := by
  classical
  constructor
  · exact fun h => ⟨pointwise_separable h, fun σ c => by
      obtain ⟨A, hA⟩ := h
      rw [hA, hA]; exact (σ.surjective.forall (p := fun b => sigC c b ∈ A)).symm⟩
  · rintro ⟨⟨A, hA⟩, hσ⟩
    refine (pointwise_iff_recombination L).2 fun c h => (hA c).2 fun b => ?_
    obtain ⟨c', b', hc', he⟩ := h b
    have : sigC c' (Equiv.swap b b' b) ∈ A b := (hA _).1 ((hσ (Equiv.swap b b') c').2 hc') b
    rwa [Equiv.swap_apply_left, he] at this

/-- `c` with one further perspective, `none`, in which each bearer is in exactly the class of its mark. -/
def withMark {M : Type} (m : β → M) (c : Classif β P C) : Classif β (Option P) (C ⊕ M)
  | none, b, x => x = .inr (m b)
  | some p, b, x => ∃ y, x = .inl y ∧ c p b y

theorem exists_pointwise_of_mark {M : Type} (m : β → M) {L : Organization.Laws.Law β P C}
    (h : ∃ A : M → Set (P → Set C), ∀ c, L c ↔ ∀ b, sigC c b ∈ A (m b)) :
    ∃ L' : Organization.Laws.Law β (Option P) (C ⊕ M), Pointwise L' ∧ ∀ c, L c ↔ L' (withMark m c) := by
  obtain ⟨A, hA⟩ := h
  let T : Set (Option P → Set (C ⊕ M)) := {t | ∀ k, .inr k ∈ t none → (fun p => {y | .inl y ∈ t (some p)}) ∈ A k}
  refine ⟨fun c => ∀ b, sigC c b ∈ T, ⟨T, fun _ => Iff.rfl⟩, fun c => (hA c).trans (forall_congr' fun b => ?_)⟩
  simp only [T, sigC, sig, withMark, Set.mem_setOf_eq, Sum.inr.injEq, Sum.inl.injEq, exists_eq_left', forall_eq]
  rfl

theorem coupling_nonuniformity_independent {b₁ b₂ : β} (hne : b₁ ≠ b₂) (p : P) (x : C) :
    (PermInvariant (ExLaw (β := β) p x) ∧ ¬ Separable (ExLaw (β := β) p x)) ∧
    (PermInvariant (AtMostOneLaw (β := β) p x) ∧ ¬ Separable (AtMostOneLaw (β := β) p x)) ∧
    Separable (β := ℕ) Organization.IntegratedLaws.perspLaw ∧
      ¬ PermInvariant (β := ℕ) Organization.IntegratedLaws.perspLaw := by
  refine ⟨⟨fun σ c => (σ.surjective.exists (p := fun b => c p b x)).symm, exLaw_not_separable_general hne p x⟩,
    ⟨fun σ c => ?_, atMostOneLaw_not_separable hne p x⟩, perspLaw_separable, fun h =>
      perspLaw_not_pointwise ((pointwise_iff_separable_permInvariant _).2 ⟨perspLaw_separable, h⟩)⟩
  exact ⟨fun h b b' hb hb' => σ.symm.injective (h _ _ (by simpa using hb) (by simpa using hb')),
    fun h b b' hb hb' => σ.injective (h _ _ hb hb')⟩

theorem separable_iff_hull_eq (L : Organization.Laws.Law β P C) :
    Separable L ↔ Form.Splits.LocalHull.H (fun b : β => {b}) (sigC '' {c | L c}) = sigC '' {c | L c} := by
  rw [separable_iff_mixing, Set.Subset.antisymm_iff, and_iff_left (Form.Splits.LocalHull.subset_hull _ _)]
  constructor
  · intro h f hf
    refine ⟨ofSigs f, h _ fun b => ?_, rfl⟩
    obtain ⟨_, ⟨c, hc, rfl⟩, hb⟩ := hf b
    exact ⟨c, hc, (hb b rfl).symm⟩
  · intro h c hc
    obtain ⟨c', hc', he⟩ := h (a := sigC c) fun b => by
      obtain ⟨c', hc', he⟩ := hc b
      exact ⟨_, ⟨c', hc', rfl⟩, by rintro _ rfl; exact he.symm⟩
    exact ofSigs_sigC c ▸ he ▸ hc'

end Cascade.Organization.SeparableLaws
