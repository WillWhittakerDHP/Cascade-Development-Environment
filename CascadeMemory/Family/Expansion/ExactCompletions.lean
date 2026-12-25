import CascadeMemory.Family.Expansion.Limits
import CascadeMemory.Inquiry.Menus.SufficientPartitions

/-!
# Coarsest completions and their joint kernels

An observation matters for completion only through its kernel on the family.  On the family, `o` completes `s` for `q`
when `E ⊓ S ≤ Q` for the kernels `E`, `S`, `Q` of `o`, `s`, `q` (`resolves_pair_iff_inf_le`).  Every completion lies
below a coarsest one (`exists_coarsest_completion`), and a completion is coarsest iff any two of its classes contain a
pair that `S` relates and `Q` does not (`maximal_completion_iff`): completions are the sufficient partitions for the
sets on which `S` implies `Q` (`completes_iff_sufficient`).  A completion that forgets everything `q` forgets has joint
kernel exactly `Q ⊓ S` (`exact_of_le`); so some coarsest completion is always exact (`exists_exact_coarsest`).  All of
them are, exactly when there are no two situations with the same `s` and `q` beside an unsettled `s`-cell other than
theirs (`coarsest_exact_iff`): so it is in `Examples.XorAxis`, and not in the five points of `Examples.FinerJoint`
(`Examples.coarsest_exact_xor_not_fivePoint`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Refinement

open Cascade.Observation
open Cascade.Inquiry.Menus.SufficientPartitions

theorem resolves_pair_iff_inf_le {M B C A : Type} {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔
      Setoid.ker (Γ.restrict o) ⊓ Setoid.ker (Γ.restrict s) ≤ Setoid.ker (Γ.restrict q) :=
  resolves_pair_iff_kernel.trans
    ⟨fun h x y he => h x x.2 y y.2 he.2 he.1, fun h x hx y hy hs ho => @h ⟨x, hx⟩ ⟨y, hy⟩ ⟨ho, hs⟩⟩

variable {X : Type*} {S Q E : Setoid X}

theorem isLowerSet_completing : IsLowerSet {A : Set X | ∀ x ∈ A, ∀ y ∈ A, S x y → Q x y} :=
  fun _ _ hBA h x hx y hy => h x (hBA hx) y (hBA hy)

theorem completes_iff_sufficient {F : Setoid X} :
    F ⊓ S ≤ Q ↔ Sufficient (Subtype.val : {A : Set X | ∀ x ∈ A, ∀ y ∈ A, S x y → Q x y} → Set X) F :=
  Iff.trans ⟨fun h _ _ ha _ hb hs => h ⟨F.trans (F.symm ha) hb, hs⟩, fun h x _ ⟨hF, hS⟩ => h x _ (F.refl x) _ hF hS⟩
    (sufficient_val_iff isLowerSet_completing).symm

theorem exists_coarsest_completion (h : E ⊓ S ≤ Q) :
    ∃ F, E ≤ F ∧ Maximal (fun F : Setoid X => F ⊓ S ≤ Q) F := by
  simp only [completes_iff_sufficient] at h ⊢
  refine h.exists_le_maximal fun c _ hch hA => (offers_val_iff isLowerSet_completing).2 ?_
  rintro x ⟨A, hA', hx⟩ y ⟨B, hB, hy⟩
  obtain ⟨K, hK, h1, h2⟩ := hch.directedOn A hA' B hB
  exact (offers_val_iff isLowerSet_completing).1 (hA K hK) x (h1 hx) y (h2 hy)

theorem maximal_completion_iff : Maximal (fun F : Setoid X => F ⊓ S ≤ Q) E ↔
    E ⊓ S ≤ Q ∧ ∀ x y, ¬ E x y → ∃ x' y', E x x' ∧ E y y' ∧ S x' y' ∧ ¬ Q x' y' := by
  suffices ∀ h : E ⊓ S ≤ Q, Maximal (fun F : Setoid X => F ⊓ S ≤ Q) E ↔
      ∀ x y, ¬ E x y → ∃ x' y', E x x' ∧ E y y' ∧ S x' y' ∧ ¬ Q x' y' from
    ⟨fun h => ⟨h.1, (this h.1).1 h⟩, fun h => (this h.1).2 h.2⟩
  intro h
  have h' := completes_iff_sufficient.1 h
  simp only [completes_iff_sufficient, h'.maximal_iff, offers_val_iff isLowerSet_completing]
  refine forall₂_congr fun x y => imp_congr_right fun _ => ⟨fun hn => ?_, ?_⟩
  · by_contra! hn'
    refine hn ?_
    rintro a (ha | ha) b (hb | hb) hS
    · exact h ⟨E.trans (E.symm ha) hb, hS⟩
    · exact hn' a b ha hb hS
    · exact Q.symm (hn' b a hb ha (S.symm hS))
    · exact h ⟨E.trans (E.symm ha) hb, hS⟩
  · rintro ⟨a, b, ha, hb, hS, hQ⟩ hh
    exact hQ (hh a (.inl ha) b (.inr hb) hS)

theorem exact_of_le (h : E ⊓ S ≤ Q) (hQ : Q ≤ E) : E ⊓ S = Q ⊓ S :=
  le_antisymm (le_inf h inf_le_right) (inf_le_inf_right S hQ)

theorem exists_exact_coarsest :
    ∃ F, Q ≤ F ∧ Maximal (fun F : Setoid X => F ⊓ S ≤ Q) F ∧ F ⊓ S = Q ⊓ S :=
  let ⟨F, hF, hmax⟩ := exists_coarsest_completion (S := S) (inf_le_left : Q ⊓ S ≤ Q)
  ⟨F, hF, hmax, exact_of_le hmax.1 hF⟩

theorem coarsest_exact_iff :
    (∀ E, Maximal (fun F : Setoid X => F ⊓ S ≤ Q) E → E ⊓ S = Q ⊓ S) ↔
      ¬ ∃ x y u v, x ≠ y ∧ S x y ∧ Q x y ∧ S u v ∧ ¬ Q u v ∧ ¬ S x u := by
  classical
  constructor
  · rintro h ⟨x, y, u, v, hne, hs, hq, hs', hq', hxu⟩
    -- join `u` to `x` and `v` to `y`, and coarsen
    let f : X → X := fun m => if m = u then x else if m = v then y else m
    have hyv : ¬ S y v := fun h => hxu (S.trans (S.trans hs h) (S.symm hs'))
    have hf : Setoid.ker f ⊓ S ≤ Q := by
      rintro a b ⟨hab, hS⟩
      have hab : f a = f b := hab
      simp only [f] at hab
      split_ifs at hab <;> subst_vars
      all_goals first
        | exact Q.refl _ | exact absurd rfl hne | exact absurd hS hxu | exact absurd hS hyv
        | exact absurd (S.symm hS) hxu | exact absurd (S.symm hS) hyv
    obtain ⟨F, hF, hmax⟩ := exists_coarsest_completion hf
    have hxy : F x y := (h F hmax ▸ (⟨hq, hs⟩ : (Q ⊓ S) x y) : (F ⊓ S) x y).1
    have hu : F u x := hF (show f u = f x by
      have : x ≠ u := fun e => hxu (e ▸ S.refl x)
      have : x ≠ v := fun e => hxu (e ▸ S.symm hs')
      simp [f, *])
    have hv : F y v := hF (show f y = f v by
      have : y ≠ v := fun e => hyv (e ▸ S.refl y)
      have : v ≠ u := fun e => hq' (e ▸ Q.refl u)
      have : y ≠ u := fun e => hyv (e ▸ hs')
      simp [f, *])
    exact hq' (hmax.1 ⟨F.trans (F.trans hu hxy) hv, hs'⟩)
  · intro h E hE
    refine le_antisymm (le_inf hE.1 inf_le_right) (le_inf (fun x y hxy => ?_) inf_le_right)
    by_contra hn
    obtain ⟨a, b, ha, hb, hS, hq⟩ := (maximal_completion_iff.1 hE).2 x y hn
    have hx : ¬ S x a := fun hs => hq (Q.trans (hE.1 ⟨E.symm ha, S.symm hs⟩) (Q.trans hxy.1
      (hE.1 ⟨hb, S.trans (S.symm hxy.2) (S.trans hs hS)⟩)))
    exact h ⟨x, y, a, b, fun e => hn (e ▸ E.refl x), hxy.2, hxy.1, hS, hq, hx⟩

end Cascade.Family.Expansion.Refinement

namespace Cascade.Family.Expansion.Examples

theorem coarsest_exact_xor_not_fivePoint :
    (∀ E, Maximal (fun F => F ⊓ Setoid.ker XorAxis.s ≤ Setoid.ker XorAxis.q) E →
      E ⊓ Setoid.ker XorAxis.s = Setoid.ker XorAxis.q ⊓ Setoid.ker XorAxis.s) ∧
    ¬ ∀ E, Maximal (fun F => F ⊓ Setoid.ker FinerJoint.s ≤ Setoid.ker FinerJoint.q) E →
      E ⊓ Setoid.ker FinerJoint.s = Setoid.ker FinerJoint.q ⊓ Setoid.ker FinerJoint.s := by
  simp only [Refinement.coarsest_exact_iff, Setoid.ker_def]
  exact ⟨by decide, not_not.2 ⟨0, 1, 3, 4, by decide⟩⟩

end Cascade.Family.Expansion.Examples
