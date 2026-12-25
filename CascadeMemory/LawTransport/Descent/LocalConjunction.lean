import CascadeMemory.LawTransport.Descent.Basic
import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Local laws as window-local conjunctions, and images of conjunctions

* `localConj_iff_local`: the window-local conjunctions of `Cascade.Form.Splits.LocalHull` (complete
  assignments, coordinate windows `u j`) are exactly `Cascade.LawTransport.Local` for the
  restriction views `res (u j)`.
* `lawImage_inter_iff`: images commute with a conjunction iff every coarse case reached by an
  `L`-case and by an `M`-case of `Γ` is reached by an `L ∩ M`-case (per-fibre common witness).
* `descends_iff_forall_inter`: `L` descends iff images commute with every conjunction `L ∩ M`, and
  singletons `M` suffice. So the hypothesis of `lawImage_inter_of_descends` is necessary for all `M`
  together, but not for one fixed `M`: there images can commute with the conjunction although
  neither conjunct descends (`inter_commutes_without_descent`).
* `invisible_field`: a law invisible in the coarse family leaves the field of every question that
  factors through `f` unchanged.
-/

open Cascade.Form.Splits.LocalHull (AgreeOn LocalConj proj_eq_iff)
open Cascade.Form.Glue.Windows.JoinDependency (res)

namespace Cascade.LawTransport.LocalConjunction

open Set LawTransport

section Windows

variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

theorem localConj_iff_local (E : Set (∀ i, X i)) :
    LocalConj u E ↔ Local (fun j => res (V := X) (u j)) E := by
  constructor
  · rintro ⟨P, hP, hEq⟩
    refine ⟨fun j => {z | ∃ x, res (u j) x = z ∧ P j x}, ?_⟩
    ext x
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
    rw [hEq x]
    constructor
    · intro h j; exact ⟨x, rfl, h j⟩
    · intro h j
      obtain ⟨x', e, hx'⟩ := h j
      exact (hP j x' x ((proj_eq_iff _ _ _).1 e)).1 hx'
  · rintro ⟨A, rfl⟩
    refine ⟨fun j x => res (u j) x ∈ A j, fun j x y hxy => ?_, fun x => ?_⟩
    · show res (u j) x ∈ A j ↔ res (u j) y ∈ A j
      rw [(proj_eq_iff _ _ _).2 hxy]
    · simp only [mem_iInter, mem_preimage]

end Windows

variable {X Y : Type*}

theorem lawImage_inter_iff (Γ : Set X) (f : X → Y) (L M : Set X) :
    lawImage Γ f (L ∩ M) = lawImage Γ f L ∩ lawImage Γ f M ↔
      ∀ x ∈ Γ ∩ L, ∀ x' ∈ Γ ∩ M, f x = f x' → ∃ z ∈ Γ ∩ (L ∩ M), f z = f x := by
  constructor
  · intro h x hx x' hx' e
    have : f x ∈ lawImage Γ f L ∩ lawImage Γ f M := ⟨⟨x, hx, rfl⟩, ⟨x', hx', e.symm⟩⟩
    rw [← h] at this
    obtain ⟨z, hz, hfz⟩ := this
    exact ⟨z, hz, hfz⟩
  · intro h
    refine subset_antisymm (lawImage_inter_subset Γ f L M) ?_
    rintro y ⟨⟨x, hx, rfl⟩, x', hx', e⟩
    obtain ⟨z, hz, hfz⟩ := h x hx x' hx' e.symm
    exact ⟨z, hz, hfz⟩

theorem descends_iff_forall_inter (Γ : Set X) (f : X → Y) (L : Set X) :
    Descends Γ f L ↔ ∀ M : Set X, lawImage Γ f (L ∩ M) = lawImage Γ f L ∩ lawImage Γ f M := by
  constructor
  · intro h M; exact lawImage_inter_of_descends h
  · intro h
    rw [descends_iff_preimage]
    rintro x ⟨hx, hy⟩
    have hm : f x ∈ lawImage Γ f L ∩ lawImage Γ f {x} := ⟨hy, ⟨x, ⟨hx, rfl⟩, rfl⟩⟩
    rw [← h {x}] at hm
    obtain ⟨z, ⟨_, hzL, hzx⟩, _⟩ := hm
    rw [mem_singleton_iff] at hzx
    exact hzx ▸ hzL

theorem inter_commutes_without_descent :
    let f : Bool → Unit := fun _ => ()
    lawImage univ f ({true} ∩ {true}) = lawImage univ f {true} ∩ lawImage univ f {true} ∧
      ¬ Descends univ f {true} := by
  intro f
  refine ⟨by rw [inter_self, inter_self], fun h => ?_⟩
  have := (descends_lawImage h false trivial).2 ⟨true, ⟨trivial, rfl⟩, rfl⟩
  simp at this

theorem invisible_field {A : Type*} (Γ : Set X) (f : X → Y) (L : Set X) (q' : Y → A)
    (h : lawImage Γ f L = f '' Γ) : (q' ∘ f) '' (Γ ∩ L) = (q' ∘ f) '' Γ := by
  rw [image_comp, image_comp]
  exact congrArg _ h

end Cascade.LawTransport.LocalConjunction
