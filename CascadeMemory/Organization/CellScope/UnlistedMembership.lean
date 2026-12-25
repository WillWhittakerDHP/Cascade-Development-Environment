import CascadeMemory.Organization.CellScope.ExtensionReadings
import CascadeMemory.Organization.CellScope.MarkerValues

/-!
# Asking whether an unlisted bearer is in a class

The question is never listing-stable (`unlisted_class_unstable`).  "Is it in the class?" and "is it not in the class?"
have the same possible verdicts over the listing extensions, *yes* and *no* (`possible_class_eq`), and opposite
verdicts over each one (`semanticAnswer_class`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen
open Cascade.Examples.Supplied (world world_admissible)

/-- "Is description `0` in class `k`?", or its negation when `pos` is `false`. -/
def classQuestion (S : Spec) (k : ℕ) (pos : Bool) : Question :=
  let φ : Fml := .constituent (1 + S.np + k) (.d 0)
  ⟨.denotes (.d 0), if pos then φ else .not φ⟩

variable {S S' : Spec} {b k : ℕ}

theorem semanticAnswer_class (h : Spec.ListingExtension S S') (hk : k < S.K) (pos : Bool) :
    semanticAnswer { single S b with org := S'.org } (classQuestion S k pos) =
      .determined (if (b ∈ S'.bs ∧ S'.cls k b = true ↔ pos = true) then .yes else .no) := by
  have hc := constituent_class_iff S' (by simpa [Spec.K, h.ks_eq] using hk : k < S'.K) b
  rw [h.np_eq] at hc
  rw [Organization.Atoms.semanticAnswer_eq]
  have hex : ∃ W, AdmissibleA S'.org.atoms (single S b).toA W :=
    ⟨world [some b], world_admissible rfl rfl _ rfl (by simp [single, Input.toA])⟩
  split_ifs with hp <;> rw [← hc] at hp
  · refine verdict_yes hex fun W hA => ?_
    cases pos <;> simp_all [classQuestion, fsemA, Tm.eval, ref0 hA Nat.one_pos rfl]
  · refine verdict_no hex fun W hA => ?_
    cases pos <;> simp_all [classQuestion, fsemA, Tm.eval, ref0 hA Nat.one_pos rfl]

theorem possible_class_eq (hb : b ∉ S.bs) (hk : k < S.K) (pos : Bool) :
    {v | (extensionSpace S (single S b) (classQuestion S k pos)).Possible v} = {.determined .yes, .determined .no} := by
  classical
  let S₁ : Spec := { S with bs := b :: S.bs, cls := fun j c => c = b || S.cls j c }
  have h₁ : Spec.ListingExtension S S₁ := ⟨rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, fun j c hc => by
    simp [S₁, show c ≠ b from fun e => hb (e ▸ hc)]⟩
  have a₀ := semanticAnswer_class (b := b) (.refl S) hk pos
  have a₁ := semanticAnswer_class (b := b) h₁ hk pos
  ext v
  constructor
  · rintro ⟨_, _, S', hS, _, rfl⟩
    simp only [extensionSpace, semanticAnswer_class hS hk pos]
    split_ifs <;> simp
  · have m₀ : (extensionSpace S (single S b) (classQuestion S k pos)).Possible _ :=
      ⟨(), trivial, S, .refl S, trivial, a₀⟩
    have m₁ : (extensionSpace S (single S b) (classQuestion S k pos)).Possible _ := ⟨(), trivial, S₁, h₁, trivial, a₁⟩
    cases pos <;> simp [hb, S₁] at m₀ m₁ <;> rintro (rfl | rfl) <;> assumption

theorem unlisted_class_unstable (hb : b ∉ S.bs) (hk : k < S.K) (pos : Bool) :
    ¬ ListingStable S (single S b) (classQuestion S k pos) := fun h => by
  have e := possible_class_eq hb hk pos
  rw [(extensionSpace_possible_eq_singleton_iff ..).2 ⟨h, rfl⟩] at e
  have h₁ := e.ge (Set.mem_insert _ _)
  have h₂ := e.ge (Set.mem_insert_of_mem _ rfl)
  cases h₁.trans h₂.symm

end Cascade.Organization.CellScope.Listing
