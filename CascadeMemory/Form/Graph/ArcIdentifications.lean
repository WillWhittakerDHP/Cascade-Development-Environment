import CascadeMemory.Form.Graph.DirectedReach
import CascadeMemory.Language.ConsequenceSystems.ClosedSets

/-!
# Added arcs are not elementary identifications

With three distinct vertices, the reachability relations cannot be assigned elements of an upper modular lattice so
that every arc between vertices not yet connected in its direction goes up by one cover (`no_elementary_arcs`). The
lattice of equivalence relations on any type is upper modular
(`Cascade.Language.ConsequenceSystems.setoid_isUpperModularLattice`), and there a cover merges exactly two blocks. The
assignment need not be injective or order preserving.
`Cascade.Language.ConsequenceSystems.ElementaryChanges.embeds_elementary_iff` treats assignments that embed the order,
and `exists_link_identifications` there sets of links.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.DirectedReach

open Relation

theorem no_elementary_arcs {V L : Type*} [Lattice L] [IsUpperModularLattice L] {a b c : V} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ ∃ Φ : Graph V → L, ∀ G u v, ¬ reach G u v → Φ (reach G) ⋖ Φ (reach (add G u v)) := by
  rintro ⟨Φ, h⟩
  have inv : ∀ (G : Graph V) (S : V → Prop) {x y}, (∀ i j, S i → G i j → S j) → S x → ¬ S y → ¬ reach G x y :=
    fun G S x y hS hx hy hr => by
      refine hy ?_
      clear hy
      induction hr with
      | refl => exact hx
      | tail _ e ih => exact hS _ _ ih e
  let O : Graph V := fun _ _ => False
  have h1 := h O a b (inv _ (· = a) (by simp [O]) rfl hab.symm)
  have h2 := h (add O a b) b c (inv _ (· = b) (by simp +contextual [O, add, hab.symm]) rfl hbc.symm)
  have h3 := h O a c (inv _ (· = a) (by simp [O]) rfl hac.symm)
  have h4 := h (add O a c) a b (inv _ (· ≠ b) (by simp +contextual [O, add, hbc.symm]) hab (by simp))
  have h5 := h (add (add O a c) a b) b c (inv _ (· = b) (by simp +contextual [O, add, hab.symm]) rfl hbc.symm)
  have same : reach (add (add (add O a c) a b) b c) = reach (add (add O a b) b c) := by
    ext x y
    constructor
    · refine ReflTransGen.lift' id ?_ x y
      rintro i j (((e | ⟨rfl, rfl⟩) | e) | e)
      · exact e.elim
      · exact (ReflTransGen.single (.inl (.inr ⟨rfl, rfl⟩))).tail (.inr ⟨rfl, rfl⟩)
      · exact .single (.inl (.inr e))
      · exact .single (.inr e)
    · exact ReflTransGen.mono (fun i j e => e.imp_left (·.imp_left Or.inl)) x y
  rw [same] at h5
  by_cases he : Φ (reach (add O a b)) = Φ (reach (add O a c))
  · exact h2.2 (he ▸ h4.lt) h5.lt
  · have hinf : Φ (reach (add O a c)) ⊓ Φ (reach (add O a b)) = Φ (reach O) :=
      (h3.eq_or_eq (le_inf h3.le h1.le) inf_le_left).resolve_right fun hle =>
        he ((h1.eq_or_eq h3.le (inf_eq_left.1 hle)).resolve_left h3.ne').symm
    have hd := covBy_sup_of_inf_covBy_left (hinf ▸ h3)
    have ha := covBy_sup_of_inf_covBy_right (hinf ▸ h1)
    have hc := (h2.eq_or_eq hd.le (sup_le (h4.le.trans h5.le) h2.le)).resolve_left hd.ne'
    exact (hc ▸ ha).2 h4.lt h5.lt

end Cascade.Form.Graph.DirectedReach
