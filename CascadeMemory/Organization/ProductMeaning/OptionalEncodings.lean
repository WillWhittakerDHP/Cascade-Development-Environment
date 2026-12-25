import CascadeMemory.Organization.ProductMeaning.OptionalComponents

/-!
# Entrywise encodings of the optional product

With two nonempty components, no entrywise encoding that distinguishes absence from every present value makes the
optional product `Opt` a product (`not_product_of_distinguishes`): a product is closed under recombination, so it also
contains the encoding of the all-absent tuple.  When there is at least one component and every component is empty,
`OptR` and Harel's product are both empty, whatever the flags (`optR_iff_hprod_of_empty`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ProductMeaning.OptionalComponents
variable {α : Type}

theorem opt0_ofFn_iff {n : ℕ} (Ms : Fin n → α → Prop) (os : Fin n → Option α) :
    Opt0 (List.ofFn Ms) (List.ofFn os) ↔ ∀ i w, os i = some w → Ms i w := by
  simp only [Opt0, List.forall₂_iff_get, List.length_ofFn, List.get_ofFn, OptEntry, true_and]
  exact ⟨fun h i => h i i.2 i.2, fun h i hi _ => h ⟨i, hi⟩⟩

theorem not_product_of_distinguishes {n : ℕ} {β : Fin n → Type} {Ms : Fin n → α → Prop} {e : ∀ i, Option α → β i}
    (he : ∀ i w, Ms i w → e i (some w) ≠ e i none) {i j : Fin n} (hij : i ≠ j) (hi : ∃ w, Ms i w) (hj : ∃ w, Ms j w) :
    ¬ ∃ N : ∀ k, β k → Prop, ∀ v : ∀ k, β k,
      (∀ k, N k (v k)) ↔ ∃ os, Opt (List.ofFn Ms) (List.ofFn os) ∧ v = fun k => e k (os k) := by
  rintro ⟨N, h⟩
  have alone : ∀ i, (∃ w, Ms i w) → ∀ k ≠ i, N k (e k none) := by
    rintro i ⟨w, hw⟩ k hk
    have := (h _).2 ⟨Function.update (fun _ => none) i (some w), ⟨(opt0_ofFn_iff _ _).2 fun k u hu => ?_, w, ?_⟩, rfl⟩ k
    · simpa [hk] using this
    · by_cases e : k = i
      · subst e; simp at hu; exact hu ▸ hw
      · simp [e] at hu
    · exact List.mem_ofFn.2 ⟨i, by simp⟩
  obtain ⟨os, ⟨h0, w, hw⟩, e'⟩ := (h fun k => e k none).1 fun k => by
    by_cases hk : k = i
    · exact alone j hj k (hk ▸ hij)
    · exact alone i hi k hk
  obtain ⟨k, hk⟩ := List.mem_ofFn.1 hw
  exact he k w ((opt0_ofFn_iff _ _).1 h0 k w hk) (by simpa [hk] using (congrFun e' k).symm)

theorem optR_iff_hprod_of_empty {Cs : List ((α → Prop) × Bool)} (hne : Cs ≠ []) (h : ∀ C ∈ Cs, ∀ w, ¬ C.1 w)
    (os : List (Option α)) : OptR Cs os ↔ ∃ vs, os = vs.map some ∧ HProd (Cs.map Prod.fst) vs := by
  constructor
  · rintro ⟨h0, w, hw⟩
    obtain ⟨C, hC, hR⟩ := Form.Pres.forall₂_right h0 _ hw
    exact absurd (hR.2 w rfl) (h C hC w)
  · rintro ⟨vs, -, hv⟩
    obtain ⟨C, Cs', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨w, hw⟩ := (hprod_nonempty_iff _).1 ⟨vs, hv⟩ C.1 (by simp)
    exact absurd hw (h C (by simp) w)

end Cascade.Organization.ProductMeaning.OptionalComponents
