import Mathlib

/-!
# The drive map of a loop whose constitutive law is a relation

The members' laws together are a relation `L` between the error `e` and the response `s`; they are joined to the drive
`u` by `e = u - H s`.  The balances at `u` are the fibre over `u` of the drive map `(e, s) ↦ e + H s` on `L`
(`balanceEquiv`), so a balance at every drive, at most one, and exactly one are its surjectivity, injectivity and
bijectivity (`balance_all_iff`), for an arbitrary `L`.  For linear laws these compare the subspace `L` with the states
that the joining admits at zero drive (`linear_balance_all_iff`).
-/

set_option autoImplicit false

open Function

namespace Cascade.Feedback.ResponseWarrants

section General
variable {V S : Type*} [AddGroup V] (L : Set (V × S)) (H : S → V)

/-- The drive at which a state satisfying the members' laws is a balance. -/
def driveMap (x : L) : V := x.1.1 + H x.1.2

/-- A balance `s` at drive `u` is the state `(u - H s, s)` of the members. -/
def balanceEquiv (u : V) : {s // (u - H s, s) ∈ L} ≃ {x : L // driveMap L H x = u} where
  toFun s := ⟨⟨_, s.2⟩, sub_add_cancel _ _⟩
  invFun x := ⟨x.1.1.2, by obtain ⟨x, rfl⟩ := x; simp [driveMap]⟩
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨⟨⟨e, s⟩, h⟩, rfl⟩ := x
    simp [driveMap]

theorem balance_all_iff :
    ((∀ u, ∃ s, (u - H s, s) ∈ L) ↔ Surjective (driveMap L H)) ∧
      ((∀ u, {s | (u - H s, s) ∈ L}.Subsingleton) ↔ Injective (driveMap L H)) ∧
      ((∀ u, ∃! s, (u - H s, s) ∈ L) ↔ Bijective (driveMap L H)) := by
  refine ⟨forall_congr' fun u => ?_, ?_, ?_⟩
  · simpa only [nonempty_subtype] using (balanceEquiv L H u).nonempty_congr
  · refine ⟨fun h x y e => ?_, fun h u s hs s' hs' => ?_⟩
    · have := (Set.subsingleton_coe _).2 (h (driveMap L H y))
      exact congrArg Subtype.val ((balanceEquiv L H _).symm.injective (this.elim (_ : {s // _}) _) :
        (⟨x, e⟩ : {x // driveMap L H x = driveMap L H y}) = ⟨y, rfl⟩)
    · exact congrArg (·.1.2) (@h ⟨_, hs⟩ ⟨_, hs'⟩ (by simp [driveMap]))
  · rw [bijective_iff_existsUnique]
    exact forall_congr' fun u => (balanceEquiv L H u).existsUnique_subtype_congr

end General

theorem linear_balance_all_iff {K V S : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]
    (L : Submodule K (V × S)) (H : S →ₗ[K] V) :
    let N := LinearMap.ker (LinearMap.fst K V S + H ∘ₗ LinearMap.snd K V S)
    ((∀ u, ∃ s, (u - H s, s) ∈ L) ↔ Codisjoint L N) ∧
      ((∀ u, {s | (u - H s, s) ∈ L}.Subsingleton) ↔ Disjoint L N) ∧
      ((∀ u, ∃! s, (u - H s, s) ∈ L) ↔ IsCompl L N) := by
  intro N
  obtain ⟨h₁, h₂, h₃⟩ := balance_all_iff (L : Set (V × S)) H
  let w := LinearMap.fst K V S + H ∘ₗ LinearMap.snd K V S
  have hd : driveMap (L : Set (V × S)) H = w.domRestrict L := rfl
  have hs : Surjective (w.domRestrict L) ↔ Codisjoint L N := by
    have hw : Surjective w := fun v => ⟨(v, 0), by simp [w]⟩
    rw [← LinearMap.range_eq_top, LinearMap.range_domRestrict, codisjoint_iff, ← Submodule.comap_map_eq,
      ← (Submodule.comap_injective_of_surjective hw).eq_iff, Submodule.comap_top]
  have hi : Injective (w.domRestrict L) ↔ Disjoint L N := by
    rw [LinearMap.injective_domRestrict_iff, disjoint_iff, inf_comm]
  exact ⟨h₁.trans hs, h₂.trans hi, h₃.trans ((and_congr hi hs).trans isCompl_iff.symm)⟩

end Cascade.Feedback.ResponseWarrants
