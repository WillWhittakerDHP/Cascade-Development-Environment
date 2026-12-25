import CascadeMemory.Withdrawal.Partners.Equivalence
import CascadeMemory.Inquiry.Schema.Residual
import CascadeMemory.FutureTests.Calculus.Saturation

/-!
# Functional and total left sides

For functional left sides (graphs of maps `f : U → T`) on a nonempty reading type the necessity half of
`profileEq_imp_iff_subset_unionClosure` fails.  The exact criterion (`profileEq_imp_iff_sat_functional`) is that every
member of `𝒮'` is a union of cells of the partition of `T` by membership in the members of `𝒮`
(`Cascade.FutureTests.Calculus.Saturated`), which is weaker than being a union of members of `𝒮`
(`sat_of_mem_unionClosure`), and strictly so (`functional_needs_less`).  Total left sides always agree on `univ`
(`total_univ_free`); their criterion is in `Withdrawal/Partners/TotalSides.lean`.

`Saturated` differs from the saturation of an interface triple (`Cascade.Relational.RightSat`,
`Cascade.Relational.LeftSat`), which asks that a relation be closed under equality of interface values.
-/

namespace Cascade.Withdrawal.Partners.Limits

open Set Partners
open Inquiry.Schema.Bridge.Residual (graph)
open FutureTests.Calculus (Saturated)

variable {U T V : Type*}

/-! The graph of a map `f`, as a left side, is `Cascade.Inquiry.Schema.Bridge.Residual.graph f`:
`fun u t => f u = t`. -/

theorem hits_graph (f : U → T) (u : U) (S : Set T) : Hits (graph f) u S ↔ f u ∈ S :=
  ⟨fun ⟨_, h, ht⟩ => h ▸ ht, fun h => ⟨f u, rfl, h⟩⟩

theorem profileEq_imp_iff_sat_functional [Nonempty U] (𝒮 𝒮' : Set (Set T)) :
    (∀ f f' : U → T, ProfileEq 𝒮 (graph f) (graph f') → ProfileEq 𝒮' (graph f) (graph f')) ↔
      ∀ S' ∈ 𝒮', Saturated 𝒮 S' := by
  constructor
  · intro h S' hS' t t' htt' ht
    obtain ⟨u0⟩ := ‹Nonempty U›
    have := h (fun _ => t) (fun _ => t') (fun u S hS =>
      (hits_graph (fun _ => t) u S).trans ((htt' S hS).trans (hits_graph (fun _ => t') u S).symm)) u0 S' hS'
    exact (hits_graph _ u0 S').1 (this.1 ((hits_graph _ u0 S').2 ht))
  · intro h f f' hp u S' hS'
    have e : ∀ S ∈ 𝒮, f u ∈ S ↔ f' u ∈ S := fun S hS =>
      (hits_graph f u S).symm.trans ((hp u S hS).trans (hits_graph f' u S))
    exact (hits_graph f u S').trans
      (Iff.trans ⟨h S' hS' _ _ e, h S' hS' _ _ fun S hS => (e S hS).symm⟩ (hits_graph f' u S').symm)

theorem sat_of_mem_unionClosure {𝒮 : Set (Set T)} {S' : Set T} (h : S' ∈ UnionClosure 𝒮) :
    Saturated 𝒮 S' := by
  obtain ⟨F, hF, rfl⟩ := h
  exact fun t t' htt' ⟨A, hA, ht⟩ => ⟨A, hA, (htt' A (hF hA)).1 ht⟩

theorem functional_needs_less :
    (∀ f f' : Unit → Bool, ProfileEq {{true}} (graph f) (graph f') →
        ProfileEq {{false}} (graph f) (graph f')) ∧
      ({false} : Set Bool) ∉ UnionClosure {{true}} ∧
      ¬ (∀ L L' : Unit → Bool → Prop, ProfileEq {{true}} L L' → ProfileEq {{false}} L L') := by
  refine ⟨(profileEq_imp_iff_sat_functional _ _).2 ?_, ?_, ?_⟩
  · rintro S' rfl t t' h
    have := h {true} rfl
    cases t <;> cases t' <;> simp_all
  · rintro ⟨F, hF, hU⟩
    have : false ∈ ⋃₀ F := hU ▸ rfl
    obtain ⟨A, hA, hfA⟩ := this
    have := hF hA
    rw [mem_singleton_iff] at this
    subst this
    simp at hfA
  · intro h
    have := h (fun _ t => t = false) (fun _ _ => False) (by
      rintro u S rfl
      simp [FutureTests.Calculus.Hit]) () {false} rfl
    simp [FutureTests.Calculus.Hit] at this

theorem total_univ_free (𝒮 : Set (Set T)) (L L' : U → T → Prop)
    (hL : ∀ u, ∃ t, L u t) (hL' : ∀ u, ∃ t, L' u t) (hp : ProfileEq 𝒮 L L') :
    ProfileEq (insert univ 𝒮) L L' := by
  intro u S hS
  rcases hS with rfl | hS
  · obtain ⟨t, ht⟩ := hL u
    obtain ⟨t', ht'⟩ := hL' u
    exact ⟨fun _ => ⟨t', ht', trivial⟩, fun _ => ⟨t, ht, trivial⟩⟩
  · exact hp u S hS

end Cascade.Withdrawal.Partners.Limits
