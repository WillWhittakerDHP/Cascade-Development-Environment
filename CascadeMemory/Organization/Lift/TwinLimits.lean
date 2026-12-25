import CascadeMemory.Organization.Lift.Visibility

/-!
# Which readings of a pair of wholes survive twins

Twins are added by a surjective map of participants along which membership and the member relation are pulled back.
Coverage of the second whole survives twins, as coverage of the first does
(`Cascade.Organization.Lift.TwinInvariance.cov_pullback_iff` at the converse relation), but two structures with
homomorphisms both ways can differ on it. Exactly one target, being a bijection and having at most one member do not
survive twins. Extensionality, that distinct wholes have distinct contents, survives twins of participants and is lost
as soon as a whole is duplicated.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.TwinInvariance
open _root_.Organization.Lift _root_.Organization.Incidence Visibility Visibility.Examples Function

theorem covR_not_hom_invariant : ∃ S T : IncRel (Fin 3) (Fin 2),
    (∃ f : Hom S T, f.fw = id) ∧ (∃ g : Hom T S, g.fw = id) ∧
      CovR S.R (S.contents 1) (S.contents 0) ∧ ¬ CovR T.R (T.contents 1) (T.contents 0) :=
  ⟨⟨inc2, conv WeakWholes.small.R⟩, ⟨inc3, conv WeakWholes.big.R⟩,
    ⟨⟨id, id, WeakWholes.toBig.inc, fun p q => WeakWholes.toBig.rel q p⟩, rfl⟩,
    ⟨⟨fold, id, WeakWholes.toSmall.inc, fun p q => WeakWholes.toSmall.rel q p⟩, rfl⟩,
    WeakWholes.small_cov, WeakWholes.big_not_cov⟩

theorem func_not_twin_invariant :
    let g : Bool → Unit := fun _ => ()
    let R : Unit → Unit → Prop := fun _ _ => True
    let U : Set Unit := Set.univ
    Surjective g ∧ RelBij R U U ∧ U.Subsingleton ∧
      ¬ Func (fun x y => R (g x) (g y)) (g ⁻¹' U) (g ⁻¹' U) ∧ ¬ (g ⁻¹' U).Subsingleton := by
  refine ⟨fun _ => ⟨true, rfl⟩, ⟨?_, ?_⟩, fun _ _ _ _ => rfl, fun h => ?_, fun h => ?_⟩
  · exact fun _ _ => ⟨(), trivial, trivial, fun _ _ _ => rfl⟩
  · exact fun _ _ => ⟨(), trivial, trivial, fun _ _ _ => rfl⟩
  · obtain ⟨b, -, -, h⟩ := h true trivial
    exact absurd ((h true trivial trivial).trans (h false trivial trivial).symm) (by decide)
  · exact absurd (h (x := true) trivial (y := false) trivial) (by decide)

variable {M M' W W' : Type} {I : M → W → Prop}

theorem extensional_twin_iff {g : M' → M} (hg : Surjective g) :
    Extensional (fun m w => I (g m) w) ↔ Extensional I :=
  Injective.of_comp_iff hg.preimage_injective (fib I)

theorem extensional_duplicate_iff {d : W' → W} (hd : Surjective d) :
    Extensional (fun m w => I m (d w)) ↔ Extensional I ∧ Injective d :=
  ⟨fun h => ⟨Injective.of_comp_right (f := fib I) h hd, Injective.of_comp (f := fib I) h⟩, fun h => h.1.comp h.2⟩

end Cascade.Organization.Lift.TwinInvariance
