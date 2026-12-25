import Cascade.Observation
import CascadeMemory.Assembly.FieldLocality.LocalAmalgamation

/-!
# What passes through the interface when amalgamation is only local

Under local amalgamation, an inside evidence matters to every outside evidence only through the pairs of interface
value and answer it leaves (`fields_eq_iff_interface_answers`).  Equality of these sets of pairs is equality of hitting
profiles on the tests `{x | ι x = v ∧ q x = a}`, the pieces into which the answers of `q` cut the interface fibres:
`(v, a)` is in the set of `i` iff an occurring inside part passing `i` lies in the test of `v` and `a`.  For a single
outside evidence `o`, `LocalAmalgamation.fieldEqQ_class_iff_localAmalg` writes the field as the union, over the
interface values `v` that `o` leaves possible, of the slices `{a | (v, a) is in the set of i}`.

An inside target is a function of the interface value (`Observation.Filtering.Counterexamples.IfaceFactor`, which is
`Resolves Γ (val S) (q ∘ S.ins)` unfolded) exactly when the outside part determines it and it amalgamates locally for
the trivial inside evidence (`resolves_val_iff`).  By `fieldEqQ_class_iff_localAmalg` the second condition is the field
equation of the target for the trivial inside evidence and every outside evidence, so for a target that the outside
part determines, descent to the interface and that field equation coincide.

`iface_of_out_ident` gives the realized interface values from the outside identification alone, as
`CutImage.iface_of_ins_ident` does from the inside one.
-/

set_option autoImplicit false

namespace Cascade.Assembly.FieldLocality.InterfaceSummary
open Cascade.Assembly Cascade.Family Cascade.Answer Cascade.Observation Cascade.Assembly.LocalAmalgamation

variable {M X Y I A : Type} {Γ : Set M}

theorem iface_of_out_ident (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (ho : S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y}) :
    S.ι '' (S.ins '' Γ) = {v | (∃ x ∈ Γ₁, S.ι x = v) ∧ ∃ y ∈ Γ₂, S.κ y = v} := by
  have h : S.ι '' (S.ins '' Γ) = S.κ '' (S.out '' Γ) := by
    rw [Set.image_image, Set.image_image]; exact Set.image_congr S.compat
  rw [h, ho]
  ext v
  constructor
  · rintro ⟨y, ⟨hy, x, hx, e⟩, rfl⟩; exact ⟨⟨x, hx, e⟩, y, hy, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, y, hy, rfl⟩; exact ⟨y, ⟨hy, x, hx, e⟩, rfl⟩

theorem fields_eq_iff_interface_answers (S : PreSurgery Γ X Y I) (q : X → A) {𝓘 : Set (X → Prop)}
    (hL : LocalAmalg S q 𝓘) {i i' : X → Prop} (hi : i ∈ 𝓘) (hi' : i' ∈ 𝓘) :
    (∀ o : Y → Prop, Field (restrict Γ fun m => i (S.ins m) ∧ o (S.out m)) (q ∘ S.ins) =
        Field (restrict Γ fun m => i' (S.ins m) ∧ o (S.out m)) (q ∘ S.ins)) ↔
      Field (restrict Γ (i ∘ S.ins)) (fun m => (val S m, q (S.ins m))) =
        Field (restrict Γ (i' ∘ S.ins)) (fun m => (val S m, q (S.ins m))) := by
  have fwd {j j' : X → Prop} (h : ∀ o : Y → Prop,
      Field (restrict Γ fun m => j (S.ins m) ∧ o (S.out m)) (q ∘ S.ins) ⊆
        Field (restrict Γ fun m => j' (S.ins m) ∧ o (S.out m)) (q ∘ S.ins)) :
      Field (restrict Γ (j ∘ S.ins)) (fun m => (val S m, q (S.ins m))) ⊆
        Field (restrict Γ (j' ∘ S.ins)) (fun m => (val S m, q (S.ins m))) := by
    rintro _ ⟨m, ⟨hm, hj⟩, rfl⟩
    obtain ⟨n, ⟨hn, hj', ho⟩, e⟩ := h (· = S.out m) ⟨m, ⟨hm, hj, rfl⟩, rfl⟩
    exact ⟨n, ⟨hn, hj'⟩, Prod.ext ((S.compat n hn).trans ((congrArg S.κ ho).trans (S.compat m hm).symm)) e⟩
  have bwd {j j' : X → Prop} (hj' : j' ∈ 𝓘)
      (h : Field (restrict Γ (j ∘ S.ins)) (fun m => (val S m, q (S.ins m))) ⊆
        Field (restrict Γ (j' ∘ S.ins)) (fun m => (val S m, q (S.ins m)))) (o : Y → Prop) :
      Field (restrict Γ fun m => j (S.ins m) ∧ o (S.out m)) (q ∘ S.ins) ⊆
        Field (restrict Γ fun m => j' (S.ins m) ∧ o (S.out m)) (q ∘ S.ins) := by
    rintro _ ⟨m, ⟨hm, hj, ho⟩, rfl⟩
    obtain ⟨n, ⟨hn, hnj⟩, e⟩ := h ⟨m, ⟨hm, hj⟩, rfl⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨k, hk, eo, hkj, eq⟩ := hL n hn m hm (e₁.trans (S.compat m hm)) j' hj' hnj
    exact ⟨k, ⟨hk, hkj, eo ▸ ho⟩, eq.trans e₂⟩
  exact ⟨fun h => (fwd fun o => (h o).subset).antisymm (fwd fun o => (h o).superset),
    fun h o => (bwd hi' h.subset o).antisymm (bwd hi h.superset o)⟩

theorem resolves_val_iff (S : PreSurgery Γ X Y I) (q : X → A) :
    Resolves Γ (val S) (q ∘ S.ins) ↔ Resolves Γ S.out (q ∘ S.ins) ∧ LocalAmalg S q {fun _ => True} := by
  constructor
  · refine fun h => ⟨fun m hm n hn e => h m hm n hn ?_, ?_⟩
    · exact (S.compat m hm).trans ((congrArg S.κ e).trans (S.compat n hn).symm)
    · rintro m hm n hn e _ rfl -
      exact ⟨n, hn, rfl, trivial, h n hn m hm ((S.compat n hn).trans e.symm)⟩
  · rintro ⟨h, hL⟩ m hm n hn e
    obtain ⟨k, hk, eo, -, eq⟩ := hL m hm n hn (e.trans (S.compat n hn)) _ rfl trivial
    exact eq.symm.trans (h k hk n hn eo)

end Cascade.Assembly.FieldLocality.InterfaceSummary
