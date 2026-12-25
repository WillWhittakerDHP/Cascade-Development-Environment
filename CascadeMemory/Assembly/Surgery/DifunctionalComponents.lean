import CascadeMemory.Assembly.Surgery.DifunctionalReplacement
import CascadeMemory.Inquiry.EvidenceRestriction.StableDescent
import CascadeMemory.Observation.Views.Components

/-!
# Difunctional compatibilities and the components of their graphs

An inside and an outside value lie in one component of the bipartite graph of `K` iff the least difunctional relation
containing `K` relates them, so `K` is difunctional iff each component is complete bipartite.  For a family read as
inside and outside parts, some compatible interface amalgamates iff the relation of parts that occur together is
difunctional, and every amalgamating interface tells members apart exactly as the components do.  In particular a
family of pairs that contains three corners of a rectangle and not the fourth has none (`not_amalg_of_corner`).
Determining the component alone is weaker: `Cascade.Observation.Views.ell_no_amalgamating_interface`.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery.DifunctionalComponents

open Cascade.Assembly DifunctionalReplacement Inquiry.EvidenceRestriction
open Observation.Views.CommonInformation (K)

variable {X Y : Type}

theorem comp_iff_closure (R : X → Y → Prop) (x : X) (y : Y) :
    StableDescent.Comp R (.inl x) (.inr y) ↔ Closure R x y := by
  constructor
  · intro h
    obtain ⟨I, ι, κ, e⟩ := (eqRep_iff_difunctional _).2 (closure_difunctional R)
    exact (e x y).2 ((StableDescent.comp_invariant (fun a => ι x = Sum.elim ι κ a)
      (fun a b hab => by simp [(e a b).1 (.base hab)]) h).1 rfl)
  · exact closure_least (D := fun x y => StableDescent.Comp R (.inl x) (.inr y))
      (fun _ _ _ _ h₁ h₂ h₃ => (h₁.trans h₂.symm).trans h₃) fun _ _ => StableDescent.comp_edge

theorem difunctional_iff_comp (R : X → Y → Prop) :
    Difunctional R ↔ ∀ x y, StableDescent.Comp R (.inl x) (.inr y) → R x y := by
  simp only [comp_iff_closure]
  exact ⟨fun h _ _ => closure_least h fun _ _ => id, fun h _ _ _ _ h₁ h₂ h₃ =>
    h _ _ (.step (.base h₁) (.base h₂) (.base h₃))⟩

variable {M : Type} {Γ : Set M}

theorem exists_amalg_iff_difunctional (ins : M → X) (out : M → Y) :
    (∃ (I : Type) (S : PreSurgery Γ X Y I), S.ins = ins ∧ S.out = out ∧ Amalg S) ↔
      Difunctional fun x y => ∃ m ∈ Γ, ins m = x ∧ out m = y := by
  constructor
  · rintro ⟨I, S, rfl, rfl, hA⟩ _ _ _ _ ⟨m, hm, rfl, rfl⟩ ⟨n, hn, rfl, e⟩ ⟨k, hk, e', rfl⟩
    exact hA m hm k hk (by rw [S.compat m hm, ← e, ← S.compat n hn, ← e', S.compat k hk])
  · intro h
    obtain ⟨I, ι, κ, e⟩ := (eqRep_iff_difunctional _).2 h
    exact ⟨I, ⟨ins, out, ι, κ, fun m hm => (e _ _).1 ⟨m, hm, rfl, rfl⟩⟩, rfl, rfl,
      fun _ _ _ _ he => (e _ _).2 he⟩

theorem not_amalg_of_corner {I : Type} {Γ : Set (X × Y)} {x x' : X} {y y' : Y} (h1 : (x, y) ∈ Γ) (h2 : (x', y) ∈ Γ)
    (h3 : (x', y') ∈ Γ) (hn : (x, y') ∉ Γ) (S : PreSurgery Γ X Y I) (hi : S.ins = Prod.fst) (ho : S.out = Prod.snd) :
    ¬ Amalg S := fun hA => hn <| by
  obtain ⟨⟨_, _⟩, h, rfl, rfl⟩ := (exists_amalg_iff_difunctional Prod.fst Prod.snd).1 ⟨I, S, hi, ho, hA⟩
    x x' y y' ⟨_, h1, rfl, rfl⟩ ⟨_, h2, rfl, rfl⟩ ⟨_, h3, rfl, rfl⟩
  exact h

theorem val_eq_iff_component {I : Type} (S : PreSurgery Γ X Y I) (hA : Amalg S) (m m' : Γ) :
    val S m = val S m' ↔
      K (fun c : Γ => S.ins c) (fun c : Γ => S.out c) m = K (fun c : Γ => S.ins c) (fun c : Γ => S.out c) m' :=
  ⟨fun e => (Observation.Views.CommonInformation.zigzag_iff_determines_K S).1
      (Observation.Filtering.Counterexamples.amalg_zigzag S hA) e,
    fun e => Observation.Views.CommonInformation.interface_determined_by_K _ _ (fun c : Γ => S.ι (S.ins c))
      ⟨S.ι, S.κ, fun c => ⟨rfl, S.compat c c.2⟩⟩ e⟩

end Cascade.Assembly.Surgery.DifunctionalComponents
