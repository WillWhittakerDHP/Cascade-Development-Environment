import Cascade.Language.Horn
import CascadeMemory.Representatives.Verdicts.Instances.DisjointUnion
import CascadeMemory.Standin.Representatives.WitnessFamilies

/-!
# Singleton witness families and members of every witness family

A single member is a witness family iff it decides the class (`witness_singleton_iff`).  For the interpretations
satisfying a set of clauses that are Horn along the opposite of an orientation, the greatest member along the
orientation is a witness family for the oriented formulas, and stays one after any oriented evidence that is possible
(`dualHorn_witness_inter`).

Every witness family for `Qs` contains a member satisfying `p` iff some question of `Qs` is possible in the family and
implies `p` there (`forall_witness_iff`).
-/

set_option autoImplicit false

namespace Cascade.Standin.Representatives.WitnessFamilies

open Cascade.Representatives (Decides member_decides_inter)
open Cascade.Representatives.Instances.DisjointUnion (sentSat)
open Cascade.Language

variable {M Q : Type*} {sat : M → Q → Prop} {Qs : Set Q} {G : Set M}

theorem witness_singleton_iff {t : M} : Witness sat Qs G {t} ↔ t ∈ G ∧ Decides sat G Qs (sat t) := by
  simp only [Witness, Set.singleton_subset_iff]
  exact and_congr_right fun _ => forall₂_congr fun q _ => by simp [Representatives.Poss, iff_comm]

theorem forall_witness_iff (p : M → Prop) :
    (∀ W, Witness sat Qs G W → ∃ x ∈ W, p x) ↔ ∃ q ∈ Qs, Representatives.Poss sat G q ∧ ∀ x ∈ G, sat x q → p x := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨x, hx, hp⟩ := h {x ∈ G | ¬ p x} ((witness_iff (Set.sep_subset _ _)).2 fun q hq hG => by
      obtain ⟨x, hx, hs, hp⟩ := hc q hq hG
      exact ⟨x, ⟨hx, hp⟩, hs⟩)
    exact hx.2 hp
  · rintro ⟨q, hq, hG, h⟩ W hW
    obtain ⟨x, hx, hs⟩ := (hW.2 q hq).2 hG
    exact ⟨x, hx, h x (hW.1 hx) hs⟩

theorem dualHorn_witness_inter {σ : Signature} {E : Type} {base : Interp σ E} {lo up : σ.rel → List E → Prop}
    {Cs : Set (Clause σ E)} {pol : σ.rel → Bool} (hH : ∀ c ∈ Cs, c.Horn fun r => !pol r) {e : Formula σ}
    (he : e.Oriented pol) (hp : Representatives.Poss sentSat (Clause.family base lo up Cs) e) :
    Witness sentSat {φ | φ.Oriented pol}
      (Clause.family base lo up Cs ∩ {J | sentSat J e})
      {Clause.meet base (fun r => !pol r) (Clause.family base lo up Cs)} :=
  have hne := hp.imp fun _ h => h.1
  witness_singleton_iff.2 (member_decides_inter (Clause.meet_mem hH hne)
    (fun _ hφ => Clause.dualHorn_exists_iff hH hne hφ _) he hp)

end Cascade.Standin.Representatives.WitnessFamilies
