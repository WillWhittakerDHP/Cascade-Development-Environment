import CascadeMemory.Withdrawal.Exclusion
import Mathlib.Data.Set.Finite.Lattice

/-!
# Premises as an information system

Premises that each hold somewhere in the background form an information system in Scott's sense: a finite set is
consistent when some situation satisfies it, and entails the premises that hold wherever it does
(`InformationSystem.ofPremises`).  That every set of premises with consistent finite parts is satisfied somewhere is
compactness of the exclusion of every situation (`satisfiable_of_finite_iff_compact`), and it can fail
(`Limits.finite_parts_satisfiable`).  For the exclusion of `X` alone, take as background the situations answering in `X`
and as tokens the premises true at one of them: its exclusions have finite witnesses exactly when every element of that
information system is satisfied by one of these situations (`compact_iff_elements_satisfiable`).
-/

set_option autoImplicit false

namespace Cascade.Support.Catalogues

open Withdrawal

/-- An information system: finite consistent sets of tokens and what they entail. -/
structure InformationSystem (P : Type) where
  Con : Set P → Prop
  Entails : Set P → P → Prop
  finite {u : Set P} : Con u → u.Finite
  mono {u v : Set P} : Con v → u ⊆ v → Con u
  single (p : P) : Con {p}
  insert_entailed {u : Set P} {p : P} : Con u → Entails u p → Con (insert p u)
  refl {u : Set P} {p : P} : Con u → p ∈ u → Entails u p
  trans {u v : Set P} {p : P} : Con u → (∀ r ∈ v, Entails u r) → Entails v p → Entails u p

variable {M A P : Type} {base : Set M} {prem : P → M → Prop}

/-- An element: a set of tokens whose finite parts are consistent and which contains all that they entail. -/
def InformationSystem.IsElement (J : InformationSystem P) (x : Set P) : Prop :=
  ∀ u ⊆ x, u.Finite → J.Con u ∧ ∀ p, J.Entails u p → p ∈ x

/-- The information system of premises that each hold in some situation of the background. -/
def InformationSystem.ofPremises (h : ∀ p, ∃ m ∈ base, prem p m) : InformationSystem P where
  Con u := u.Finite ∧ (fam base prem u).Nonempty
  Entails u p := ∀ m ∈ fam base prem u, prem p m
  finite h := h.1
  mono h huv := ⟨h.1.subset huv, h.2.mono (fam_anti huv)⟩
  single p := ⟨Set.finite_singleton p, (h p).imp fun _ hm => ⟨hm.1, fun _ hr => hr ▸ hm.2⟩⟩
  insert_entailed := fun ⟨hf, m, hm⟩ he => ⟨hf.insert _, m, hm.1, Set.forall_mem_insert.2 ⟨he m hm, hm.2⟩⟩
  refl _ hp _ hm := hm.2 _ hp
  trans _ hv he m hm := he m ⟨hm.1, fun r hr => hv r hr m hm⟩

theorem satisfiable_of_finite_iff_compact (q : M → A) :
    (∀ S : Set P, (∀ u ⊆ S, u.Finite → (fam base prem u).Nonempty) → (fam base prem S).Nonempty) ↔
      Compact (Excluding base prem q Set.univ) := by
  refine forall_congr' fun S => ?_
  simp only [Excluding, Set.mem_ofPred_eq, excludes_univ_iff, ← Set.not_nonempty_iff_eq_empty]
  rw [← not_imp_not]
  push Not
  rfl

theorem compact_iff_elements_satisfiable {q : M → A} {X : Set A} :
    let K := {m | m ∈ base ∧ q m ∈ X}
    Compact (Excluding base prem q X) ↔ ∀ x, (InformationSystem.ofPremises (base := K)
      (prem := fun p : {p // ∃ m ∈ K, prem p m} => prem p) Subtype.property).IsElement x →
        ∃ m ∈ K, ∀ p ∈ x, prem p m := by
  intro K
  constructor
  · intro h x hx
    by_contra! hn
    obtain ⟨F, hFx, hF, he⟩ := h (Subtype.val '' x) fun m hm hX => by
      obtain ⟨p, hp, hq⟩ := hn m ⟨hm.1, hX⟩
      exact hq (hm.2 p ⟨p, hp, rfl⟩)
    obtain ⟨u, hu, rfl⟩ := Set.subset_image_iff.1 hFx
    obtain ⟨m, hm, hp⟩ := (hx u hu (hF.of_finite_image Subtype.val_injective.injOn)).1.2
    exact he m ⟨hm.1, Set.forall_mem_image.2 hp⟩ hm.2
  · intro h S hS
    by_contra! hn
    have sat : ∀ F ⊆ S, F.Finite → ∃ m ∈ K, ∀ p ∈ F, prem p m := fun F hF hf => by
      by_contra! hc
      exact hn F hF hf fun m hm hX => let ⟨p, hp, hq⟩ := hc m ⟨hm.1, hX⟩; hq (hm.2 p hp)
    obtain ⟨m, hm, hp⟩ := h {p | ∃ F ⊆ S, F.Finite ∧ ∀ m ∈ K, (∀ r ∈ F, prem r m) → prem p m} fun u hu hf => by
      replace hu : ∀ p ∈ u, ∃ F ⊆ S, F.Finite ∧ ∀ m ∈ K, (∀ r ∈ F, prem r m) → prem p m :=
        fun p hp => hu hp
      choose! F hFS hF hFp using hu
      have key := sat (⋃ p ∈ u, F p) (Set.iUnion₂_subset fun p hp => hFS p hp) (hf.biUnion fun p hp => hF p hp)
      have all : ∀ m ∈ K, (∀ r ∈ ⋃ p ∈ u, F p, prem r m) → ∀ p ∈ u, prem p m := fun m hm h p hp =>
        hFp p hp m hm fun r hr => h r (Set.mem_biUnion hp hr)
      exact ⟨⟨hf, key.imp fun m hm => ⟨hm.1, all m hm.1 hm.2⟩⟩, fun p he =>
        ⟨_, Set.iUnion₂_subset fun p hp => hFS p hp, hf.biUnion fun p hp => hF p hp, fun m hm h =>
          he m ⟨hm, all m hm h⟩⟩⟩
    exact hS m ⟨hm.1, fun p hpS => hp ⟨p, by simpa using sat {p} (by simpa using hpS) (Set.finite_singleton p)⟩
      ⟨{p}, by simpa using hpS, Set.finite_singleton p, fun m _ h => h p rfl⟩⟩ hm.2

theorem Limits.finite_parts_satisfiable :
    (∀ u : Set ℕ, u.Finite → (fam Set.univ Infinite.prem u).Nonempty) ∧ fam Set.univ Infinite.prem Set.univ = ∅ :=
  ⟨fun _ hu => hu.bddAbove.imp fun _ hm => ⟨trivial, fun _ hp => hm hp⟩,
    excludes_univ_iff.1 Infinite.catalogue_excludes⟩

end Cascade.Support.Catalogues
