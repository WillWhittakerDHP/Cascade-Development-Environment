import CascadeMemory.Dynamics.FiniteIterates
import Organization.Supplier

/-!
# Descendants and organization queries on cyclic presentations

A fuelled search over `n` blobs finds nothing more after `n` rounds.  So the computed descendant list is the transitive
closure of containment on every presentation, cyclic or not (`mem_desc`), the decider of every organization decides its
supplier (`Cascade.FinHigraph.Descendants.decider_decides`), and a verdict of the search stage is the semantic verdict
(`runPolar_sound`).  So `Cascade.FinHigraph.mem_desc_iff` and `Cascade.Org.decider_decides` hold without their
acyclicity hypothesis.
-/

set_option autoImplicit false

namespace Cascade.FinHigraph.Descendants
open Cascade.Reference Cascade.Dynamics.FiniteIterates

theorem fuel_of_card_le {V : Type*} [Fintype V] {f : ℕ → V → Prop} {base : V → Prop} {r : V → V → Prop}
    (h0 : ∀ x, ¬ f 0 x) (hs : ∀ k x, f (k + 1) x ↔ base x ∨ ∃ y, r x y ∧ f k y) {k m : ℕ} {x : V}
    (h : f k x) (hm : Fintype.card V ≤ m) : f m x := by
  classical
  let F (S : Finset V) : Finset V := Finset.univ.filter fun x => base x ∨ ∃ y, r x y ∧ y ∈ S
  have hF : Monotone F := fun S T h x => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.imp_right fun ⟨y, hy, hS⟩ => ⟨y, hy, h hS⟩
  have hf n x : f n x ↔ x ∈ F^[n] ∅ := by
    induction n generalizing x with
    | zero => simp [h0]
    | succ n ih => simp [Function.iterate_succ_apply', F, hs, ih]
  have mono : Monotone fun n => F^[n] ∅ := hF.monotone_iterate_of_le_map (Finset.empty_subset _)
  rw [hf] at h ⊢
  rw [iterate_eq_of_card_le mono hm, ← iterate_eq_of_card_le mono (le_max_right k _)]
  exact mono (le_max_left _ _) h

variable {n : ℕ} (H : FinHigraph n)

theorem mem_desc {x y : Fin n} : y ∈ H.desc x ↔ H.SubPlus x y := by
  refine ⟨H.subPlus_of_mem_descF n, fun h => ?_⟩
  suffices ∃ k, y ∈ H.descF k x by
    obtain ⟨k, hk⟩ := this
    exact fuel_of_card_le (f := fun k x => y ∈ H.descF k x) (base := fun x => H.SubRel x y) (r := H.SubRel)
      (by simp [descF]) (by simp [descF, SubRel]) hk (Fintype.card_fin n).le
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact ⟨1, by simpa [descF] using show y ∈ H.sub _ from h⟩
  | head h _ ih => exact ih.imp' (· + 1) fun k hk => by simpa [descF] using .inr ⟨_, h, hk⟩

theorem mem_cons_desc {x y : Fin n} : y ∈ x :: H.desc x ↔ H.SubStar x y := by
  rw [List.mem_cons, mem_desc, SubStar, Relation.reflTransGen_iff_eq_or_transGen, SubPlus]

variable (O : Org)

theorem mem_constSet {x : Fin O.n} {b : ℕ} : b ∈ O.constSet x ↔ ConstituentOf O.H O.μ x b := by
  simp only [Org.constSet, List.mem_flatMap, List.mem_filter, mem_cons_desc, List.isEmpty_iff, ConstituentOf, and_assoc]

theorem memAtom_iff {x : Fin O.n} {b : ℕ} : O.memAtom x b = true ↔ OrdMeans O.H O.μ x (.atom b) := by
  have hs k x : O.memAtomF (k + 1) x b = true ↔ (O.H.sub x = [] ∧ b ∈ O.μ x) ∨
      ∃ y, (O.H.sub x ≠ [] ∧ O.H.partitioned x = false ∧ y ∈ O.H.sub x) ∧ O.memAtomF k y b = true := by
    by_cases h : O.H.sub x = [] <;> cases hp : O.H.partitioned x <;> simp [Org.memAtomF, h, hp]
  have sound k : ∀ x, O.memAtomF k x b = true → OrdMeans O.H O.μ x (.atom b) := by
    induction k with
    | zero => simp [Org.memAtomF]
    | succ k ih =>
      intro x h
      obtain ⟨h, hb⟩ | ⟨y, ⟨h, hp, hy⟩, hb⟩ := (hs k x).1 h
      exacts [.atom h hb, .union h hp hy (ih y hb)]
  have complete : ∀ {x v}, OrdMeans O.H O.μ x v → v = .atom b → ∃ k, O.memAtomF k x b = true := by
    intro x v h
    induction h using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h hb => rintro ⟨⟩; exact ⟨1, (hs 0 _).2 (.inl ⟨h, hb⟩)⟩
    | union h hp hy _ ih => exact fun e => (ih e).imp' (· + 1) fun k hk => (hs k _).2 (.inr ⟨_, ⟨h, hp, hy⟩, hk⟩)
    | prod => rintro ⟨⟩
    | nil | cons => trivial
  refine ⟨sound _ x, fun h => ?_⟩
  obtain ⟨k, hk⟩ := complete h rfl
  exact fuel_of_card_le (f := fun k x => O.memAtomF k x b = true) (by simp [Org.memAtomF]) hs hk (by simp)

theorem mem_reachSet {Y : Fin O.n} {ℓ b : ℕ} : b ∈ O.reachSet Y ℓ ↔ ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧
    O.H.SubStar a y ∧ ∃ k ≤ ℓ, O.H.Walk k a Y := by
  simp only [Org.reachSet, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.isEmpty_iff,
    reachWithin_iff, mem_cons_desc]
  exact exists_congr fun y => ⟨fun ⟨⟨⟨a, hr, hs⟩, hy⟩, hb⟩ => ⟨a, hy, hb, hs, hr⟩,
    fun ⟨a, hy, hb, hs, hr⟩ => ⟨⟨⟨a, hr, hs⟩, hy⟩, hb⟩⟩

theorem decider_decides : O.decider.Decides O.atoms := by
  rintro (X | X | ⟨X, c⟩ | ⟨X, l⟩) b <;> by_cases hX : X < O.n <;>
    simp [Org.decider, Org.atoms, Atoms.holds, Org.blob?, Org.compMember, hX, mem_constSet, memAtom_iff,
      mem_reachSet]

theorem runPolar_sound {I : Input} {q : Question} {budget : Option ℕ} {v : Verdict}
    (h : (Reference.runPolar I q budget).1 = .verdict v) : v = semanticAnswer I q := by
  rw [Organization.Supplier.runPolar_eq] at h
  exact (Supplied.runPolar_sound _ _ (decider_decides I.org) q budget v h).trans
    (Organization.Atoms.semanticAnswer_eq I q).symm

end Cascade.FinHigraph.Descendants
