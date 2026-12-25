import CascadeMemory.Observation.FibreConstancy.QuestionTopology
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Data.ENat.Lattice

/-!
# Deciding a family for Scott-open questions

In any topology a point `b` decides which open questions hold throughout `Γ` iff it bottoms `Γ` in the specialization
order (`necessary_open_iff`).  So for the Scott-open questions of a preorder the lower half of the bracket theorem and
of its converse is unchanged (`scott_necessary_iff`); in a partial order `b` is then the least member.  The upper half
asks less than for all monotone questions: `t` decides which are possible iff it is an upper bound in the Scott
closure of `Γ` (`scott_possible_iff`).  A supremum of a nonempty directed family does so (`scott_possible_of_isLUB`),
and it need not lie below any member: `scott_possible_not_tops` takes the natural numbers in `ℕ∞`, with any topology
that is Scott's, and extends `Representatives.Examples.NaturalThresholds.top_decides` from the lower bounds `n ≤ ·` to
all Scott-open questions.  Every irreducible family has a deciding point iff the topology is quasi-sober
(`Observation.FibreConstancy.quasiSober_iff_decides`).
-/

set_option autoImplicit false

namespace Cascade.Bracket

open Set Topology Observation.FibreConstancy

theorem necessary_open_iff {X : Type*} [TopologicalSpace X] {Γ : Set X} {b : X} :
    (∀ U, IsOpen U → (Γ ⊆ U ↔ b ∈ U)) ↔ Bottoms (fun x y => y ⤳ x) Γ b := by
  constructor
  · refine fun h => ⟨fun m hm => specializes_iff_forall_open.2 fun U hU hb => (h U hU).2 hb hm, ?_⟩
    by_contra! hno
    exact (h (closure {b})ᶜ isClosed_closure.isOpen_compl).1
      (fun m hm hmb => hno m hm (specializes_iff_mem_closure.2 hmb)) (subset_closure rfl)
  · exact fun h U hU => forall_iff h fun x y hxy => hxy.mem_open hU

variable {M : Type*} [Preorder M] [TopologicalSpace M] [IsScott M univ] {Γ : Set M} {b t : M}

theorem scott_necessary_iff : (∀ U, IsOpen U → (Γ ⊆ U ↔ b ∈ U)) ↔ Bottoms (· ≤ ·) Γ b := by
  simp [necessary_open_iff, specializes_iff_mem_closure]

theorem scott_possible_iff :
    (∀ U, IsOpen U → ((Γ ∩ U).Nonempty ↔ t ∈ U)) ↔ (∀ m ∈ Γ, m ≤ t) ∧ t ∈ closure Γ := by
  rw [decides_open_iff, isGenericPoint_def, IsScott.closure_singleton]
  refine ⟨fun h => ⟨fun m hm => h.ge (subset_closure hm), h.le le_rfl⟩, fun h => ?_⟩
  refine Subset.antisymm ?_ (closure_minimal h.1 isClosed_Iic)
  exact fun x hx => IsScott.isLowerSet_of_isClosed isClosed_closure hx h.2

theorem scott_possible_of_isLUB (hne : Γ.Nonempty) (hd : DirectedOn (· ≤ ·) Γ) (ht : IsLUB Γ t) (U : Set M)
    (hU : IsOpen U) : (Γ ∩ U).Nonempty ↔ t ∈ U :=
  ⟨fun ⟨_, hm, hmU⟩ => IsScott.isUpperSet_of_isOpen (D := univ) hU (ht.1 hm) hmU,
    (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).1 hU |>.2 trivial hne hd ht⟩

theorem scott_possible_not_tops (T : TopologicalSpace ℕ∞) [@IsScott ℕ∞ univ _ T] :
    (∀ U, IsOpen[T] U → ((range ((↑) : ℕ → ℕ∞) ∩ U).Nonempty ↔ ⊤ ∈ U)) ∧
      ∀ m ∈ range ((↑) : ℕ → ℕ∞), ¬ ⊤ ≤ m := by
  refine ⟨@scott_possible_of_isLUB _ _ T _ _ _ (range_nonempty _) ?_ ?_, ?_⟩
  · exact directedOn_range.2 Nat.mono_cast.directed_le
  · exact ⟨fun _ _ => le_top, fun a ha => (ENat.eq_top_iff_forall_ge.2 fun n => ha ⟨n, rfl⟩).ge⟩
  · rintro _ ⟨n, rfl⟩ h
    exact ENat.coe_ne_top n (top_le_iff.1 h)

end Cascade.Bracket
