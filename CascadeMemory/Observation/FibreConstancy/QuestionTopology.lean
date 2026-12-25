import CascadeMemory.Observation.FibreConstancy.Resolution
import Mathlib.Topology.Sober
import Mathlib.Topology.AlexandrovDiscrete

/-!
# Monotone questions as open sets

Read a yes/no question as the set where it holds.  The questions monotone along a relation are the open sets of an
Alexandrov topology whose closure is the down-closure (`closure_monotoneTopology`), and the classes of questions that
arise so are those closed under arbitrary conjunction and disjunction (`monotone_class_tfae`).  In any topology a point
`t` decides which open questions are possible over `Γ` iff `t` is a generic point of the closure of `Γ`
(`decides_open_iff`), and it is enough to ask the questions of a basis (`basis_decides_iff`); for the topology of
monotone questions this is `tops_iff_isGenericPoint`.  For a class not closed
under conjunction, a point can decide possibility over `Γ` for each question, with every question possible there and no
member of `Γ` satisfying all of them (`decider_without_joint_possibility`).
-/

set_option autoImplicit false

namespace Cascade.Observation.FibreConstancy
open Relation Cascade.Bracket Topology

section Open
variable {X : Type*} [TopologicalSpace X]

theorem meet_open_iff_closure_eq {Γ Δ : Set X} :
    (∀ U, IsOpen U → ((Γ ∩ U).Nonempty ↔ (Δ ∩ U).Nonempty)) ↔ closure Γ = closure Δ := by
  refine ⟨fun h => ?_, fun h U hU => ?_⟩
  · ext x
    simp only [mem_closure_iff]
    exact forall₃_congr fun U hU _ => by rw [Set.inter_comm, h U hU, Set.inter_comm]
  · rw [← closure_inter_open_nonempty_iff hU, h, closure_inter_open_nonempty_iff hU]

theorem decides_open_iff {Γ : Set X} {t : X} :
    (∀ U, IsOpen U → ((Γ ∩ U).Nonempty ↔ t ∈ U)) ↔ IsGenericPoint t (closure Γ) := by
  rw [isGenericPoint_def, eq_comm, ← meet_open_iff_closure_eq]
  simp

theorem basis_decides_iff {B : Set (Set X)} {Γ : Set X} {t : X} (hB : TopologicalSpace.IsTopologicalBasis B) :
    (∀ U ∈ B, (Γ ∩ U).Nonempty ↔ t ∈ U) ↔ IsGenericPoint t (closure Γ) := by
  rw [← decides_open_iff]
  refine ⟨fun h U hU => ⟨fun ⟨x, hx, hxU⟩ => ?_, fun ht => ?_⟩, fun h U hU => h U (hB.isOpen hU)⟩
  · obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_subset_of_mem_open hxU hU
    exact hVU ((h V hV).1 ⟨x, hx, hxV⟩)
  · obtain ⟨V, hV, htV, hVU⟩ := hB.exists_subset_of_mem_open ht hU
    exact ((h V hV).2 htV).mono (Set.inter_subset_inter_right _ hVU)

theorem quasiSober_iff_decides :
    QuasiSober X ↔
      ∀ Γ : Set X, IsIrreducible Γ → ∃ t, ∀ U, IsOpen U → ((Γ ∩ U).Nonempty ↔ t ∈ U) := by
  simp only [decides_open_iff]
  exact ⟨fun _ Γ h => ⟨_, h.isGenericPoint_genericPoint_closure⟩,
    fun h => ⟨fun {S} hS hc => by simpa [hc.closure_eq] using h S hS⟩⟩

end Open

variable {M : Type*} {le : M → M → Prop}

/-- The Alexandrov topology whose open sets are the questions monotone along `le`: the upper-set topology of
`ReflTransGen le`. -/
@[instance_reducible]
def monotoneTopology (le : M → M → Prop) : TopologicalSpace M where
  IsOpen U := Mono le (· ∈ U)
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hU hV x y h hx := ⟨hU x y h hx.1, hV x y h hx.2⟩
  isOpen_sUnion _ hS x y h := fun ⟨U, hU, hx⟩ => ⟨U, hU, hS U hU x y h hx⟩

theorem closure_monotoneTopology (Γ : Set M) :
    let t : TopologicalSpace M := monotoneTopology le
    closure Γ = {x | ∃ m ∈ Γ, ReflTransGen le x m} := by
  intro t
  ext x
  rw [mem_closure_iff]
  constructor
  · intro h
    obtain ⟨m, hxm, hm⟩ := h {y | ReflTransGen le x y} (fun _ _ hab hxa => hxa.tail hab) .refl
    exact ⟨m, hm, hxm⟩
  · rintro ⟨m, hm, hxm⟩ U hU hx
    exact ⟨m, mono_iff_closure.1 hU x m hxm hx, hm⟩

theorem tops_iff_isGenericPoint {Γ : Set M} {t : M} :
    let T : TopologicalSpace M := monotoneTopology le
    Tops (ReflTransGen le) Γ t ↔ IsGenericPoint t (closure Γ) :=
  tops_iff.symm.trans <| .trans ⟨fun h U hU => h (· ∈ U) hU, fun h q hq => h {x | q x} hq⟩
    (@decides_open_iff M (monotoneTopology le) Γ t)

theorem possible_agree_iff {Γ Δ : Set M} :
    (∀ q, Mono le q → ((∃ m ∈ Γ, q m) ↔ ∃ m ∈ Δ, q m)) ↔
      {x | ∃ m ∈ Γ, ReflTransGen le x m} = {x | ∃ m ∈ Δ, ReflTransGen le x m} := by
  rw [← closure_monotoneTopology, ← closure_monotoneTopology]
  exact .trans ⟨fun h U hU => h (· ∈ U) hU, fun h q hq => h {x | q x} hq⟩
    (@meet_open_iff_closure_eq M (monotoneTopology le) Γ Δ)

theorem necessary_agree_iff {Γ Δ : Set M} :
    (∀ q, Mono le q → ((∀ m ∈ Γ, q m) ↔ ∀ m ∈ Δ, q m)) ↔
      {x | ∃ m ∈ Γ, ReflTransGen le m x} = {x | ∃ m ∈ Δ, ReflTransGen le m x} := by
  have h := possible_agree_iff (le := Function.swap le) (Γ := Γ) (Δ := Δ)
  simp only [reflTransGen_swap] at h
  have key (q : M → Prop) (Θ : Set M) : (∃ m ∈ Θ, ¬ q m) ↔ ¬ ∀ m ∈ Θ, q m := by simp
  rw [← h]
  constructor
  · intro h q hq
    simpa using not_congr (h (¬ q ·) fun x y hxy hx hy => hx (hq y x hxy hy))
  · intro h q hq
    have := h (¬ q ·) fun x y hxy hx hy => hx (hq y x hxy hy)
    rwa [key, key, not_iff_not] at this

theorem mono_spec_iff {Q : Set (M → Prop)} {q : M → Prop} :
    Mono (spec Q) q ↔ ∃ S : Set (Set (M → Prop)), (∀ C ∈ S, C ⊆ Q) ∧ q = sSup (sInf '' S) := by
  constructor
  · refine fun hq => ⟨{C | ∃ x, q x ∧ C = {p ∈ Q | p x}}, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩ p hp
      exact hp.1
    · ext y
      simp only [sSup_apply, iSup_Prop_eq, Subtype.exists, Set.mem_image]
      constructor
      · exact fun hy => ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, by simp [sInf_apply]⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h⟩
        simp only [sInf_apply, iInf_Prop_eq, Subtype.forall] at h
        exact hq x y (fun p hp hpx => h p ⟨hp, hpx⟩) hx
  · rintro ⟨S, hS, rfl⟩ x y hxy
    simp only [sSup_apply, iSup_Prop_eq, Subtype.exists, Set.mem_image]
    rintro ⟨_, ⟨C, hC, rfl⟩, h⟩
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    simp only [sInf_apply, iInf_Prop_eq, Subtype.forall] at h ⊢
    exact fun p hp => hxy p (hS C hC hp) (h p hp)

theorem monotone_class_tfae (Q : Set (M → Prop)) :
    [Q = {q | Mono (spec Q) q},
      ∀ S ⊆ Q, sInf S ∈ Q ∧ sSup S ∈ Q,
      ∃ _ : TopologicalSpace M, AlexandrovDiscrete M ∧ ∀ q, q ∈ Q ↔ IsOpen {x | q x}].TFAE := by
  tfae_have 1 → 3 := fun h =>
    ⟨monotoneTopology (spec Q), @AlexandrovDiscrete.mk _ (monotoneTopology (spec Q)) fun _ hS x y hxy hx U hU =>
      hS U hU x y hxy (hx U hU), Set.ext_iff.1 h⟩
  tfae_have 3 → 2 := by
    rintro ⟨T, hT, h⟩ S hS
    rw [h, h]
    constructor
    · have : {x | sInf S x} = ⋂ p ∈ S, {x | p x} := by ext x; simp [sInf_apply]
      exact this ▸ isOpen_iInter₂ fun p hp => (h p).1 (hS hp)
    · have : {x | sSup S x} = ⋃ p ∈ S, {x | p x} := by ext x; simp [sSup_apply]
      exact this ▸ isOpen_biUnion fun p hp => (h p).1 (hS hp)
  tfae_have 2 → 1 := fun h => by
    refine subset_antisymm (mono_spec Q) fun q hq => ?_
    obtain ⟨S, hS, rfl⟩ := mono_spec_iff.1 hq
    refine (h _ ?_).2
    rintro _ ⟨C, hC, rfl⟩
    exact (h C (hS C hC)).1
  tfae_finish

theorem decider_without_joint_possibility :
    (∀ q ∈ ({(· ≠ 1), (· ≠ 0)} : Set (Fin 3 → Prop)),
        (∃ m ∈ ({0, 1} : Set (Fin 3)), q m) ∧ q 2) ∧
      ¬ ∃ m ∈ ({0, 1} : Set (Fin 3)), m ≠ 1 ∧ m ≠ 0 := by
  simp

end Cascade.Observation.FibreConstancy
