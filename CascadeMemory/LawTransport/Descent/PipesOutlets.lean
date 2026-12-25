import Mathlib
import CascadeMemory.LawTransport.Descent.Basic

/-!
# Pipes and outlets: locality, grouping and merging

A detailed configuration is `R : P → Set O` (pipe `p` is connected to outlet `o` iff `o ∈ R p`; `Set O` is `O → Prop`,
so this is the relation `R p o`). The law is functionality: every pipe has exactly one outlet.

* Read through edge views `(p, o) ↦ (o ∈ R p)` the law is not local as soon as there is a pipe and two outlets
  (`not_local_edge`): the empty configuration is in the local hull of the lawful family. With one outlet it is local
  (`local_edge_of_unique`). Read through pipe views `p ↦ R p` it is local, the allowed set at each pipe being the
  singletons (`local_pipe`).
* Grouping that keeps each group's tuple of constituent outlet sets is injective, so the law descends, whether or not
  every group has a pipe (`fun_descends_groupTuple`), and it is local for the group views: each constituent of the group
  has a unique outlet (`fun_localDescends_groupTuple`).
* Grouping by union does not let the law descend, over all configurations, when a group has two pipes and there are
  two outlets (`not_descends_groupUnion`). The unions that functional configurations give to the groups are still cut
  out by a condition on each group separately (`local_groupUnion_image`).
* Merging pipes by `α` and outlets by `β`, the pushed graph of a function `r` is functional at the groups that have a
  pipe iff `α p = α p' → β (r p) = β (r p')` (`pushRel_graph_functional_iff`); if `α` is onto, that is functionality of
  the pushed relation (`pushRel_graph_mem_fun_iff`).

For any law, descent holds along an injective description (`descends_of_injective`), and passes to smaller backgrounds
(`Descends.mono`) and to finer descriptions (`Descends.of_factor`).
-/

namespace Cascade.LawTransport

open Set

theorem descends_of_injective {X Y : Type*} (Γ : Set X) {f : X → Y}
    (hf : Function.Injective f) (L : Set X) : Descends Γ f L :=
  ⟨f '' L, fun x _ => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨_, h', e⟩ => hf e ▸ h'⟩⟩

theorem Descends.mono {X Y : Type*} {Γ Γ' : Set X} {f : X → Y} {L : Set X}
    (h : Descends Γ f L) (hΓ : Γ' ⊆ Γ) : Descends Γ' f L :=
  let ⟨L', hL'⟩ := h
  ⟨L', fun x hx => hL' x (hΓ hx)⟩

theorem Descends.of_factor {X Y Y' : Type*} {Γ : Set X} {f : X → Y} {f' : X → Y'}
    {L : Set X} (k : Y' → Y) (hk : ∀ x ∈ Γ, f x = k (f' x)) (h : Descends Γ f L) :
    Descends Γ f' L :=
  let ⟨L', hL'⟩ := h
  ⟨k ⁻¹' L', fun x hx => by rw [hL' x hx, hk x hx]; rfl⟩

theorem descends_comp_preimage_iff {X Y W : Type*} (Γ : Set X) (F : X → Y) (k : Y → W)
    (L₀ : Set Y) : Descends Γ (k ∘ F) (F ⁻¹' L₀) ↔ Descends (F '' Γ) k L₀ := by
  constructor
  · rintro ⟨L', hL'⟩
    exact ⟨L', by rintro _ ⟨x, hx, rfl⟩; exact hL' x hx⟩
  · rintro ⟨L', hL'⟩
    exact ⟨L', fun x hx => hL' (F x) ⟨x, hx, rfl⟩⟩

namespace Pipes

variable {P O : Type*}

/-- Functionality: every pipe has exactly one outlet. -/
def Fun : Set (P → Set O) := {R | ∀ p, ∃! o, o ∈ R p}

/-! ## Coordinates decide locality -/

/-- Edge views: the coordinate `(p, o)` reads whether `p` is connected to `o`. -/
def edgeView : ∀ _ : P × O, (P → Set O) → Prop := fun e R => e.2 ∈ R e.1

/-- Pipe views: the coordinate `p` reads the outlet set of `p`. -/
def pipeView : ∀ _ : P, (P → Set O) → Set O := fun p R => R p

theorem empty_mem_edgeHull {a b : O} (hab : a ≠ b) :
    (fun _ => ∅ : P → Set O) ∈ hull edgeView (Fun : Set (P → Set O)) := by
  refine mem_iInter.2 fun e => ?_
  by_cases h : e.2 = a
  · refine ⟨fun _ => {b}, fun p => ⟨b, rfl, fun o ho => ho⟩, ?_⟩
    simp [edgeView, h, hab]
  · refine ⟨fun _ => {a}, fun p => ⟨a, rfl, fun o ho => ho⟩, ?_⟩
    simp [edgeView, h]

theorem empty_not_mem_fun [Nonempty P] : (fun _ => ∅ : P → Set O) ∉ Fun := by
  intro h
  obtain ⟨o, ho, _⟩ := h (Classical.arbitrary P)
  exact ho

theorem not_local_edge [Nonempty P] {a b : O} (hab : a ≠ b) :
    ¬ Local edgeView (Fun : Set (P → Set O)) := fun hloc =>
  empty_not_mem_fun (hull_least edgeView hloc subset_rfl (empty_mem_edgeHull hab))

theorem local_edge_of_unique [Unique O] : Local edgeView (Fun : Set (P → Set O)) := by
  refine ⟨fun _ => {True}, ?_⟩
  ext R
  simp only [Fun, mem_setOf_eq, mem_iInter, mem_preimage, mem_singleton_iff, edgeView,
    eq_iff_iff, iff_true, Prod.forall]
  constructor
  · intro h p o
    obtain ⟨o', ho', _⟩ := h p
    rwa [Subsingleton.elim o o']
  · intro h p
    exact ⟨default, h p default, fun o _ => Subsingleton.elim _ _⟩

theorem fun_eq_pipe_singletons :
    (Fun : Set (P → Set O)) = ⋂ p, pipeView p ⁻¹' range (singleton : O → Set O) := by
  ext R
  simp only [Fun, mem_setOf_eq, mem_iInter, mem_preimage, pipeView, mem_range]
  refine forall_congr' fun p => ?_
  constructor
  · rintro ⟨o, ho, hu⟩
    exact ⟨o, (eq_singleton_iff_unique_mem.2 ⟨ho, hu⟩).symm⟩
  · rintro ⟨o, h⟩
    refine ⟨o, by rw [← h]; rfl, fun o' ho' => ?_⟩
    rw [← h] at ho'; exact ho'

theorem local_pipe : Local pipeView (Fun : Set (P → Set O)) := ⟨_, fun_eq_pipe_singletons⟩

/-! ## Grouping with retained constituent signatures -/

variable {G H : Type*}

/-- Grouping `α`, keeping for each group the tuple of its constituents' outlet sets. -/
def groupTuple (α : P → G) (R : P → Set O) : ∀ g : G, {p // α p = g} → Set O :=
  fun _ q => R q.1

/-- Group views on the tuple description. -/
def groupView (α : P → G) :
    ∀ g : G, (∀ g : G, {p // α p = g} → Set O) → ({p // α p = g} → Set O) :=
  fun g y => y g

theorem groupTuple_injective (α : P → G) : Function.Injective (groupTuple (O := O) α) := by
  intro R R' h
  funext p
  exact congrFun (congrFun h (α p)) ⟨p, rfl⟩

theorem fun_descends_groupTuple (α : P → G) :
    Descends univ (groupTuple (O := O) α) Fun :=
  descends_of_injective _ (groupTuple_injective α) _

theorem fun_localDescends_groupTuple (α : P → G) :
    ∃ L', Local (groupView (O := O) α) L' ∧
      ∀ R ∈ (univ : Set (P → Set O)), R ∈ Fun ↔ groupTuple α R ∈ L' := by
  refine ⟨⋂ g, groupView α g ⁻¹' {t | ∀ q, ∃! o, o ∈ t q}, ⟨_, rfl⟩, fun R _ => ?_⟩
  simp only [Fun, mem_setOf_eq, mem_iInter, mem_preimage, groupView, groupTuple]
  constructor
  · intro h g q; exact h q.1
  · intro h p; exact h (α p) ⟨p, rfl⟩

/-! ## Grouping with union -/

/-- Grouping `α`, keeping for each group only the union of its constituents' outlet sets. -/
def groupUnion (α : P → G) (R : P → Set O) : G → Set O :=
  fun g => {o | ∃ p, α p = g ∧ o ∈ R p}

/-- Lawful witness: `p₁ ↦ {a}`, every other pipe `↦ {b}`. -/
def unionWitnessLawful [DecidableEq P] (p₁ : P) (a b : O) : P → Set O :=
  fun p => if p = p₁ then {a} else {b}

/-- Unlawful witness: `p₁ ↦ {a, b}`, every other pipe `↦ {b}`. -/
def unionWitnessUnlawful [DecidableEq P] (p₁ : P) (a b : O) : P → Set O :=
  fun p => if p = p₁ then {a, b} else {b}

theorem unionWitnessLawful_mem [DecidableEq P] (p₁ : P) (a b : O) :
    unionWitnessLawful p₁ a b ∈ Fun := by
  intro p
  by_cases hp : p = p₁
  · exact ⟨a, by simp [unionWitnessLawful, hp], fun o ho => by
      simpa [unionWitnessLawful, hp] using ho⟩
  · exact ⟨b, by simp [unionWitnessLawful, hp], fun o ho => by
      simpa [unionWitnessLawful, hp] using ho⟩

theorem unionWitnessUnlawful_not_mem [DecidableEq P] (p₁ : P) {a b : O} (hab : a ≠ b) :
    unionWitnessUnlawful p₁ a b ∉ Fun := by
  intro h
  obtain ⟨o, _, hu⟩ := h p₁
  have ha := hu a (by simp [unionWitnessUnlawful])
  have hb := hu b (by simp [unionWitnessUnlawful])
  exact hab (ha.trans hb.symm)

theorem groupUnion_witness_eq [DecidableEq P] (α : P → G) {p₁ p₂ : P} (hp : p₁ ≠ p₂)
    (hα : α p₁ = α p₂) (a b : O) :
    groupUnion α (unionWitnessLawful p₁ a b) = groupUnion α (unionWitnessUnlawful p₁ a b) := by
  funext g
  ext o
  simp only [groupUnion, mem_setOf_eq, unionWitnessLawful, unionWitnessUnlawful]
  constructor
  · rintro ⟨p, hg, ho⟩
    refine ⟨p, hg, ?_⟩
    by_cases hp' : p = p₁
    · rw [if_pos hp'] at ho ⊢
      rw [mem_singleton_iff.1 ho]; exact mem_insert a _
    · rwa [if_neg hp'] at ho ⊢
  · rintro ⟨p, hg, ho⟩
    by_cases hp' : p = p₁
    · rw [if_pos hp'] at ho
      simp only [mem_insert_iff, mem_singleton_iff] at ho
      rcases ho with rfl | rfl
      · exact ⟨p, hg, by rw [if_pos hp']; rfl⟩
      · refine ⟨p₂, by rw [← hα, ← hp']; exact hg, ?_⟩
        rw [if_neg (Ne.symm hp)]; rfl
    · exact ⟨p, hg, by rwa [if_neg hp'] at ho ⊢⟩

theorem not_descends_groupUnion [DecidableEq P] (α : P → G) {p₁ p₂ : P} (hp : p₁ ≠ p₂)
    (hα : α p₁ = α p₂) {a b : O} (hab : a ≠ b) :
    ¬ Descends univ (groupUnion α) (Fun : Set (P → Set O)) := by
  rintro ⟨L', h⟩
  have h1 := (h _ trivial).1 (unionWitnessLawful_mem p₁ a b)
  rw [groupUnion_witness_eq α hp hα a b] at h1
  exact unionWitnessUnlawful_not_mem p₁ hab ((h _ trivial).2 h1)

theorem local_groupUnion_image (α : P → G) :
    Local (fun g (S : G → Set O) => S g) (groupUnion α '' Fun) := by
  refine ⟨fun g => {s | ∃ r : {p // α p = g} → O, s = range r}, ?_⟩
  ext S
  simp only [mem_iInter, mem_preimage]
  constructor
  · rintro ⟨R, hR, rfl⟩ g
    choose r hr hu using hR
    refine ⟨fun p => r p, ?_⟩
    ext o
    exact ⟨fun ⟨p, hp, ho⟩ => ⟨⟨p, hp⟩, (hu p o ho).symm⟩, fun ⟨p, e⟩ => ⟨p, p.2, e ▸ hr p⟩⟩
  · intro h
    choose r hr using h
    refine ⟨fun p => {r (α p) ⟨p, rfl⟩}, fun p => ⟨_, rfl, fun _ h => h⟩, funext fun g => ?_⟩
    rw [hr g]
    ext o
    exact ⟨by rintro ⟨p, rfl, rfl⟩; exact ⟨_, rfl⟩, by rintro ⟨⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl, rfl⟩⟩

/-! ## Merging outlets -/

/-- Pushed relation: group `g` meets merged outlet `h` iff some constituent pipe of `g` is
connected to some outlet merged into `h`. -/
def pushRel (α : P → G) (β : O → H) (R : P → Set O) : G → Set H :=
  fun g => {h | ∃ p o, α p = g ∧ β o = h ∧ o ∈ R p}

theorem pushRel_graph_functional_iff (α : P → G) (β : O → H) (r : P → O) :
    (∀ g, (∃ p, α p = g) → ∃! h, h ∈ pushRel α β (fun p => {r p}) g) ↔
      ∀ p p', α p = α p' → β (r p) = β (r p') := by
  constructor
  · intro hF p p' e
    obtain ⟨h, _, hu⟩ := hF (α p) ⟨p, rfl⟩
    have h1 := hu (β (r p)) ⟨p, r p, rfl, rfl, rfl⟩
    have h2 := hu (β (r p')) ⟨p', r p', e.symm, rfl, rfl⟩
    exact h1.trans h2.symm
  · rintro hF g ⟨p, hp⟩
    refine ⟨β (r p), ⟨p, r p, hp, rfl, rfl⟩, ?_⟩
    rintro h ⟨p', o, hp', rfl, ho⟩
    rw [mem_singleton_iff.1 ho]
    exact hF p' p (hp'.trans hp.symm)

theorem pushRel_graph_mem_fun_iff (α : P → G) (hα : Function.Surjective α) (β : O → H)
    (r : P → O) :
    pushRel α β (fun p => {r p}) ∈ (Fun : Set (G → Set H)) ↔
      ∀ p p', α p = α p' → β (r p) = β (r p') := by
  rw [← pushRel_graph_functional_iff]
  exact ⟨fun h g _ => h g, fun h g => h g (hα g)⟩

end Pipes

end Cascade.LawTransport
