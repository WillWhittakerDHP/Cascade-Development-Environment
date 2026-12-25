import CascadeMemory.Matching.Pairs
import CascadeMemory.Withdrawal.Generated

/-!
# Matching · allowed pairs as grounds

An edge set carries an admitted family `Γ` of matchings when, for some member of `Γ`, it contains every pair that member
uses (`Carrying`).  No matching's set of pairs contains another's, so the grounds of `Carrying Γ` are exactly the pair
sets of the admitted matchings (`isGround_carrying_iff`), and every stock of pairs is complete (`minComplete_carrying`).
With no finiteness assumed, a stock without the pairs `Y` carries `Γ` exactly when some admitted matching inside the
stock avoids `Y` (`carrying_survives_iff`), and a pair is possible exactly when it lies in some ground
(`possible_iff_mem_ground`).  On the naturals with every matching admitted the family is not compact
(`not_compact_carrying`).

With the allowed pairs `edges R` as the stock, a pair is necessary among the allowed members of `Γ` exactly when
`edges R` carries `Γ` and `edges R` without the pair does not (`necessary_iff_withdrawn_from_edges`); if `R` allows
every pair, `edges R` is the set of all pairs and every member of `Γ` is allowed.
-/

namespace Cascade.Matching
open Organization.Containment (deleteIncidence)
open _root_.Organization.Lift Withdrawal

variable {A B : Type} {R : A → B → Prop} {U : Set A} {V : Set B}

/-- The pairs a whole matching uses. -/
def graph (e : U ≃ V) : Set (A × B) := {p | ∃ a : U, p = (a.1, (e a).1)}

theorem mem_graph (e : U ≃ V) (a : U) (b : V) : (a.1, b.1) ∈ graph e ↔ e a = b := by
  constructor
  · rintro ⟨a', h⟩
    have h1 : a.1 = a'.1 := congrArg Prod.fst h
    have h2 : b.1 = (e a').1 := congrArg Prod.snd h
    have ha : a = a' := Subtype.ext h1
    exact (Subtype.ext (ha ▸ h2)).symm
  · rintro rfl
    exact ⟨a, rfl⟩

theorem eq_of_graph_subset {e e' : U ≃ V} (h : graph e ⊆ graph e') : e = e' := by
  apply Equiv.ext
  intro a
  have h1 : (a.1, (e a).1) ∈ graph e' := h ⟨a, rfl⟩
  exact ((mem_graph e' a (e a)).1 h1).symm

theorem isAntichain_graphs (Γ : Set (U ≃ V)) : IsAntichain (· ⊆ ·) (graph '' Γ) := by
  rintro _ ⟨e, -, rfl⟩ _ ⟨e', -, rfl⟩ hne hsub
  exact hne (congrArg graph (eq_of_graph_subset hsub))

/-- The edge sets that **carry** an admitted matching: they contain every pair it uses. -/
def Carrying (Γ : Set (U ≃ V)) : Set (Set (A × B)) := Generated (graph '' Γ)

theorem mem_carrying_iff (Γ : Set (U ≃ V)) (T : Set (A × B)) :
    T ∈ Carrying Γ ↔ ∃ e ∈ Γ, graph e ⊆ T :=
  ⟨fun ⟨_, ⟨e, he, rfl⟩, h⟩ => ⟨e, he, h⟩, fun ⟨e, he, h⟩ => ⟨_, ⟨e, he, rfl⟩, h⟩⟩

/-- The allowed pairs of a relation, as a stock. -/
def edges (R : A → B → Prop) : Set (A × B) := {p | R p.1 p.2}

theorem graph_subset_edges (e : U ≃ V) : graph e ⊆ edges R ↔ e ∈ Allowed R U V :=
  ⟨fun h a => h ⟨a, rfl⟩, fun h _ ⟨a, hp⟩ => hp ▸ h a⟩

theorem isGround_carrying_iff (Γ : Set (U ≃ V)) (S : Set (A × B)) :
    IsGround (Carrying Γ) S ↔ ∃ e ∈ Γ, graph e = S :=
  isGround_generated_iff (isAntichain_graphs Γ) S

theorem minComplete_carrying (Γ : Set (U ≃ V)) (C : Set (A × B)) : MinComplete (Carrying Γ) C :=
  minComplete_generated (isAntichain_graphs Γ) C

theorem carrying_survives_iff (Γ : Set (U ≃ V)) (C Y : Set (A × B)) :
    C \ Y ∈ Carrying Γ ↔ ∃ e ∈ Γ, graph e ⊆ C ∧ Disjoint (graph e) Y := by
  rw [Carrying, generated_survives_iff (isAntichain_graphs Γ)]
  exact ⟨fun ⟨_, ⟨e, he, rfl⟩, h⟩ => ⟨e, he, h⟩, fun ⟨e, he, h⟩ => ⟨_, ⟨e, he, rfl⟩, h⟩⟩

theorem possible_iff_mem_ground (Γ : Set (U ≃ V)) (a : U) (b : V) :
    Possible Γ a b ↔ ∃ S ∈ Grounds (Carrying Γ) Set.univ, (a.1, b.1) ∈ S := by
  constructor
  · rintro ⟨e, he, hab⟩
    exact ⟨graph e, ⟨Set.subset_univ _, (isGround_carrying_iff Γ _).2 ⟨e, he, rfl⟩⟩, (mem_graph e a b).2 hab⟩
  · rintro ⟨S, ⟨-, hS⟩, hp⟩
    obtain ⟨e, he, rfl⟩ := (isGround_carrying_iff Γ S).1 hS
    exact ⟨e, he, (mem_graph e a b).1 hp⟩

/-! ## The relation in the stock: the deletion test under every law -/

theorem edges_without (R : A → B → Prop) (a : A) (b : B) :
    edges (deleteIncidence R a b) = edges R \ {(a, b)} := by
  ext ⟨x, y⟩
  simp [edges, deleteIncidence]

theorem edges_carrying_iff (Γ : Set (U ≃ V)) :
    edges R ∈ Carrying Γ ↔ (Γ ∩ Allowed R U V).Nonempty := by
  rw [mem_carrying_iff]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, (graph_subset_edges e).1 h⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, (graph_subset_edges e).2 h⟩⟩

theorem matching_iff_edges_carrying :
    Matching R U V ↔ edges R ∈ Carrying (Set.univ : Set (U ≃ V)) := by
  rw [edges_carrying_iff, Set.univ_inter, matching_iff_allowed_nonempty]

theorem necessary_iff_withdrawn_from_edges (Γ : Set (U ≃ V)) (a : U) (b : V) :
    Necessary (Γ ∩ Allowed R U V) a b ↔
      edges R ∈ Carrying Γ ∧ edges R \ {(a.1, b.1)} ∉ Carrying Γ := by
  rw [← edges_without, edges_carrying_iff, edges_carrying_iff, allowed_without]
  constructor
  · rintro ⟨hne, hall⟩
    exact ⟨hne, fun ⟨e, he, he', hab⟩ => hab (hall e ⟨he, he'⟩)⟩
  · rintro ⟨hne, hnone⟩
    exact ⟨hne, fun e he => by_contra fun hab => hnone ⟨e, he.1, he.2, hab⟩⟩

theorem necessary_iff_in_every_allowed_ground (Γ : Set (U ≃ V)) (a : U) (b : V) :
    Necessary (Γ ∩ Allowed R U V) a b ↔
      edges R ∈ Carrying Γ ∧ ∀ S ∈ Grounds (Carrying Γ) (edges R), (a.1, b.1) ∈ S := by
  have key : edges R \ {(a.1, b.1)} ∉ Carrying Γ ↔ ∀ S ∈ Grounds (Carrying Γ) (edges R), (a.1, b.1) ∈ S :=
    single_dies_iff (upperClosure _).upper (minComplete_carrying Γ (edges R)) _
  rw [necessary_iff_withdrawn_from_edges, key]

theorem not_compact_carrying :
    ¬ Compact (Carrying (Set.univ : Set ((Set.univ : Set ℕ) ≃ (Set.univ : Set ℕ)))) := by
  intro hc
  obtain ⟨T₀, -, hfin, hT₀⟩ := hc Set.univ ⟨_, ⟨Equiv.refl _, trivial, rfl⟩, Set.subset_univ _⟩
  obtain ⟨e, -, he⟩ := (mem_carrying_iff _ _).1 hT₀
  have hinj : Function.Injective (fun n : ℕ => ((n, (e ⟨n, trivial⟩).1) : ℕ × ℕ)) :=
    fun n m h => congrArg Prod.fst h
  exact (Set.infinite_range_of_injective hinj) (hfin.subset (by
    rintro _ ⟨n, rfl⟩
    exact he ⟨⟨n, trivial⟩, rfl⟩))

end Cascade.Matching
