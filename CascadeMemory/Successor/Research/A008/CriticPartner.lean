import Research.A008.Partner
import Research.A005.SchemaResidual

/-!
# A008 critic-1: functional and total left sides in `ft486vyz`

Research Lean (critic-1, commission A008). For functional left sides (graphs of maps
`f : U → T`) the necessity half of `profileEq_imp_iff_subset_unionClosure` fails: the exact
criterion is saturation for the profile partition (`Sat`), strictly weaker than union-closure.
For total left sides the criterion is union-closure plus `univ`.
-/

namespace Research.A008.Partner.Critic

open Set Research.A008.Partner
open SchemaBridge.Residual (graph)

variable {U T V : Type*}

/-! The graph of a map `f`, as a left side, is `SchemaBridge.Residual.graph f`:
`fun u t => f u = t`. -/

theorem hits_graph (f : U → T) (u : U) (S : Set T) : Hits (graph f) u S ↔ f u ∈ S :=
  ⟨fun ⟨t, ht, h⟩ => h ▸ ht, fun h => ⟨f u, h, rfl⟩⟩

/-- `S'` is a union of cells of the partition of `T` by membership in the members of `𝒮`. -/
def Sat (𝒮 : Set (Set T)) (S' : Set T) : Prop :=
  ∀ t t', (∀ S ∈ 𝒮, t ∈ S ↔ t' ∈ S) → (t ∈ S' ↔ t' ∈ S')

/-- **Functional left sides: refinement is saturation.** -/
theorem profileEq_imp_iff_sat_functional [Nonempty U] (𝒮 𝒮' : Set (Set T)) :
    (∀ f f' : U → T, ProfileEq 𝒮 (graph f) (graph f') → ProfileEq 𝒮' (graph f) (graph f')) ↔
      ∀ S' ∈ 𝒮', Sat 𝒮 S' := by
  constructor
  · intro h S' hS' t t' htt'
    obtain ⟨u0⟩ := ‹Nonempty U›
    have := h (fun _ => t) (fun _ => t') (by
      intro u S hS
      rw [hits_graph, hits_graph]
      exact htt' S hS) u0 S' hS'
    rwa [hits_graph, hits_graph] at this
  · intro h f f' hp u S' hS'
    rw [hits_graph, hits_graph]
    exact h S' hS' (f u) (f' u) (fun S hS => by
      have := hp u S hS
      rwa [hits_graph, hits_graph] at this)

theorem sat_of_mem_unionClosure {𝒮 : Set (Set T)} {S' : Set T} (h : S' ∈ UnionClosure 𝒮) :
    Sat 𝒮 S' := by
  obtain ⟨F, hF, rfl⟩ := h
  intro t t' htt'
  simp only [mem_sUnion]
  exact ⟨fun ⟨A, hA, ht⟩ => ⟨A, hA, (htt' A (hF hA)).1 ht⟩,
    fun ⟨A, hA, ht⟩ => ⟨A, hA, (htt' A (hF hA)).2 ht⟩⟩

/-- **Witness: union-closure is not necessary for functional sides.** On `Bool`, agreement on
`{{true}}` forces agreement on `{{false}}` for all functional left sides, although
`{false} ∉ UnionClosure {{true}}`; for arbitrary relations it does not (fibres `{false}`, `∅`). -/
theorem functional_needs_less :
    (∀ f f' : Unit → Bool, ProfileEq {{true}} (graph f) (graph f') →
        ProfileEq {{false}} (graph f) (graph f')) ∧
      ({false} : Set Bool) ∉ UnionClosure {{true}} ∧
      ¬ (∀ L L' : Unit → Bool → Prop, ProfileEq {{true}} L L' → ProfileEq {{false}} L L') := by
  refine ⟨(profileEq_imp_iff_sat_functional _ _).2 ?_, ?_, ?_⟩
  · rintro S' rfl t t' h
    have := h {true} rfl
    cases t <;> cases t' <;> simp_all
  · rintro ⟨F, hF, hU⟩
    have : false ∈ ⋃₀ F := hU ▸ rfl
    obtain ⟨A, hA, hfA⟩ := this
    have := hF hA
    rw [mem_singleton_iff] at this
    subst this
    simp at hfA
  · intro h
    have := h (fun _ t => t = false) (fun _ _ => False) (by
      rintro u S rfl
      simp [Hits]) () {false} rfl
    simp [Hits] at this

/-- **Embedding, functional sides: sufficiency survives where the card's criterion fails.**
Partner class `{Rt}` (tests `{true}` and `∅`), middle relation the identity, downstream partner
`{R0'}` (test `{false}`). Every functional pair equivalent for `{Rt}` stays equivalent after
embedding, yet `Pre id {false} = {false}` is not in the union-closure of the tests. -/
def Rt : Bool → Bool → Prop := fun t v => t = true ∧ v = true
def R0' : Bool → Bool → Prop := fun t v => t = false ∧ v = true

theorem functional_embedding_survives :
    (∀ f f' : Unit → Bool, ProfileEq (Tests {Rt}) (graph f) (graph f') →
        PEquiv {R0'} (comp (graph f) (fun t t' : Bool => t = t'))
          (comp (graph f') (fun t t' : Bool => t = t'))) ∧
      ¬ (∀ S' ∈ Tests ({R0'} : Set (Bool → Bool → Prop)),
          Pre (fun t t' : Bool => t = t') S' ∈ UnionClosure (Tests {Rt})) := by
  constructor
  · intro f f' hp
    rw [pequiv_embed_iff, pequiv_iff_profileEq]
    intro u S hS
    have ht := hp u {t | Rt t true} ⟨Rt, rfl, true, rfl⟩
    rw [hits_graph, hits_graph] at ht ⊢
    simp only [Rt, mem_setOf_eq, and_true] at ht
    obtain ⟨_, ⟨R', hR', rfl⟩, v, rfl⟩ := hS
    rw [mem_singleton_iff] at hR'
    subst hR'
    simp only [mem_setOf_eq, comp, R0']
    cases hf : f u <;> cases hf' : f' u <;> simp_all
  · intro h
    have hm := h {t | R0' t true} ⟨R0', rfl, true, rfl⟩
    rw [pre_eq] at hm
    obtain ⟨F, hF, hU⟩ := hm
    have : false ∈ ⋃₀ F := hU ▸ (show R0' false true from ⟨rfl, rfl⟩)
    obtain ⟨A, hA, hfA⟩ := this
    obtain ⟨R, hR, v, rfl⟩ := hF hA
    rw [mem_singleton_iff] at hR
    subst hR
    simp [Rt] at hfA

/-- Total left sides: union-closure is necessary except for `univ`, which every total side hits. -/
theorem total_univ_free (𝒮 : Set (Set T)) (L L' : U → T → Prop)
    (hL : ∀ u, ∃ t, L u t) (hL' : ∀ u, ∃ t, L' u t) (hp : ProfileEq 𝒮 L L') :
    ProfileEq (insert univ 𝒮) L L' := by
  intro u S hS
  rcases hS with rfl | hS
  · obtain ⟨t, ht⟩ := hL u
    obtain ⟨t', ht'⟩ := hL' u
    exact ⟨fun _ => ⟨t', trivial, ht'⟩, fun _ => ⟨t, trivial, ht⟩⟩
  · exact hp u S hS

end Research.A008.Partner.Critic
