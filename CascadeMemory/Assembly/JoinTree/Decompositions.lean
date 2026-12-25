import CascadeMemory.Withdrawal.Windows.JointField
import CascadeMemory.Withdrawal.Windows.Relaxation

/-!
# Join trees over a given decomposition

Under running intersection the values that the full join takes on the schemas of any nodes can be read from the tree
family (`RelTree.exists_fullJoin_iff`).

Take local windows and a tree of schemas with running intersection in which some schema contains each enforced window.
Relations of at most `|V| ^ |S|` tuples on the schemas `S` then have the solutions of these windows as their full join,
so a pass over the tree gives the projection of the solutions onto any part of a schema (`exists_relations`).
Adding a window can force larger schemas: the windows `{0, 1}` and `{1, 2}` have a tree of pairs with running
intersection (`RelTree.runningIntersection_two`), but in every tree with running intersection whose schemas also
cover `{2, 0}` some schema contains all three coordinates (`RelTree.exists_node_of_pairwise`).

If the schemas have at most `k` coordinates and `k` values are allowed everywhere, the pass never refutes that all
values are distinct (`distinct_fullJoin_nonempty`), although on `k + 1` coordinates there are no such values.
-/

set_option autoImplicit false

namespace Cascade.JoinTree

open TreeFamily Withdrawal.Windows Withdrawal.Windows.Relaxation

variable {K V : Type} [DecidableEq K] [DecidableEq V]

theorem RelTree.exists_fullJoin_iff (d : K → V) (T : RelTree K V) (hT : T.RunningIntersection) {ι : Type}
    {p : ι → List ℕ} {U : ι → RelTree K V} (hp : ∀ i, T.sub (p i) = some (U i)) (w : ι → K → V) :
    (∃ u ∈ T.FullJoin, ∀ i, ∀ k ∈ (U i).S, u k = w i k) ↔
      ∃ s, T.toTree.Fits s ∧ ∀ i, ∃ t, valAt s (p i) = some t ∧ ∀ k ∈ (U i).S, t k = w i k := by
  constructor
  · rintro ⟨u, hu, huw⟩
    obtain ⟨s, hs, hA⟩ := T.fits_of_fullJoin hu
    refine ⟨s, hs, fun i => ?_⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (valAt_isSome (p i) _ s hs (by simp [RelTree.sub_toTree, hp]))
    exact ⟨t, ht, fun k hk => (agrees_valAt _ T u s _ t hA (hp i) ht k hk).trans (huw i k hk)⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨hJ, hA⟩ := T.fullJoin_of_fits d hT s hs
    refine ⟨_, hJ, fun i k hk => ?_⟩
    obtain ⟨t, ht, htw⟩ := h i
    exact (agrees_valAt _ T _ s _ t hA (hp i) ht k hk).symm.trans (htw k hk)

omit [DecidableEq V] in
theorem length_allTuples (vals : List V) (d : K → V) :
    ∀ S : List K, (allTuples vals d S).length = vals.length ^ S.length
  | [] => rfl
  | k :: S => by simp [allTuples, List.length_flatMap, length_allTuples vals d S, pow_succ]

/-- The tree of schemas of `T` with the relation `rel S` at every node with schema `S`. -/
abbrev RelTree.withRelations (T : RelTree K V) (rel : List K → List (K → V)) : RelTree K V :=
  relax rel (fun _ => true) T

theorem exists_relations [Fintype V] (d : K → V) (T : RelTree K V) (hT : T.RunningIntersection) {ι W : Type}
    {scope : ι → Set K} {π : ι → (K → V) → W} (hπ : ∀ i x y, (∀ k ∈ scope i, x k = y k) → π i x = π i y)
    (E : ι → Set W) {D : Set ι} (hD : ∀ i ∉ D, ∃ p U, T.sub p = some U ∧ ∀ k ∈ scope i, k ∈ U.S) :
    ∃ rel : List K → List (K → V), (∀ S, (rel S).length ≤ Fintype.card V ^ S.length) ∧
      (T.withRelations rel).FullJoin = J Set.univ π E D ∧
      ∀ p U, T.sub p = some U → ∀ Q : Set K, (∀ k ∈ Q, k ∈ U.S) → ∀ w : K → V,
        (∃ t ∈ (T.withRelations rel).toTree.feasibleAt p, ∀ k ∈ Q, t k = w k) ↔
          ∃ u ∈ J Set.univ π E D, ∀ k ∈ Q, u k = w k := by
  classical
  let rel (S : List K) : List (K → V) := (allTuples Finset.univ.toList d S).filter fun t =>
    ∀ i ∉ D, (∀ k ∈ scope i, k ∈ S) → π i t ∈ E i
  have hJ : (T.withRelations rel).FullJoin = J Set.univ π E D := by
    ext u
    rw [mem_fullJoin_iff]
    constructor
    · refine fun h => ⟨trivial, fun i hi => ?_⟩
      obtain ⟨p, U, hp, hU⟩ := hD i hi
      obtain ⟨t, ht, htu⟩ := h p _ (by rw [sub_relax, hp]; rfl)
      rw [← hπ i t u fun k hk => htu k (hU k hk)]
      exact of_decide_eq_true (List.mem_filter.1 ht).2 i hi hU
    · intro h p U' hp
      rw [sub_relax, Option.map_eq_some_iff] at hp
      obtain ⟨U, -, rfl⟩ := hp
      obtain ⟨t, ht, htu⟩ := allTuples_covers Finset.univ.toList d U.S u (by simp)
      refine ⟨t, List.mem_filter.2 ⟨ht, decide_eq_true fun i hi hU => ?_⟩, htu⟩
      rw [hπ i t u fun k hk => htu k (hU k hk)]
      exact h.2 i hi
  refine ⟨rel, fun S => (List.length_filter_le _ _).trans (by simp [length_allTuples]), hJ, fun p U hp Q hQ w => ?_⟩
  have key := RelTree.project_fullJoin d _ ((relax_runningIntersection_iff rel (fun _ => true) T).2 hT)
    (p := p) (by rw [sub_relax, hp]; rfl)
  rw [hJ] at key
  constructor
  · rintro ⟨t, ht, htw⟩
    obtain ⟨u, hu, hut⟩ := (key t).1 ⟨t, ht, fun _ _ => rfl⟩
    exact ⟨u, hu, fun k hk => (hut k (hQ k hk)).trans (htw k hk)⟩
  · rintro ⟨u, hu, huw⟩
    obtain ⟨t, ht, htu⟩ := (key u).2 ⟨u, hu, fun _ _ => rfl⟩
    exact ⟨t, ht, fun k hk => (htu k (hQ k hk)).trans (huw k hk)⟩

omit [DecidableEq V] in
theorem exists_injOn_extension [Fintype V] {f : K → V} {A B : Finset K} (hAB : A ⊆ B) (hB : B.card ≤ Fintype.card V)
    (hf : Set.InjOn f A) : ∃ g : K → V, Set.InjOn g B ∧ ∀ k ∈ A, g k = f k := by
  classical
  obtain ⟨e⟩ : Nonempty (↥(B \ A) ↪ ↥(A.image f)ᶜ) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_image_of_injOn hf,
      Finset.card_sdiff_of_subset hAB]
    omega
  have he x : ∀ a ∈ A, f a ≠ e x := fun a ha h => Finset.mem_compl.1 (e x).2 (Finset.mem_image.2 ⟨a, ha, h⟩)
  refine ⟨fun k => if h : k ∈ B \ A then e ⟨k, h⟩ else f k, fun a ha b hb hab => ?_, fun k hk => by simp [hk]⟩
  rw [Finset.mem_coe] at ha hb
  by_cases ha' : a ∈ A <;> by_cases hb' : b ∈ A <;>
    simp only [Finset.mem_sdiff, ha, hb, ha', hb', not_true, not_false_eq_true,
    and_self, and_false, dite_true, dite_false] at hab
  · exact hf ha' hb' hab
  · exact absurd hab (he _ a ha')
  · exact absurd hab.symm (he _ b hb')
  · exact Subtype.mk.inj (e.injective (Subtype.ext hab))

theorem distinct_fullJoin_nonempty [Fintype V] (d : K → V) (T : RelTree K V) (hT : T.RunningIntersection)
    (hk : ∀ S ∈ T.schemas, S.toFinset.card ≤ Fintype.card V) {rel : List K → List (K → V)}
    (hrel : ∀ S u, (∃ t ∈ rel S, ∀ k ∈ S, t k = u k) ↔ Set.InjOn u {k | k ∈ S}) :
    (T.withRelations rel).FullJoin.Nonempty := by
  have ext {P S : List K} {tp : K → V} (hS : S.toFinset.card ≤ Fintype.card V) (htp : Set.InjOn tp {k | k ∈ P}) :
      ∃ t ∈ rel S, Set.InjOn t {k | k ∈ S} ∧ shared P S tp t = true := by
    obtain ⟨u, hu, hut⟩ := exists_injOn_extension (f := tp) (A := P.toFinset ∩ S.toFinset) Finset.inter_subset_right hS
      (htp.mono fun k hk => by simp_all)
    obtain ⟨t, ht, htu⟩ := (hrel S u).2 (by simpa using hu)
    exact ⟨t, ht, (hrel S t).1 ⟨t, ht, fun _ _ => rfl⟩,
      shared_iff.2 fun k h1 h2 => ((htu k h2).trans (hut k (by simp [h1, h2]))).symm⟩
  have fits : ∀ (F : RelForest K V) (P : List K) (tp : K → V), (∀ S ∈ F.schemas, S.toFinset.card ≤ Fintype.card V) →
      Set.InjOn tp {k | k ∈ P} → ∃ l, ((relaxF rel (fun _ _ => true) F).toForest P).Fits tp l := by
    intro F
    induction F with
    | nil => exact fun _ _ _ _ => ⟨.nil, trivial⟩
    | cons S R kids rest ih1 ih2 =>
      intro P tp h htp
      simp only [RelForest.schemas, List.forall_mem_cons, List.forall_mem_append] at h
      obtain ⟨t, ht, hti, hs⟩ := ext h.1 htp
      obtain ⟨l1, h1⟩ := ih1 S t h.2.1 hti
      obtain ⟨l2, h2⟩ := ih2 P tp h.2.2 htp
      exact ⟨.cons t l1 l2, ht, hs, h1, h2⟩
  rw [RelTree.schemas, List.forall_mem_cons] at hk
  obtain ⟨t, ht, hti, -⟩ := ext (P := []) (tp := d) hk.1 (by simp)
  obtain ⟨l, hl⟩ := fits T.kids T.S t hk.2 hti
  exact ⟨_, (RelTree.fullJoin_of_fits d _ ((relax_runningIntersection_iff rel (fun _ => true) T).2 hT) (t, l)
    ⟨ht, hl⟩).1⟩

end Cascade.JoinTree
