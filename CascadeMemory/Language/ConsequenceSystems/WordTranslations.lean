import CascadeMemory.Language.ConsequenceSystems.ConvexGeometry

/-!
# Word translations between arbitrary words and single facts

Pairwise disjoint words carry anti-exchange back when the target has finitely many facts
(`WordRep.antiExchange_of_disjoint`), but not always from an infinite target
(`disjoint_words_not_reflect_antiExchange_infinite`), and they do not always carry back the absence of triangles
(`disjoint_words_not_reflect_triangle_free`).  Words of at most one fact are exactly those under which every deletion
of facts from a translated set is the translation of a deletion (`words_subsingleton_iff_deletions_lift`).  Words are
single facts exactly when, besides, none is empty (`words_singleton_iff_nonempty_and_deletions_lift`).  A word
representation gives an empty word only to a fact that follows from nothing (`WordRep.nonempty`): identification of a
single handle with itself is represented in reachability by the empty word, deletions lift, and no translation of facts
to single facts exists (`deletions_lift_not_elementwise`).  The cuts separating two handles are words that represent
identification in a free system (`wordRep_ident_cuts`).
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set Function Relation

variable {E E' : Type*} {cl : Set E → Set E} {cl' : Set E' → Set E'} {ψ : E → Set E'}

theorem WordRep.antiExchange_of_disjoint [Finite E'] (hψ : WordRep cl cl' ψ) (hcl : IsConsequence cl')
    (h : AntiExchange cl') (hd : Pairwise (Disjoint on ψ)) : AntiExchange cl := by
  intro S e f hne he hf hfe hef
  rw [hψ, biUnion_insert] at hfe hef
  rw [hψ] at he
  set W := ⋃ s ∈ S, ψ s
  have heq : cl' (ψ e ∪ W) = cl' (ψ f ∪ W) :=
    (hcl.subset_iff.2 (union_subset hef (subset_union_right.trans (hcl.ext _)))).antisymm
      (hcl.subset_iff.2 (union_subset hfe (subset_union_right.trans (hcl.ext _))))
  have := (antiExchange_iff_cl_inter_eq hcl).1 h _ _ heq
  rw [← inter_union_distrib_right, (hd hne).inter_eq, empty_union] at this
  exact he (this ▸ subset_union_left.trans (hcl.ext _))

theorem disjoint_words_not_reflect_antiExchange_infinite :
    ∃ (cl : Set Bool → Set Bool) (ψ : Bool → Set ℕ), IsConsequence cl ∧ ¬ AntiExchange cl ∧
      AntiExchange (fun S => (lowerClosure S : Set ℕ)) ∧ Pairwise (Disjoint on ψ) ∧
      WordRep cl (fun S => (lowerClosure S : Set ℕ)) ψ := by
  let cl : Set Bool → Set Bool := fun S => {_e | S.Nonempty}
  let ψ : Bool → Set ℕ := fun b => {n | n % 2 = b.toNat}
  refine ⟨cl, ψ, ⟨fun S x hx => ⟨x, hx⟩, fun h x hx => Nonempty.mono h hx, fun S => ?_⟩, fun h => ?_,
    Require.antiExchange_of_partialOrder, fun a b hab => ?_, fun S e => ?_⟩
  · ext x
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x, h⟩⟩
  · exact h ∅ true false (by decide) (fun h => h.ne_empty rfl) (fun h => h.ne_empty rfl)
      (insert_nonempty _ _) (insert_nonempty _ _)
  · rw [onFun, disjoint_left]
    intro n (h1 : _ = _) (h2 : _ = _)
    revert hab h1 h2
    cases a <;> cases b <;> simp
  · constructor
    · rintro ⟨s, hs⟩ n -
      refine ⟨2 * n + s.toNat, mem_biUnion hs ?_, by omega⟩
      show (2 * n + s.toNat) % 2 = s.toNat
      cases s <;> simp
    · intro h
      obtain ⟨n, hn, -⟩ := h (show e.toNat ∈ ψ e by cases e <;> rfl)
      obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 hn
      exact ⟨s, hs⟩

theorem disjoint_words_not_reflect_triangle_free :
    ∃ (p : Fin 3 → Fin 3 × Fin 3) (cl : Set (Fin 3) → Set (Fin 3)),
      cl = (fun S => p ⁻¹' Ident.cl (p '' S)) ∧ IsConsequence cl ∧
      Pairwise (Disjoint on (identWord ∘ p)) ∧ (∀ i, (identWord (p i)).ncard = 2) ∧
      WordRep cl Reach.cl (identWord ∘ p) ∧
      Triangle cl 0 1 2 ∧ ∀ e f g, ¬ Triangle (Reach.cl (V := Fin 3)) e f g := by
  let p : Fin 3 → Fin 3 × Fin 3 := ![(0, 2), (0, 1), (1, 2)]
  have hw : ∀ i, identWord (p i) = {p i, (p i).swap} := by
    intro i
    have : (p i).1 ≠ (p i).2 := by fin_cases i <;> decide
    ext q
    simp [identWord, this]
  have hT := Ident.triangle (V := Fin 3) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  refine ⟨p, _, rfl, ⟨fun S x hx => Ident.isConsequence.ext _ (mem_image_of_mem p hx),
    fun h x hx => Ident.isConsequence.mono (image_mono h) hx, fun S => ?_⟩, ?_, ?_, ?_, ?_, Reach.no_triangle⟩
  · refine Subset.antisymm (fun x hx => ?_) fun x hx => Ident.isConsequence.ext _ (mem_image_of_mem p hx)
    exact Ident.isConsequence.subset_iff.2 (image_preimage_subset _ _) hx
  · intro i j hij
    simp only [onFun, comp_apply, hw, disjoint_left, mem_insert_iff, mem_singleton_iff]
    revert i j
    decide
  · intro i
    rw [hw, ncard_pair]
    fin_cases i <;> decide
  · intro S e
    refine (wordRep_ident_reach (p '' S) (p e)).trans ?_
    rw [biUnion_image]
    rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hT
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp only [mem_preimage, image_insert_eq, image_singleton]
    exacts [h1, h2, h3, h4]

theorem words_subsingleton_iff_deletions_lift :
    (∀ e, (ψ e).Subsingleton) ↔
      ∀ (S : Set E) (T : Set E'), T ⊆ ⋃ s ∈ S, ψ s → ∃ S' ⊆ S, T = ⋃ s ∈ S', ψ s := by
  constructor
  · refine fun h S T hT => ⟨{s ∈ S | ψ s ⊆ T}, sep_subset _ _, Subset.antisymm (fun x hx => ?_)
      (iUnion₂_subset fun s hs => hs.2)⟩
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hT hx)
    exact mem_biUnion ⟨hs, fun y hy => h s hxs hy ▸ hx⟩ hxs
  · intro h e x hx y hy
    obtain ⟨S', hS', hx'⟩ := h {e} {x} (by simpa using hx)
    obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 (hx' ▸ mem_singleton x)
    obtain rfl : s = e := hS' hs
    have : y ∈ ({x} : Set E') := hx' ▸ mem_biUnion hs hy
    exact this.symm

theorem words_singleton_iff_nonempty_and_deletions_lift :
    (∃ φ : E → E', ∀ e, ψ e = {φ e}) ↔ (∀ e, (ψ e).Nonempty) ∧
      ∀ (S : Set E) (T : Set E'), T ⊆ ⋃ s ∈ S, ψ s → ∃ S' ⊆ S, T = ⋃ s ∈ S', ψ s := by
  rw [← words_subsingleton_iff_deletions_lift, ← forall_and]
  exact Classical.skolem.symm.trans (forall_congr' fun _ => exists_eq_singleton_iff_nonempty_subsingleton)

theorem WordRep.nonempty (hψ : WordRep cl cl' ψ) {e : E} (he : e ∉ cl ∅) : (ψ e).Nonempty :=
  nonempty_iff_ne_empty.2 fun h => he ((hψ ∅ e).2 (h ▸ empty_subset _))

theorem deletions_lift_not_elementwise :
    ∃ ψ : Unit × Unit → Set (Unit × Unit), WordRep Ident.cl Reach.cl ψ ∧
      (∀ (S T : Set (Unit × Unit)), T ⊆ ⋃ s ∈ S, ψ s → ∃ S' ⊆ S, T = ⋃ s ∈ S', ψ s) ∧
      ¬ ∃ φ : Unit × Unit → Unit × Unit, ∀ (S : Set (Unit × Unit)) (e : Unit × Unit),
        e ∈ Ident.cl S ↔ φ e ∈ Reach.cl (φ '' S) :=
  ⟨fun _ => ∅, fun _ _ => ⟨fun _ => empty_subset _, fun _ => .refl _⟩,
    words_subsingleton_iff_deletions_lift.1 fun _ => subsingleton_empty,
    fun ⟨φ, hφ⟩ => no_map_ident_reach_one () φ hφ⟩

theorem wordRep_ident_cuts {V : Type*} :
    WordRep (Ident.cl (V := V)) (free (Set V)) (fun p => {A | ¬ (p.1 ∈ A ↔ p.2 ∈ A)}) := by
  rintro S ⟨x, y⟩
  constructor
  · intro h A hA
    by_contra hn
    simp only [free, mem_iUnion₂, mem_ofPred_eq, not_exists, not_not] at hn
    exact hA ((show Equivalence fun x y => (x ∈ A ↔ y ∈ A) from
      ⟨fun _ => .rfl, .symm, .trans⟩).eqvGen_iff.1 (EqvGen.mono (fun a b hab => hn (a, b) hab) _ _ h))
  · intro h
    by_contra hxy
    obtain ⟨⟨a, b⟩, hs, hab⟩ := mem_iUnion₂.1 (h (show {z | EqvGen (pairRel S) x z} ∈ _ from
      fun hi => hxy (hi.1 (.refl x))))
    have r : EqvGen (pairRel S) a b := .rel _ _ hs
    exact hab ⟨fun h => .trans _ _ _ h r, fun h => .trans _ _ _ h (.symm _ _ r)⟩

end Cascade.Language.ConsequenceSystems
