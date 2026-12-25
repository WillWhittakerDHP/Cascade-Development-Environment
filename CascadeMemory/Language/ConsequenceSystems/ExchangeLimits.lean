import CascadeMemory.Language.ConsequenceSystems.Exchange

/-!
# Limits of the transfer theorems for exchange and anti-exchange

1. No map satisfies the elementwise iff from a system with a fact in `cl ∅` into one with `cl' ∅ = ∅`
   (`no_map_of_cl_empty`).  Identification puts every loop in `cl ∅`, while `Reach.cl` (`TransGen`) and `lowerClosure`
   (requirement) put nothing there; hence from identification on any nonempty handle type no map, injective or not,
   satisfies the iff into either (`no_map_ident_reach_one`, `no_map_ident_require_one`).
2. With reflexive reachability (`ReflTransGen`) loops do lie in `cl ∅`.  It has no triangles (`ReachR.no_triangle`).
3. Exchange transfers backward along any iff-map (`exchange_of_iff`); anti-exchange does not without injectivity
   (`antiExchange_needs_inj`).
4. Exchange is not determined by the order of the closed sets: `sq` fails it, and its four closed sets are ordered by
   inclusion like those of the free system on two facts (`sq_closed`, `sq_not_exchange`).  It
   fails whenever the closed sets form a chain of three (`not_exchange_of_three_chain`).
5. Every requirement system (any preorder) is triangle-free (`Require.no_triangle`).  In reachability the closure of one
   arc is that arc (`Reach.cl_singleton`), so no requirement system with `b ≤ a`, `b ≠ a` embeds elementwise into it
   (`no_embedding_require_reach`).
6. After contraction by one arc, reachability has a triangle (`contr_triangle`).
7. The principal lower sets are words that represent requirement on any preorder in a free system
   (`Require.wordRep_free`).  On two facts they have at most two letters, and requirement fails exchange
   (`not_exchange_require_fin2`).
-/

namespace Cascade.Language.ConsequenceSystems

open Set Function Relation ConsequenceSystems

/-! ## 1. Loops -/

theorem Reach.cl_empty {W : Type*} : Reach.cl (∅ : Set (W × W)) = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨⟨w, hw⟩, -⟩ := Reach.endpoints (S := (∅ : Set (W × W))) h
  exact hw

theorem Ident.loop_mem_cl_empty {V : Type*} (a : V) : (a, a) ∈ Ident.cl (∅ : Set (V × V)) :=
  (EqvGen.refl a : EqvGen _ a a)

theorem no_map_of_cl_empty {E F : Type*} {cl : Set E → Set E} {cl' : Set F → Set F} {e : E} (he : e ∈ cl ∅)
    (h0 : cl' ∅ = ∅) (φ : E → F) : ¬ ∀ (S : Set E) (e : E), e ∈ cl S ↔ φ e ∈ cl' (φ '' S) := fun hφ => by
  simpa [h0] using (hφ ∅ e).1 he

theorem no_map_ident_reach_one {V W : Type*} (a : V) (φ : V × V → W × W)
    (hφ : ∀ (S : Set (V × V)) (e : V × V), e ∈ Ident.cl S ↔ φ e ∈ Reach.cl (φ '' S)) :
    False :=
  no_map_of_cl_empty (Ident.loop_mem_cl_empty a) Reach.cl_empty φ hφ

theorem no_map_ident_require_one {V W : Type*} [Preorder W] (a : V) (φ : V × V → W)
    (hφ : ∀ (S : Set (V × V)) (e : V × V), e ∈ Ident.cl S ↔ φ e ∈ (lowerClosure (φ '' S) : Set W)) :
    False :=
  no_map_of_cl_empty (cl' := fun S => (lowerClosure S : Set W)) (Ident.loop_mem_cl_empty a) (by simp) φ hφ

/-! ## 2. Reflexive reachability -/

namespace ReachR

variable {V : Type*}

/-- Reachability with paths of length zero (as in `Cascade.Form.Graph.DirectedReach.reach`). -/
def cl (S : Set (V × V)) : Set (V × V) := {p | ReflTransGen (pairRel S) p.1 p.2}

theorem loop_mem (S : Set (V × V)) (a : V) : (a, a) ∈ cl S := ReflTransGen.refl

theorem mem_iff {S : Set (V × V)} {x y : V} (hxy : x ≠ y) :
    (x, y) ∈ cl S ↔ (x, y) ∈ Reach.cl S := by
  show ReflTransGen _ x y ↔ TransGen _ x y
  rw [reflTransGen_iff_eq_or_transGen]
  exact ⟨fun h => h.resolve_left (Ne.symm hxy), Or.inr⟩

theorem drop_loop {S : Set (V × V)} {u x y : V}
    (h : TransGen (pairRel (insert (u, u) S)) x y) : ReflTransGen (pairRel S) x y := by
  induction h with
  | single h' =>
    rcases h' with h' | h'
    · simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .refl
    · exact .single h'
  | tail _ h' ih =>
    rcases h' with h' | h'
    · simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact ih
    · exact ih.tail h'

theorem no_triangle (e f g : V × V) : ¬ Triangle (cl (V := V)) e f g := by
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨p, q⟩ := e
  have hpq : p ≠ q := fun h => h2 (h ▸ loop_mem _ _)
  rw [mem_iff hpq] at h1 h2 h3
  obtain ⟨f1, f2⟩ := f
  by_cases hf : f1 = f2
  · subst hf
    apply h3
    have := drop_loop (S := {g}) (u := f1) (x := p) (y := q) h1
    exact (mem_iff hpq).1 this
  · rw [mem_iff hf] at h4
    exact Reach.no_triangle_aux h1 h2 h3 h4

end ReachR

/-! ## 3. Injectivity and the transfer theorems -/

open Classical in
/-- The parallel pair on `Bool`: everything follows from any nonempty set. -/
noncomputable def par (S : Set Bool) : Set Bool := if S.Nonempty then univ else ∅

theorem not_antiExchange_par : ¬ AntiExchange par := by
  intro h
  refine h ∅ true false (by decide) (by simp [par]) (by simp [par]) (by simp [par]) ?_
  simp [par]

theorem antiExchange_needs_inj :
    (∀ (S : Set Bool) (e : Bool), e ∈ par S ↔ (fun _ => ()) e ∈ free Unit ((fun _ => ()) '' S))
    ∧ AntiExchange (free Unit) ∧ ¬ AntiExchange par := by
  refine ⟨?_, free_antiExchange, not_antiExchange_par⟩
  intro S e
  by_cases hS : S.Nonempty
  · simp [par, hS, free]
  · rw [not_nonempty_iff_eq_empty] at hS
    subst hS
    simp [par, free]

/-! ## 4. Exchange and the lattice of closed sets -/

theorem atom_of_exchange {E : Type*} {cl : Set E → Set E} (hcl : IsConsequence cl)
    (hx : Exchange cl) {x : E} (_hx0 : x ∉ cl ∅) {C : Set E} (hC : cl C = C)
    (h0 : cl ∅ ⊆ C) (h1 : C ⊆ cl {x}) : C = cl ∅ ∨ C = cl {x} := by
  by_cases hsub : C ⊆ cl ∅
  · exact Or.inl (le_antisymm hsub h0)
  · right
    obtain ⟨y, hyC, hy0⟩ := not_subset.1 hsub
    refine le_antisymm h1 ?_
    have hy : y ∈ cl (insert x ∅) := by simpa using h1 hyC
    have hxy : x ∈ cl (insert y ∅) := hx ∅ x y hy hy0
    have : cl {y} ⊆ C := by
      rw [← hC]; exact hcl.mono (singleton_subset_iff.2 hyC)
    have hxC : x ∈ C := this (by simpa using hxy)
    rw [← hC]; exact hcl.mono (singleton_subset_iff.2 hxC)

theorem not_exchange_of_three_chain {E : Type*} {cl : Set E → Set E} (hcl : IsConsequence cl)
    {A B C : Set E} (hAB : A ⊂ B) (hBC : B ⊂ C)
    (hall : ∀ D, cl D = D ↔ D = A ∨ D = B ∨ D = C) : ¬ Exchange cl := by
  intro hx
  have hA : cl A = A := (hall A).2 (Or.inl rfl)
  have hB : cl B = B := (hall B).2 (Or.inr (Or.inl rfl))
  have hsubA : cl ∅ ⊆ A := by rw [← hA]; exact hcl.mono (empty_subset _)
  have h0 : cl ∅ = A := by
    rcases (hall (cl ∅)).1 (hcl.idem ∅) with h | h | h
    · exact h
    · exfalso; rw [h] at hsubA; exact hAB.2 hsubA
    · exfalso; rw [h] at hsubA; exact hBC.2 (hsubA.trans hAB.1)
  obtain ⟨x, hxC, hxB⟩ := not_subset.1 hBC.2
  have hx0 : x ∉ cl ∅ := fun h => hxB (hAB.1 (h0 ▸ h))
  have hclx : cl {x} = C := by
    rcases (hall (cl {x})).1 (hcl.idem _) with h | h | h
    · exfalso; have := hcl.ext {x} (mem_singleton x); rw [h] at this; exact hxB (hAB.1 this)
    · exfalso; have := hcl.ext {x} (mem_singleton x); rw [h] at this; exact hxB this
    · exact h
  have hB0 : cl ∅ ⊆ B := by rw [h0]; exact hAB.1
  have hB1 : B ⊆ cl {x} := by rw [hclx]; exact hBC.1
  rcases atom_of_exchange hcl hx hx0 hB hB0 hB1 with h | h
  · exact hAB.2 (le_of_eq (by rw [h, h0]))
  · exact hBC.2 (le_of_eq (by rw [h, hclx]))

open Classical in
/-- Four closed sets `∅, {0}, {1}, univ`: fact `2` is equivalent to the pair `0`, `1`. -/
noncomputable def sq (S : Set (Fin 3)) : Set (Fin 3) := if 2 ∈ S ∨ (0 ∈ S ∧ 1 ∈ S) then univ else S

theorem sq_isConsequence : IsConsequence sq where
  ext S := by unfold sq; split_ifs <;> simp
  mono {S T} h := by
    unfold sq
    split_ifs with hS hT hT
    · exact subset_rfl
    · exfalso; apply hT
      rcases hS with hS | ⟨h0, h1⟩
      · exact Or.inl (h hS)
      · exact Or.inr ⟨h h0, h h1⟩
    · exact subset_univ _
    · exact h
  idem S := by
    unfold sq
    split_ifs with hS hU <;> simp_all

theorem sq_closed (D : Set (Fin 3)) :
    sq D = D ↔ D = ∅ ∨ D = {0} ∨ D = {1} ∨ D = univ := by
  constructor
  · intro h
    unfold sq at h
    split_ifs at h with hD
    · exact Or.inr (Or.inr (Or.inr h.symm))
    · push_neg at hD
      obtain ⟨h2, h01⟩ := hD
      by_cases h0 : (0 : Fin 3) ∈ D
      · right; left
        ext i; fin_cases i <;> simp_all
      · by_cases h1 : (1 : Fin 3) ∈ D
        · right; right; left
          ext i; fin_cases i <;> simp_all
        · left
          ext i; fin_cases i <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> simp [sq]

theorem sq_not_exchange : ¬ Exchange sq := by
  intro h
  have := h ∅ 2 0 (by simp [sq]) (by simp [sq]) 
  simp [sq] at this

/-! ## 5. Requirement is triangle-free; reachability has singleton principal closures -/

theorem Require.no_triangle {P : Type*} [Preorder P] (e f g : P) :
    ¬ Triangle (fun S => (lowerClosure S : Set (P))) e f g := by
  rintro ⟨⟨s, hs, hes⟩, h2, h3, -⟩
  rcases hs with rfl | hs
  · exact h2 ⟨s, rfl, hes⟩
  · exact h3 ⟨s, hs, hes⟩

theorem Reach.cl_singleton {W : Type*} (p : W × W) : Reach.cl ({p} : Set (W × W)) = {p} := by
  ext ⟨x, y⟩
  constructor
  · intro h
    obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := Reach.endpoints (S := ({p} : Set (W × W))) h
    simp only [mem_singleton_iff] at hw1 hw2 ⊢
    rw [← hw1] at hw2
    simp only [Prod.mk.injEq] at hw2
    rw [← hw1, hw2.2]
  · intro h
    exact Reach.isConsequence.ext _ h

theorem no_embedding_require_reach {P : Type*} [Preorder P] {a b : P} (hba : b ≤ a)
    (hne : b ≠ a) (W : Type*) :
    IsEmpty (ElemEmbedding (fun S => (lowerClosure S : Set (P))) (Reach.cl (V := W))) := by
  refine ⟨fun φ => hne (φ.inj ?_)⟩
  have := (φ.iff {a} b).1 ⟨a, rfl, hba⟩
  rwa [image_singleton, Reach.cl_singleton, mem_singleton_iff] at this

/-! ## 6. Triangles after contraction -/

/-- Contracting reachability on `Fin 3` by the arc `2→1`. -/
def contr (S : Set (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3) := Reach.cl (S ∪ {(2, 1)})

theorem contr_isConsequence : IsConsequence contr where
  ext S := (subset_union_left).trans (Reach.isConsequence.ext _)
  mono h := Reach.isConsequence.mono (union_subset_union_left _ h)
  idem S := by
    apply le_antisymm
    · unfold contr
      conv_rhs => rw [← Reach.isConsequence.idem (S ∪ {(2, 1)})]
      exact Reach.isConsequence.mono (union_subset subset_rfl
        ((subset_union_right).trans (Reach.isConsequence.ext _)))
    · exact Reach.isConsequence.mono
        (union_subset_union_left _ (subset_union_left.trans (Reach.isConsequence.ext _)))

theorem contr_triangle : Triangle contr (0, 2) (0, 1) (1, 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show TransGen _ 0 2
    exact (TransGen.single (show pairRel _ (0 : Fin 3) 1 by simp [pairRel])).tail
      (show pairRel _ (1 : Fin 3) 2 by simp [pairRel])
  · intro h
    obtain ⟨-, w, hw⟩ := Reach.endpoints (S := ({(0, 1)} ∪ {(2, 1)} : Set (Fin 3 × Fin 3)))
      (x := 0) (y := 2) h
    simp at hw
  · intro h
    obtain ⟨⟨w, hw⟩, -⟩ := Reach.endpoints (S := ({(1, 2)} ∪ {(2, 1)} : Set (Fin 3 × Fin 3)))
      (x := 0) (y := 2) h
    simp at hw
  · show TransGen _ 0 1
    exact (TransGen.single (show pairRel _ (0 : Fin 3) 2 by simp [pairRel])).tail
      (show pairRel _ (2 : Fin 3) 1 by simp [pairRel])

/-! ## 7. Words for requirement -/

theorem Require.wordRep_free {P : Type*} [Preorder P] :
    WordRep (fun S => (lowerClosure S : Set P)) (free P) Iic := fun S e =>
  ⟨fun ⟨s, hs, h⟩ _ hx => mem_biUnion hs (hx.trans h), fun h => by simpa [free] using h (mem_Iic.2 (le_refl e))⟩

theorem not_exchange_require_fin2 : ¬ Exchange (fun S => (lowerClosure S : Set (Fin 2))) :=
  Require.not_exchange (a := 1) (b := 0) (by decide) (by decide)

end Cascade.Language.ConsequenceSystems
