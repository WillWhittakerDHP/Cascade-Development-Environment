import CascadeMemory.Language.ConsequenceSystems.ElementaryChanges

/-!
# Lattice maps from the identifications of a carrier

A map from the identifications of a carrier to a lattice that preserves merge and common refinement, and gives two
different identifications one value, gives every pair identification the value of no identification
(`map_pair_eq_of_map_eq`).  So on a finite carrier it is injective or constant (`injective_or_constant`): the lattice of
partitions of a finite set is simple, in particular that of three handles, `M₃` (`fin_three_lattice`). Into a
distributive lattice, given three distinct handles, it gives every pair identification the value of no identification
(`map_pair_of_distrib`), and it is constant, on infinite carriers too (`constant_of_distrib`).

Extending an identification along an injection by singletons is Mathlib's `Setoid.map` (`Setoid.coe_map_of_ker_le`). It
is injective (`Setoid.comap_map_eq`) and carries merge to merge (`Setoid.gc_map_comap`); `map_inf` adds common
refinement, so the partitions of three handles embed as a lattice in those of any carrier that contains them.
-/

set_option autoImplicit false

namespace Cascade.Language.Identifications.DistributiveEncoding

open ConsequenceSystems.ElementaryChanges (pairSetoid_le_iff)

variable {α β L D : Type*} [Lattice L] [DistribLattice D]

theorem map_pair_eq_of_map_eq {φ : Setoid α → L} (hjoin : ∀ r s, φ (r ⊔ s) = φ r ⊔ φ s)
    (hmeet : ∀ r s, φ (r ⊓ s) = φ r ⊓ φ s) {r s : Setoid α} (h : φ r = φ s) (hne : r ≠ s) (a b : α) :
    φ (pairSetoid a b) = φ ⊥ := by
  have pair_comm : ∀ a b : α, pairSetoid a b = pairSetoid b a := fun a b =>
    le_antisymm (pairSetoid_le_iff.2 (Setoid.symm' _ (pair_rel b a)))
      (pairSetoid_le_iff.2 (Setoid.symm' _ (pair_rel a b)))
  -- one pair collapses
  obtain ⟨a₀, b₀, h₀, hab⟩ : ∃ a b, φ (pairSetoid a b) = φ ⊥ ∧ a ≠ b := by
    wlog hrs : ¬ r ≤ s generalizing r s
    · exact this h.symm hne.symm fun hsr => hne ((not_not.1 hrs).antisymm hsr)
    obtain ⟨a, b, hr, hs⟩ : ∃ a b, r a b ∧ ¬ s a b := by
      by_contra hn; push Not at hn; exact hrs fun x y => hn x y
    refine ⟨a, b, ?_, fun e => hs (e ▸ s.refl' a)⟩
    have : s ⊓ pairSetoid a b = ⊥ := le_bot_iff.1 fun x y hxy => by
      rcases hxy.2 with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [e, (hs hxy.1).elim, (hs (s.symm' hxy.1)).elim]
    rw [← this, hmeet, ← h, ← hmeet, inf_eq_right.2 (pairSetoid_le_iff.2 hr)]
  -- and takes with it every pair that shares a handle
  have step : ∀ {a b c : α}, a ≠ b → φ (pairSetoid a b) = φ ⊥ → φ (pairSetoid a c) = φ ⊥ := fun {a b c} hab h => by
    by_cases hbc : b = c
    · exact hbc ▸ h
    have h1 : pairSetoid a c ≤ pairSetoid a b ⊔ pairSetoid b c := pairSetoid_le_iff.2 <|
      Setoid.trans' _ ((le_sup_left : pairSetoid a b ≤ _) (pair_rel a b))
        ((le_sup_right : pairSetoid b c ≤ _) (pair_rel b c))
    have h2 : pairSetoid b c ⊓ pairSetoid a c = ⊥ := le_bot_iff.1 (pair_inf_le_diag fun x y h1 h2 => by aesop)
    rw [← inf_eq_right.2 h1, hmeet, hjoin, h, ← hjoin, bot_sup_eq, ← hmeet, h2]
  by_cases ha : a = b
  · exact congrArg φ (le_bot_iff.1 (pairSetoid_le_iff.2 ha))
  by_cases e : a₀ = a
  · exact step (e ▸ hab) (e ▸ h₀)
  · exact step (Ne.symm e) (pair_comm a₀ a ▸ step hab h₀)

theorem injective_or_constant [Finite α] {φ : Setoid α → L} (hjoin : ∀ r s, φ (r ⊔ s) = φ r ⊔ φ s)
    (hmeet : ∀ r s, φ (r ⊓ s) = φ r ⊓ φ s) : Function.Injective φ ∨ ∀ r s, φ r = φ s := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨r, s, h, hne⟩ := hn
  suffices ∀ r, φ r = φ ⊥ from fun r s => (this r).trans (this s).symm
  intro r
  have hr : r = ⨆ x ∈ {x : α × α | r x.1 x.2}, pairSetoid x.1 x.2 := le_antisymm
    (fun x y h => le_iSup₂ (f := fun (x : α × α) (_ : x ∈ {x | r x.1 x.2}) => pairSetoid x.1 x.2)
      (x, y) h (pair_rel x y))
    (iSup₂_le fun _ h => pairSetoid_le_iff.2 h)
  rw [hr]
  generalize {x : α × α | r x.1 x.2} = T
  induction T, T.toFinite using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih => rw [iSup_insert, hjoin, ih, map_pair_eq_of_map_eq hjoin hmeet h hne, sup_idem]

theorem map_pair_of_distrib {φ : Setoid α → D} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hjoin : ∀ r s, φ (r ⊔ s) = φ r ⊔ φ s) (hmeet : ∀ r s, φ (r ⊓ s) = φ r ⊓ φ s) (x y : α) :
    φ (pairSetoid x y) = φ ⊥ :=
  map_pair_eq_of_map_eq hjoin hmeet (by rw [hmeet, hjoin, hjoin, hmeet, hmeet, inf_sup_left])
    (not_distrib hab hbc hac) x y

theorem constant_of_distrib {φ : Setoid α → D} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hjoin : ∀ r s, φ (r ⊔ s) = φ r ⊔ φ s) (hmeet : ∀ r s, φ (r ⊓ s) = φ r ⊓ φ s) (r s : Setoid α) : φ r = φ s := by
  cases finite_or_infinite α with
  | inl _ =>
    exact (injective_or_constant hjoin hmeet).resolve_left
      (fun h => no_distributive_encoding hab hbc hac φ h hjoin hmeet) r s
  | inr _ =>
  have mono : ∀ {r s}, r ≤ s → φ r ≤ φ s := fun {r s} h => by
    rw [← sup_eq_right, ← hjoin, sup_eq_right.2 h]
  -- on `G × G`, equality of first coordinates, of second coordinates and of differences: any two meet in
  -- `⊥` and join to `⊤`
  suffices h : φ ⊤ = φ ⊥ by
    have k : ∀ r, φ r = φ ⊥ := fun r => le_antisymm (h ▸ mono le_top) (mono bot_le)
    rw [k, k s]
  let G := α →₀ ℤ
  have e : α ≃ G × G := by
    have h1 : Cardinal.mk G = Cardinal.mk α := by simp [G]
    have : Cardinal.mk (G × G) = Cardinal.mk α := by
      rw [Cardinal.mk_prod]; simp only [Cardinal.lift_id, h1]; exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)
    exact (Cardinal.eq.1 this).some.symm
  let R := Setoid.ker fun x => (e x).1
  let C := Setoid.ker fun x => (e x).2
  let L := Setoid.ker fun x => (e x).1 - (e x).2
  have bots : R ⊓ C = ⊥ ∧ R ⊓ L = ⊥ ∧ C ⊓ L = ⊥ := by
    refine ⟨?_, ?_, ?_⟩ <;> refine le_bot_iff.1 fun x y h => e.injective ?_ <;>
      obtain ⟨h1, h2⟩ := h <;> simp only [R, C, L, Setoid.ker_def] at h1 h2 <;> ext1 <;> simp_all
  have join : ∀ {A B : Setoid α}, (∀ x y, ∃ z, A x z ∧ B z y) → A ⊔ B = ⊤ := fun {A B} h =>
    top_le_iff.1 fun x y _ => by
      obtain ⟨z, h1, h2⟩ := h x y
      exact Setoid.trans' _ ((le_sup_left : A ≤ _) h1) ((le_sup_right : B ≤ _) h2)
  have hRC : R ⊔ C = ⊤ := join fun x y => ⟨e.symm ((e x).1, (e y).2), by simp [R, C, Setoid.ker_def]⟩
  have hCL : C ⊔ L = ⊤ := join fun x y =>
    ⟨e.symm ((e y).1 - (e y).2 + (e x).2, (e x).2), by simp [L, C, Setoid.ker_def]⟩
  have hRL : R ⊔ L = ⊤ := join fun x y =>
    ⟨e.symm ((e x).1, (e x).1 - ((e y).1 - (e y).2)), by simp [L, R, Setoid.ker_def]⟩
  have hR : φ R = φ ⊥ := by
    rw [← inf_top_eq R, ← hCL, hmeet, hjoin, inf_sup_left, ← hmeet, ← hmeet, bots.1, bots.2.1, sup_idem]
  have hC : φ C = φ ⊥ := by
    rw [← inf_top_eq C, ← hRL, hmeet, hjoin, inf_sup_left, ← hmeet, ← hmeet, inf_comm C R, bots.1, bots.2.2, sup_idem]
  rw [← hRC, hjoin, hR, hC, sup_idem]

theorem fin_three_lattice : let P : Fin 3 → Setoid (Fin 3) := fun i => pairSetoid (i + 1) (i + 2)
    (∀ r, r = ⊥ ∨ r = ⊤ ∨ ∃ i, r = P i) ∧ (∀ i, P i ≠ ⊥) ∧ ∀ i j, i ≠ j → P i ⊓ P j = ⊥ ∧ P i ⊔ P j = ⊤ := by
  intro P
  have top : ∀ (r : Setoid (Fin 3)) i j, i ≠ j → r (i + 1) (i + 2) → r (j + 1) (j + 2) → r = ⊤ := by
    intro r i j hij hi hj
    have hr := r.refl'
    have hs := @r.symm'
    have ht := @r.trans'
    refine top_le_iff.1 fun x y _ => ?_
    fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;> simp at hij hi hj ⊢ <;> grind
  refine ⟨fun r => ?_, fun i h => ?_, fun i j hij => ⟨le_bot_iff.1 (pair_inf_le_diag ?_),
    top _ i j hij ((le_sup_left : P i ≤ _) (pair_rel _ _)) ((le_sup_right : P j ≤ _) (pair_rel _ _))⟩⟩
  · by_cases hb : ∃ i, r (i + 1) (i + 2)
    · obtain ⟨i, hi⟩ := hb
      by_cases ht : ∃ j, i ≠ j ∧ r (j + 1) (j + 2)
      · obtain ⟨j, hij, hj⟩ := ht
        exact .inr (.inl (top r i j hij hi hj))
      · refine .inr (.inr ⟨i, le_antisymm (fun x y h => ?_) (pairSetoid_le_iff.2 hi)⟩)
        have key : ∀ i x y : Fin 3, (x = y ∨ (x = i + 1 ∧ y = i + 2) ∨ (x = i + 2 ∧ y = i + 1)) ∨
            ∃ j, i ≠ j ∧ ((x = j + 1 ∧ y = j + 2) ∨ (x = j + 2 ∧ y = j + 1)) := by decide
        rcases key i x y with h' | ⟨j, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [h', (ht ⟨j, hij, h⟩).elim, (ht ⟨j, hij, r.symm' h⟩).elim]
    · refine .inl (le_bot_iff.1 fun x y h => ?_)
      have key : ∀ x y : Fin 3, x = y ∨ ∃ i, (x = i + 1 ∧ y = i + 2) ∨ (x = i + 2 ∧ y = i + 1) := by decide
      rcases key x y with h' | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [h', (hb ⟨i, h⟩).elim, (hb ⟨i, r.symm' h⟩).elim]
  · have : i + 1 = i + 2 := (h ▸ pair_rel _ _ : (⊥ : Setoid (Fin 3)) (i + 1) (i + 2))
    clear h; revert i; decide
  · revert i j; decide

theorem map_inf {f : α → β} (hf : f.Injective) (r s : Setoid α) : (r ⊓ s).map f = r.map f ⊓ s.map f := by
  have hk : ∀ t : Setoid α, Setoid.ker f ≤ t := fun t => Setoid.ker_eq_bot_iff.2 hf ▸ bot_le
  ext x y
  rw [Setoid.inf_iff_and]
  simp only [Setoid.coe_map_of_ker_le _ f (hk _), Pi.sup_apply, sup_Prop_eq, Relation.Map]
  constructor
  · rintro (⟨a, b, h, rfl, rfl⟩ | rfl)
    exacts [⟨.inl ⟨a, b, h.1, rfl, rfl⟩, .inl ⟨a, b, h.2, rfl, rfl⟩⟩, ⟨.inr rfl, .inr rfl⟩]
  · rintro ⟨⟨a, b, h, rfl, rfl⟩ | rfl, ⟨a', b', h', e, e'⟩ | h'⟩
    exacts [.inl ⟨a, b, ⟨h, hf e ▸ hf e' ▸ h'⟩, rfl, rfl⟩, .inr h', .inr rfl, .inr rfl]

end Cascade.Language.Identifications.DistributiveEncoding
