import CascadeMemory.Form.Splits.Closure.GateTree
import CascadeMemory.Form.Splits.Closure.MinimalCertificates
import CascadeMemory.Form.Splits.FiniteChanges

/-!
# Existence of the canonical alternating tree

If every coordinate is essential and finitely many coordinates fix each verdict, exactly one reduced
`GateTree` presents the criterion (`existsUnique_gateTree`), a form of the Ashenhurst–Curtis or
read-once decomposition.  Finitely many coordinates satisfy the second hypothesis for all value types
(`finiteExclusion_of_finite`).  Coordinates that are not essential can be dropped first (`exists_on_equipped`).

Uniqueness (`GateTree.unique`) needs no finiteness hypothesis.  With infinitely many coordinates some hypothesis is
needed even for a finest splitting (`Counterexamples.Infinite.no_finest`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

open Cascade.DutyAssignment.Contribution (Equipped)

variable {ι : Type} {X : ι → Type}

theorem mem_iff_blocks {r : Setoid ι} {C : Set (∀ i, X i)} (h : SplitsS r C) (x : ∀ i, X i) :
    x ∈ C ↔ ∀ k : Quotient r, onBlock k x ∈ onBlock k '' C :=
  ⟨fun hx _ => ⟨x, hx, rfl⟩, fun hx => mem_of_agree h fun k =>
    let ⟨z, hz, e⟩ := hx k
    ⟨z, hz, fun i hi => (congrFun e ⟨i, hi⟩).symm⟩⟩

theorem finiteExclusion_patch {r : Setoid ι} {C : Set (∀ i, X i)} (h : FiniteExclusion C)
    (k : Quotient r) (c : ∀ i, X i) : FiniteExclusion ((patch k · c) ⁻¹' C) := by
  classical
  intro e he
  obtain ⟨F, hF⟩ := h _ he
  refine ⟨F.subtype _, fun e' he' h' => hF _ he' fun i hi => ?_⟩
  by_cases hk : Quotient.mk r i = k
  · simpa [patch, hk] using h' ⟨i, hk⟩ (by simpa using hi)
  · exact (patch_of_ne _ _ hk).trans (patch_of_ne _ _ hk).symm

theorem finiteExclusion_side {C : Set (∀ i, X i)} (h : FiniteExclusion C) (h' : FiniteExclusion Cᶜ)
    (g : Bool) : FiniteExclusion (side g C) ∧ FiniteExclusion (side g C)ᶜ := by
  cases g <;> simp only [side_true, side_false, compl_compl] <;> exact ⟨‹_›, ‹_›⟩

/-- All coordinates are essential and finitely many fix each verdict, but no reduced tree exists. -/
structure Bad (C : Set (∀ i, X i)) : Prop where
  equipped : ∀ i, Equipped Set.univ C i
  pass : FiniteExclusion C
  fail : FiniteExclusion Cᶜ
  no_tree : ¬ ∃ t : GateTree ι X, t.Reduced ∧ t.eval = C

theorem Bad.exists_block {C : Set (∀ i, X i)} (h : Bad C) : ∃ g r, r ≠ ⊤ ∧
    SplitsS r (side g C) ∧ (side g C).Nonempty ∧ ∃ k : Quotient r, Bad (side g (onBlock k '' side g C)) ∧
      ∀ s, SplitsS s (onBlock k '' side g C) → s = ⊤ := by
  obtain ⟨g, s, hs, hs'⟩ : ∃ g s, SplitsS s (side g C) ∧ s ≠ ⊤ := by
    by_contra! hp
    exact h.no_tree ⟨.leaf C, hp, rfl⟩
  have hfe := finiteExclusion_side h.pass h.fail g
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra hι
    exact hs' (Setoid.ext fun i => (hι ⟨i⟩).elim)
  obtain ⟨c, -, hc, -⟩ := equipped_side g (h.equipped i)
  obtain ⟨r, hr⟩ := exists_finest_of_finiteExclusion ⟨c, hc⟩ hfe.1
  have hr' : r ≠ ⊤ := fun e => hs' (top_le_iff.1 (e ▸ hr.2 s hs))
  have hE := mem_iff_blocks hr.1
  have hp (k : Quotient r) {s} : SplitsS s (onBlock k '' side g C) → s = ⊤ :=
    prime_of_isFinest hE ⟨c, hc⟩ hr k
  refine ⟨g, r, hr', hr.1, ⟨c, hc⟩, ?_⟩
  by_contra! hk
  have key (k : Quotient r) : ∃ t : GateTree _ _, t.Reduced ∧ t.eval = side g (onBlock k '' side g C) := by
    by_contra hno
    have he : onBlock k '' side g C = (patch k · c) ⁻¹' side g C :=
      Set.ext fun e => (patch_mem hE hc k e).symm
    have h1 : FiniteExclusion (onBlock k '' side g C) := he ▸ finiteExclusion_patch hfe.1 k c
    have h2 : FiniteExclusion (onBlock k '' side g C)ᶜ := he ▸ finiteExclusion_patch hfe.2 k c
    have h3 := finiteExclusion_side h1 h2 g
    obtain ⟨s, hs, hst⟩ := hk k ⟨fun i => equipped_side g (equipped_block hE
      (fun i => equipped_side g (h.equipped i)) k i),
      h3.1, h3.2, hno⟩
    exact hst (hp k hs)
  choose t ht htC using key
  refine h.no_tree ⟨.node g r t, ⟨hr', fun k => ⟨ht k, fun hg => ?_⟩⟩, ?_⟩
  · have h1 := ht k
    have h2 := htC k
    generalize t k = u at h1 h2 hg
    cases u with
    | leaf => simp [GateTree.gate] at hg
    | node g' r' ch' =>
      obtain rfl : g' = g := by simpa [GateTree.gate] using hg
      exact h1.1 (hp k (by
        rw [← side_side g' (onBlock k '' side g' C), ← h2]
        exact splitsS_of_blocks fun x => mem_side_eval))
  · rw [← side_side g C, ← side_side g (GateTree.eval _)]
    congr 1
    ext x
    rw [mem_side_eval, hE]
    simp only [htC, side_side]

/-- A nested group of coordinates `J` with the residual criterion `D` when the coordinates outside it
have the values given by `ext`. -/
structure Stage (C : Set (∀ i, X i)) : Type 1 where
  J : Type
  e : J → ι
  D : Set (∀ j, X (e j))
  ext : (∀ j, X (e j)) → ∀ i, X i
  ext_e : ∀ z j, ext z (e j) = z j
  ext_off : ∀ z z' i, i ∉ Set.range e → ext z i = ext z' i
  mem : ∀ z, ext z ∈ C ↔ z ∈ D
  bad : Bad D

theorem Stage.next {C : Set (∀ i, X i)} (s : Stage C) : ∃ (s' : Stage C) (g : Bool),
    Set.range s'.e ⊆ Set.range s.e ∧ (∀ w, ∃ z, s'.ext w = s.ext z) ∧
    (∀ z, ∃ z', z' ∉ side g s.D ∧
      ∀ i, (i ∈ Set.range s.e → i ∈ Set.range s'.e) → s.ext z' i = s.ext z i) ∧
    (∃ r, r ≠ ⊤ ∧ SplitsS r (side g s.D)) ∧ ∀ r, SplitsS r (side g s'.D) → r = ⊤ := by
  obtain ⟨g, r, hr, hs, ⟨c, hc⟩, k, hbad, hp⟩ := s.bad.exists_block
  have hE := mem_iff_blocks hs
  refine ⟨⟨{j // Quotient.mk r j = k}, fun j => s.e j.1, side g (onBlock k '' side g s.D),
    fun w => s.ext (patch k w c), fun w j => ?_, fun w w' i hi => ?_, fun w => ?_, hbad⟩, g,
    Set.range_subset_iff.2 fun j => ⟨j.1, rfl⟩, fun w => ⟨_, rfl⟩, fun z => ?_, ⟨r, hr, hs⟩,
    by simpa only [side_side] using hp⟩
  · rw [s.ext_e]; exact congrFun (patch_self k w c) j
  · by_cases h : i ∈ Set.range s.e
    · obtain ⟨j, rfl⟩ := h
      have hj : Quotient.mk r j ≠ k := fun e => hi ⟨⟨j, e⟩, rfl⟩
      rw [s.ext_e, s.ext_e, patch_of_ne _ _ hj, patch_of_ne _ _ hj]
    · exact s.ext_off _ _ _ h
  · have := patch_mem hE hc k w
    rw [s.mem]
    cases g <;> simp only [side, Set.mem_ofPred_eq] at this ⊢ <;> tauto
  · obtain ⟨j, hj⟩ : ∃ j, Quotient.mk r j ≠ k := by
      by_contra! h
      exact hr (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => Quotient.exact ((h a).trans (h b).symm)⟩)
    obtain ⟨_, -, -, u, -, -, hu⟩ := equipped_block hE (fun i => equipped_side g (s.bad.equipped i))
      (Quotient.mk r j) ⟨j, rfl⟩
    refine ⟨patch _ u z, fun h => hu ?_, fun i hi => ?_⟩
    · rw [← patch_self _ u z]; exact (hE _).1 h _
    · by_cases h : i ∈ Set.range s.e
      · obtain ⟨⟨l, hl⟩, rfl⟩ := hi h
        rw [s.ext_e, s.ext_e, patch_of_ne _ _ (by rw [hl]; exact hj.symm)]
      · exact s.ext_off _ _ _ h

theorem not_bad (C : Set (∀ i, X i)) : ¬ Bad C := by
  classical
  intro h
  have next (s : Stage C) := s.next
  choose f g hr ha hc hd hp using next
  let s₀ : Stage C := ⟨ι, id, C, id, fun _ _ => rfl, fun _ _ i hi => (hi ⟨i, rfl⟩).elim,
    fun _ => Iff.rfl, h⟩
  let S (n : ℕ) : Stage C := f^[n] s₀
  have hS n : S (n + 1) = f (S n) := Function.iterate_succ_apply' _ _ _
  have hanti : Antitone fun n => Set.range (S n).e := antitone_nat_of_succ_le fun n => by
    rw [hS]; exact hr _
  have stable {n m : ℕ} (hnm : n ≤ m) : ∀ w w' i, i ∉ Set.range (S n).e → (S m).ext w i = (S n).ext w' i := by
    induction m, hnm using Nat.le_induction with
    | base => exact (S n).ext_off
    | succ m _ ih =>
      rw [hS]
      intro w w' i hi
      obtain ⟨z, hz⟩ := ha (S m) w
      rw [hz, ih z w' i hi]
  obtain ⟨b⟩ : Nonempty (∀ i, X i) := by
    by_contra hb
    have : IsEmpty (∀ i, X i) := not_nonempty_iff.1 hb
    obtain ⟨-, r, hr, -, ⟨c, -⟩, -⟩ := h.exists_block
    exact hb ⟨c⟩
  -- the limit configuration
  let x (i : ι) : X i :=
    if h : ∃ n, i ∉ Set.range (S n).e then (S (Nat.find h)).ext (fun j => b _) i else b i
  have hx n : (S n).ext (fun j => x _) = x := by
    funext i
    by_cases hi : i ∈ Set.range (S n).e
    · obtain ⟨j, rfl⟩ := hi; exact (S n).ext_e _ j
    · have hex : ∃ n, i ∉ Set.range (S n).e := ⟨n, hi⟩
      rw [show x i = _ from dif_pos hex]
      exact stable (Nat.find_min' hex hi) _ _ i (Nat.find_spec hex)
  obtain ⟨F, hF⟩ : ∃ F : Finset ι, ∀ y : ∀ i, X i, (∀ i ∈ F, y i = x i) → (y ∈ C ↔ x ∈ C) := by
    by_cases hxC : x ∈ C
    · obtain ⟨F, hF⟩ := h.fail x (not_not.2 hxC)
      exact ⟨F, fun y hy => iff_of_true (by_contra fun hyC => hF y hyC hy) hxC⟩
    · obtain ⟨F, hF⟩ := h.pass x hxC
      exact ⟨F, fun y hy => iff_of_false (fun hyC => hF y hyC hy) hxC⟩
  let N (i : ι) : ℕ := if h : ∃ n, i ∉ Set.range (S n).e then Nat.find h else 0
  have hN n (hn : F.sup N ≤ n) i (hi : i ∈ F) (h : i ∈ Set.range (S n).e) m : i ∈ Set.range (S m).e := by
    by_contra hm
    have hex : ∃ n, i ∉ Set.range (S n).e := ⟨m, hm⟩
    have : Nat.find hex ≤ F.sup N := by simpa only [N, dif_pos hex] using Finset.le_sup (f := N) hi
    exact Nat.find_spec hex (hanti (this.trans hn) h)
  have key n (hn : F.sup N ≤ n) : x ∈ C ↔ g (S n) = false := by
    obtain ⟨z, hz, hzx⟩ := hc (S n) fun j => x _
    rw [← hF ((S n).ext z) fun i hi => by rw [hzx i fun h => hS n ▸ hN n hn i hi h _, hx], (S n).mem]
    cases hg : g (S n) <;> simpa [side, hg] using hz
  have hg : g (S (F.sup N + 1)) = g (S (F.sup N)) := by
    have := (key _ le_rfl).symm.trans (key _ (Nat.le_succ _))
    cases h3 : g (S (F.sup N)) <;> cases h4 : g (S (F.sup N + 1)) <;> simp_all
  obtain ⟨r, hr, hs⟩ := hd (S (F.sup N + 1))
  have hp' := hp (S (F.sup N))
  rw [← hS, ← hg] at hp'
  exact hr (hp' r hs)

theorem mem_of_eq_on_equipped {C : Set (∀ i, X i)} (hfe : FiniteExclusion C) {x y : ∀ i, X i}
    (h : ∀ i, Equipped Set.univ C i → x i = y i) (hx : x ∈ C) : y ∈ C := by
  classical
  by_contra hy
  obtain ⟨F, hF⟩ := hfe y hy
  refine hF (F.piecewise y x) ?_ fun i hi => by simp [hi]
  refine ProfileTrees.rel_of_update (Q := (· ∈ C)) (fun a b : Prop => a → b) (fun _ => id) (fun _ _ _ f g => g ∘ f)
    (F.finite_toSet.subset fun j hj => by by_contra hn; simp_all) (fun G a ha hG => ?_) hx
  by_contra hn
  have hne : ¬ Equipped Set.univ C a := fun he => hn (by
    convert hG using 1; by_cases hF : a ∈ F <;> simp [ha, hF, h a he])
  exact hne ⟨_, trivial, hG, _, trivial, fun j hj => by simp [hj], hn⟩

theorem exists_on_equipped {C : Set (∀ i, X i)} (hfe : FiniteExclusion C) :
    ∃ D : Set (∀ i : {i // Equipped Set.univ C i}, X i.1),
      (∀ i, Equipped Set.univ D i) ∧ ∀ x, x ∈ C ↔ (fun i : {i // Equipped Set.univ C i} => x i.1) ∈ D := by
  let res (x : ∀ i, X i) (i : {i // Equipped Set.univ C i}) : X i.1 := x i.1
  have h x : x ∈ C ↔ res x ∈ res '' C :=
    ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hz, e⟩ =>
      mem_of_eq_on_equipped hfe (fun i hi => congrFun e ⟨i, hi⟩) hz⟩
  refine ⟨_, fun i => ?_, h⟩
  obtain ⟨x, -, hx, y, -, hxy, hy⟩ := i.2
  exact ⟨_, trivial, (h x).1 hx, _, trivial, fun j hj => hxy j.1 fun e => hj (Subtype.ext e),
    fun e => hy ((h y).2 e)⟩

theorem existsUnique_gateTree {C : Set (∀ i, X i)} (hC : ∀ i, Equipped Set.univ C i)
    (hpass : FiniteExclusion C) (hfail : FiniteExclusion Cᶜ) :
    ∃! t : GateTree ι X, t.Reduced ∧ t.eval = C := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : GateTree ι X, t.Reduced ∧ t.eval = C :=
    by_contra fun h => not_bad C ⟨hC, hpass, hfail, h⟩
  exact ⟨t, ⟨ht, rfl⟩, fun _ h => GateTree.unique hC ht h.1 h.2⟩

end Cascade.Form.Splits.Closure
