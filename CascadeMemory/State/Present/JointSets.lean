import CascadeMemory.State.Present.JointReach

/-!
# What a set of bearers can reach at once

A set of bearers reaches a whole at once if each member does so on edges of its own, no edge serving two of them.  For
pairs this is `CarriesBoth` (`carriesAll_pair_iff`).

* **Cuts** (`exists_disjoint_walks_iff`).  In a finite set `D` of arcs, let each member `b` of a finite set `s` have a
  set `A b` of starting points.  There are walks to `x`, one for each member from one of its starting points, no two of
  them sharing an arc, iff for each set `U` of vertices without `x`, at most as many members have all their starting
  points in `U` as arcs of `D` leave `U`.  This is Menger's theorem for arcs, with sets of starting points.
* **A matroid** (`exists_matroid_disjoint_walks`).  The sets `s` that have such walks are the independent sets of a
  matroid: sets `U` at which equality holds are closed under union, which gives the exchange.
* **Organizations** (`carriesAll_iff_cuts`, `joint_sets_matroid`).  So a set of bearers reaches a whole at once iff no
  set of blobs without the whole holds more of the bearers entirely than edges leave it, and the sets that do are the
  independent sets of a matroid.
-/

set_option autoImplicit false

namespace Cascade.State.Present.JointSets

open Relation (ReflTransGen)
open Finset
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.Modes
open Cascade.Organization.Supplier.Realization (organizational_atoms reaches_mono)
open OrganizationModes OrganizationModes.Examples.SharedLoad

/-! ## Walks in a finite set of arcs -/

section Walks
variable {V β : Type*} [DecidableEq V] [DecidableEq β]

/-- The number of arcs of `D` that leave `U`. -/
def leaving (D : Finset (V × V)) (U : Finset V) : ℕ := #{e ∈ D | e.1 ∈ U ∧ e.2 ∉ U}

/-- The number of members of `s` all of whose starting points lie in `U`. -/
def confined (A : β → Finset V) (s : Finset β) (U : Finset V) : ℕ := #{b ∈ s | A b ⊆ U}

/-- Walks to `x` in `D`, one for each member of `s` from one of its starting points, no two sharing an arc. -/
def Linked (D : Finset (V × V)) (A : β → Finset V) (x : V) (s : Finset β) : Prop :=
  ∃ F : β → Finset (V × V), (∀ b ∈ s, F b ⊆ D ∧ ∃ a ∈ A b, ReflTransGen (fun u v => (u, v) ∈ F b) a x) ∧
    ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Disjoint (F b) (F c)

private theorem leaving_union_add_inter (D : Finset (V × V)) (U W : Finset V) :
    leaving D (U ∪ W) + leaving D (U ∩ W) ≤ leaving D U + leaving D W := by
  simp only [leaving, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : e.1 ∈ U <;> by_cases h2 : e.1 ∈ W <;> by_cases h3 : e.2 ∈ U <;> by_cases h4 : e.2 ∈ W <;>
    simp [h1, h2, h3, h4]

omit [DecidableEq β] in
private theorem confined_add (A : β → Finset V) (s : Finset β) (U W : Finset V) :
    confined A s U + confined A s W ≤ confined A s (U ∪ W) + confined A s (U ∩ W) := by
  simp only [confined, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h (h : A b ⊆ U) : A b ⊆ U ∪ W := h.trans subset_union_left
  have h' (h : A b ⊆ W) : A b ⊆ U ∪ W := h.trans subset_union_right
  by_cases h1 : A b ⊆ U <;> by_cases h2 : A b ⊆ W <;> simp [h1, h2, h, h', subset_inter_iff]

private theorem confined_erase (A : β → Finset V) {s : Finset β} {b : β} (hb : b ∈ s) (U : Finset V) :
    confined A s U = confined A (s.erase b) U + if A b ⊆ U then 1 else 0 := by
  simp only [confined, card_filter]
  exact (sum_erase_add _ _ hb).symm

omit [DecidableEq β] in
private theorem confined_mono (A : β → Finset V) (s : Finset β) {U W : Finset V} (h : U ⊆ W) :
    confined A s U ≤ confined A s W :=
  card_le_card (monotone_filter_right _ fun _ _ k => k.trans h)

private theorem exists_first_arc [Fintype V] {D : Finset (V × V)} {A : β → Finset V} {x : V} {s : Finset β}
    (h : ∀ U, x ∉ U → confined A s U ≤ leaving D U) {b : β} (hb : b ∈ s) (hx : x ∉ A b) :
    ∃ u ∈ A b, ∃ v, (u, v) ∈ D ∧ ∀ U, x ∉ U →
      confined (Function.update A b {v}) s U ≤ leaving (D.erase (u, v)) U := by
  -- the sets at which equality holds and which do not have all starting points of `b` have a greatest one
  let P (U : Finset V) : Prop := x ∉ U ∧ leaving D U ≤ confined A s U ∧ ¬ A b ⊆ U
  have ne : ¬ A b ⊆ ∅ := fun k => by
    have h1 := h ∅ (notMem_empty x)
    rw [confined_erase A hb, ite_eq_left k] at h1
    simp [leaving] at h1
  have union {U W : Finset V} (hU : P U) (hW : P W) : P (U ∪ W) := by
    have hx : x ∉ U ∪ W := by simp [hU.1, hW.1]
    have hx' : x ∉ U ∩ W := fun k => hU.1 (mem_inter.1 k).1
    have h1 := h _ hx
    have h2 := h _ hx'
    have h3 := leaving_union_add_inter D U W
    have h4 := confined_add A (s.erase b) U W
    have hU' := hU.2.1
    have hW' := hW.2.1
    have hi : ¬ A b ⊆ U ∩ W := fun k => hU.2.2 (k.trans inter_subset_left)
    rw [confined_erase A hb] at h1 h2 hU' hW'
    rw [ite_eq_right hU.2.2] at hU'
    rw [ite_eq_right hW.2.2] at hW'
    rw [ite_eq_right hi] at h2
    by_cases k : A b ⊆ U ∪ W
    · rw [ite_eq_left k] at h1; omega
    · refine ⟨hx, ?_, k⟩
      rw [confined_erase A hb, ite_eq_right k]; omega
  obtain ⟨T, hT, max⟩ : ∃ T, P T ∧ ∀ U, P U → U ⊆ T := by
    classical
    obtain ⟨T, hT, max⟩ := exists_max_image (univ.filter P) card
      ⟨∅, mem_filter.2 ⟨mem_univ _, notMem_empty x, by simp [leaving], ne⟩⟩
    have hT := (mem_filter.1 hT).2
    refine ⟨T, hT, fun U hU => ?_⟩
    have := eq_of_subset_of_card_le subset_union_right (max _ (mem_filter.2 ⟨mem_univ _, union hU hT⟩))
    exact this ▸ subset_union_left
  obtain ⟨u, hu, huT⟩ := not_subset.1 hT.2.2
  obtain ⟨v, hv, hvT⟩ : ∃ v, (u, v) ∈ D ∧ v ∉ insert u T := by
    by_contra! k
    have hx' : x ∉ insert u T := fun h => (mem_insert.1 h).elim (fun e => hx (e ▸ hu)) hT.1
    have h1 := h _ hx'
    have h2 : leaving D (insert u T) ≤ leaving D T := card_le_card fun e he => by
      obtain ⟨he, h1, h2⟩ := mem_filter.1 he
      refine mem_filter.2 ⟨he, (mem_insert.1 h1).resolve_left fun e1 => h2 (k _ (by rwa [← e1])), fun h => h2 ?_⟩
      exact mem_insert_of_mem h
    have h3 := confined_mono A (s.erase b) (subset_insert u T)
    have h4 := hT.2.1
    rw [confined_erase A hb, ite_eq_right hT.2.2] at h4
    by_cases hA : A b ⊆ insert u T
    · rw [confined_erase A hb, ite_eq_left hA] at h1; omega
    · refine huT (max _ ⟨hx', ?_, hA⟩ (mem_insert_self u T))
      rw [confined_erase A hb, ite_eq_right hA]; omega
  refine ⟨u, hu, v, hv, fun U hxU => ?_⟩
  have h1 := h U hxU
  have hP : u ∈ U ∨ v ∈ U → A b ⊆ U ∨ confined A s U < leaving D U := fun k => by
    by_contra! hn
    exact k.elim (fun k => huT (max U ⟨hxU, hn.2, hn.1⟩ k))
      fun k => hvT (mem_insert_of_mem (max U ⟨hxU, hn.2, hn.1⟩ k))
  have e1 : confined (Function.update A b {v}) (s.erase b) U = confined A (s.erase b) U := by
    refine congrArg card (filter_congr fun c hc => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hc)]
  have e2 : leaving D U = leaving (D.erase (u, v)) U + if u ∈ U ∧ v ∉ U then 1 else 0 := by
    simp only [leaving, card_filter]
    exact (sum_erase_add _ _ hv).symm
  rw [confined_erase _ hb, e1, Function.update_self]
  rw [confined_erase A hb] at h1 hP
  rw [e2] at h1 hP
  simp only [singleton_subset_iff]
  by_cases k1 : u ∈ U <;> by_cases k2 : v ∈ U <;> by_cases k3 : A b ⊆ U <;> simp [k1, k2, k3] at h1 hP ⊢ <;> omega

theorem exists_disjoint_walks_iff [Fintype V] {D : Finset (V × V)} {A : β → Finset V} {x : V} {s : Finset β} :
    Linked D A x s ↔ ∀ U, x ∉ U → confined A s U ≤ leaving D U := by
  constructor
  · rintro ⟨F, hF, hd⟩ U hx
    have ex : ∀ b ∈ s.filter (A · ⊆ U), ∃ e ∈ F b, e.1 ∈ U ∧ e.2 ∉ U := fun b hb => by
      obtain ⟨hb, hU⟩ := mem_filter.1 hb
      obtain ⟨-, a, ha, r⟩ := hF b hb
      by_contra! k
      have all : ∀ y, ReflTransGen (fun u v => (u, v) ∈ F b) a y → y ∈ U := fun y r => by
        induction r with
        | refl => exact hU ha
        | tail _ e ih => exact k _ e ih
      exact hx (all x r)
    have : Nonempty (V × V) := ⟨(x, x)⟩
    choose! f hf using ex
    refine card_le_card_of_injOn f (fun b hb => ?_) fun b hb c hc e => ?_
    · exact mem_filter.2 ⟨(hF b (mem_filter.1 hb).1).1 (hf b hb).1, (hf b hb).2⟩
    · by_contra hne
      exact disjoint_left.1 (hd b (mem_filter.1 hb).1 c (mem_filter.1 hc).1 hne) (hf b hb).1 (e ▸ (hf c hc).1)
  · intro h
    induction D using Finset.strongInduction generalizing A with
    | H D ih =>
      by_cases hs : ∀ b ∈ s, x ∈ A b
      · exact ⟨fun _ => ∅, fun b hb => ⟨empty_subset _, x, hs b hb, .refl⟩, fun _ _ _ _ _ => disjoint_empty_left _⟩
      push Not at hs
      obtain ⟨b, hb, hx⟩ := hs
      obtain ⟨u, hu, v, hv, h'⟩ := exists_first_arc h hb hx
      obtain ⟨F, hF, hd⟩ := ih _ (erase_ssubset hv) h'
      have new {c : β} (hc : c ∈ s) : (u, v) ∉ F c := fun k => notMem_erase _ _ ((hF c hc).1 k)
      refine ⟨Function.update F b (insert (u, v) (F b)), fun c hc => ?_, fun c hc d hd' hne => ?_⟩
      · by_cases e : c = b
        · subst e
          obtain ⟨h1, a, ha, r⟩ := hF c hc
          rw [Function.update_self, mem_singleton] at ha
          subst ha
          rw [Function.update_self]
          exact ⟨insert_subset hv (h1.trans (erase_subset _ _)), u, hu,
            .head (mem_insert_self _ _) (ReflTransGen.mono (fun _ _ k => mem_insert_of_mem k) _ _ r)⟩
        · have := hF c hc
          rw [Function.update_of_ne e] at this ⊢
          exact ⟨this.1.trans (erase_subset _ _), this.2⟩
      · by_cases e : c = b
        · subst e
          rw [Function.update_self, Function.update_of_ne hne.symm, disjoint_insert_left]
          exact ⟨new hd', hd c hc d hd' hne⟩
        · rw [Function.update_of_ne e]
          by_cases e' : d = b
          · subst e'
            rw [Function.update_self, disjoint_insert_right]
            exact ⟨new hc, hd c hc d hd' hne⟩
          · rw [Function.update_of_ne e']
            exact hd c hc d hd' hne

private theorem linked_augment [Fintype V] {D : Finset (V × V)} {A : β → Finset V} {x : V} {s t : Finset β}
    (hs : Linked D A x s) (ht : Linked D A x t) (hc : #s < #t) : ∃ b ∈ t, b ∉ s ∧ Linked D A x (insert b s) := by
  rw [exists_disjoint_walks_iff] at hs ht
  by_contra! k
  have tight : ∀ b ∈ t \ s, ∃ U, x ∉ U ∧ leaving D U ≤ confined A s U ∧ A b ⊆ U := fun b hb => by
    obtain ⟨hb, hbs⟩ := mem_sdiff.1 hb
    have := k b hb hbs
    rw [exists_disjoint_walks_iff] at this
    push Not at this
    obtain ⟨U, hx, h⟩ := this
    have h1 := hs U hx
    rw [confined_erase A (mem_insert_self b s), erase_insert hbs] at h
    by_cases hA : A b ⊆ U
    · rw [ite_eq_left hA] at h; exact ⟨U, hx, by omega, hA⟩
    · rw [ite_eq_right hA] at h; omega
  have all : ∀ r ⊆ t \ s, ∃ U, x ∉ U ∧ leaving D U ≤ confined A s U ∧ ∀ b ∈ r, A b ⊆ U := fun r => by
    induction r using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, notMem_empty x, by simp [leaving], by simp⟩
    | insert b r _ ih =>
      intro hr
      obtain ⟨U, hU, h1, h2⟩ := ih ((subset_insert _ _).trans hr)
      obtain ⟨W, hW, h3, h4⟩ := tight b (hr (mem_insert_self _ _))
      refine ⟨U ∪ W, by simp [hU, hW], ?_, fun c hc => ?_⟩
      · have := leaving_union_add_inter D U W
        have := confined_add A s U W
        have := hs (U ∩ W) fun k => hU (mem_inter.1 k).1
        omega
      · rcases mem_insert.1 hc with rfl | hc
        exacts [h4.trans subset_union_right, (h2 c hc).trans subset_union_left]
  obtain ⟨U, hx, h1, h2⟩ := all _ subset_rfl
  have h3 := ht U hx
  have h4 : #{b ∈ t | ¬ A b ⊆ U} ≤ #{b ∈ s | ¬ A b ⊆ U} := card_le_card fun b hb => by
    obtain ⟨hb, hA⟩ := mem_filter.1 hb
    exact mem_filter.2 ⟨by_contra fun hbs => hA (h2 b (mem_sdiff.2 ⟨hb, hbs⟩)), hA⟩
  have h5 := card_filter_add_card_filter_not (s := s) (A · ⊆ U)
  have h6 := card_filter_add_card_filter_not (s := t) (A · ⊆ U)
  simp only [confined] at h1 h3
  omega

theorem exists_matroid_disjoint_walks [Fintype V] (D : Finset (V × V)) (A : β → Finset V) (x : V) :
    ∃ M : Matroid β, ∀ s : Finset β, M.Indep s ↔ Linked D A x s := by
  have h0 : Linked D A x (∅ : Finset β) := ⟨fun _ => ∅, by simp, by simp⟩
  have h1 : ∀ ⦃s t : Finset β⦄, Linked D A x t → s ⊆ t → Linked D A x s := fun _ _ ⟨F, h, h'⟩ hs =>
    ⟨F, fun b hb => h b (hs hb), fun b hb c hc => h' b (hs hb) c (hs hc)⟩
  exact ⟨(IndepMatroid.ofFinset Set.univ _ h0 h1 (fun _ _ => linked_augment) fun _ _ => Set.subset_univ _).matroid,
    fun _ => IndepMatroid.ofFinset_indep _ _ h0 h1 (fun _ _ => linked_augment) fun _ _ => Set.subset_univ _⟩

end Walks

/-! ## Sets of bearers of an organization -/

/-- The bearers of `s` reach the whole `X` at once, each on edges of its own. -/
def CarriesAll (O : Org) (s : Finset ℕ) (X : ℕ) : Prop :=
  ∃ E : ℕ → List (Fin O.n × Fin O.n), (∀ b ∈ s, E b ⊆ O.H.edge ∧ ∃ ℓ, (inMode O (E b)).atoms.reaches b X ℓ) ∧
    ∀ b ∈ s, ∀ c ∈ s, b ≠ c → ∀ e ∈ E b, e ∉ E c

open Classical in
/-- The blobs that have the bearer as a constituent. -/
noncomputable def holders (O : Org) (b : ℕ) : Finset (Fin O.n) := {a | ConstituentOf O.H O.μ a b}

private theorem carriesAll_iff_linked {O : Org} {s : Finset ℕ} {X : ℕ} (hX : X < O.n) :
    CarriesAll O s X ↔ Linked O.H.edge.toFinset (holders O) ⟨X, hX⟩ s := by
  constructor
  · rintro ⟨E, h, hd⟩
    refine ⟨fun b => (E b).toFinset, fun b hb => ⟨fun e he => ?_, ?_⟩, fun b hb c hc hne => ?_⟩
    · exact List.mem_toFinset.2 ((h b hb).1 (List.mem_toFinset.1 he))
    · obtain ⟨a, ha, r⟩ := (JointReach.reaches_iff hX).1 (h b hb).2
      exact ⟨a, by simpa [holders] using ha, by simpa only [List.mem_toFinset] using r⟩
    · exact disjoint_left.2 fun e he he' => hd b hb c hc hne e (List.mem_toFinset.1 he) (List.mem_toFinset.1 he')
  · rintro ⟨F, h, hd⟩
    refine ⟨fun b => (F b).toList, fun b hb => ⟨fun e he => ?_, ?_⟩, fun b hb c hc hne e he he' => ?_⟩
    · exact List.mem_toFinset.1 ((h b hb).1 (mem_toList.1 he))
    · obtain ⟨-, a, ha, r⟩ := h b hb
      exact (JointReach.reaches_iff hX).2 ⟨a, by simpa [holders] using ha, by simpa only [mem_toList] using r⟩
    · exact disjoint_left.1 (hd b hb c hc hne) (mem_toList.1 he) (mem_toList.1 he')

theorem carriesAll_pair_iff {O : Org} (w : O.wellFormed = true) {b c X : ℕ} (hne : b ≠ c) :
    CarriesAll O {b, c} X ↔ ∃ ℓ, CarriesBoth O O.H.edge b c X ℓ := by
  constructor
  · rintro ⟨E, h, hd⟩
    obtain ⟨h1, ℓ, r1⟩ := h b (by simp)
    obtain ⟨h2, ℓ', r2⟩ := h c (by simp)
    exact ⟨max ℓ ℓ', E b, E c, h1, h2, hd b (by simp) c (by simp) hne,
      reaches_mono (organizational_atoms (inMode_wellFormed w _)) (le_max_left _ _) r1,
      reaches_mono (organizational_atoms (inMode_wellFormed w _)) (le_max_right _ _) r2⟩
  · rintro ⟨ℓ, E₁, E₂, h1, h2, hd, r1, r2⟩
    refine ⟨fun d => if d = b then E₁ else E₂, ?_, ?_⟩
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true, hne.symm, ite_false]
      exact ⟨⟨h1, ℓ, r1⟩, h2, ℓ, r2⟩
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true, hne.symm, ite_false]
      exact ⟨⟨fun k => absurd rfl k, fun _ => hd⟩, fun _ e k k' => hd e k' k, fun k => absurd rfl k⟩

theorem carriesAll_iff_cuts {O : Org} {s : Finset ℕ} {X : ℕ} (hX : X < O.n) : CarriesAll O s X ↔
    ∀ U : Finset (Fin O.n), ⟨X, hX⟩ ∉ U → #{b ∈ s | holders O b ⊆ U} ≤ #{e ∈ O.H.edge.toFinset | e.1 ∈ U ∧ e.2 ∉ U} :=
  (carriesAll_iff_linked hX).trans exists_disjoint_walks_iff

theorem joint_sets_matroid (O : Org) (X : ℕ) :
    ∃ M : Matroid ℕ, ∀ s : Finset ℕ, M.Indep s ↔ CarriesAll O s X := by
  by_cases hX : X < O.n
  · obtain ⟨M, hM⟩ := exists_matroid_disjoint_walks O.H.edge.toFinset (holders O) ⟨X, hX⟩
    exact ⟨M, fun s => (hM s).trans (carriesAll_iff_linked hX).symm⟩
  · refine ⟨Matroid.loopyOn Set.univ, fun s => ?_⟩
    rw [Matroid.loopyOn_indep_iff, coe_eq_empty]
    refine ⟨fun h => h ▸ ⟨fun _ => [], by simp, by simp⟩, fun ⟨E, h, _⟩ => eq_empty_of_forall_notMem fun b hb => ?_⟩
    exact hX ((h b hb).2.elim fun _ k => k.1)

end Cascade.State.Present.JointSets
