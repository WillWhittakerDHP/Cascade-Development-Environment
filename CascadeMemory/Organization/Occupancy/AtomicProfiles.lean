import CascadeMemory.Form.Splits.MessageColourings
import CascadeMemory.Organization.Supplier.Realization
import CascadeMemory.Reorganization.Refinement.BlobQuantifiers
import CascadeMemory.State.Present.MonotoneLosses

/-!
# What an organization answers about a bearer wherever it is

The blobs, containment and links `H` are fixed and the bearers move.  The profile of a blob is the set of keys that hold
of a bearer which is at that blob alone (`profile`).

* A key holds of a bearer iff it is in the profile of an atomic blob where the bearer is (`holds_iff_profile`).
* Bearers can be put at blobs independently of one another in a well-formed organization, each then having exactly the
  profile of its blob (`exists_placement`).  One placement, with a bearer at each blob, already shows everything: every
  other is a renaming of it (`exists_universal_placement`).
* For questions of constituency in `K` chosen blobs, a set of profiles is what some well-formed organization with at
  most `k` atomic blobs gives, together with the empty profile of a bearer that is nowhere, iff it contains the empty
  one, has a member in each chosen blob and has at most `k` nonempty members (`exists_answers_iff`). Nothing else is a
  law.
* When every question is answered yes somewhere, such an organization whose blobs are lost one after another accounts
  for given findings iff `k` places without any organization do (`exists_org_losing_iff`; `explained_iff` gives the
  criterion). For readings all taken at once this is `k`-colourability of the conflict graph of those that answer
  something yes (`exists_org_reading_iff`).
* The condition on questions cannot be dropped: a question only ever answered no needs no place, but an organization
  with a blob to ask about has an atomic one (`Examples.yes_needed`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.AtomicProfiles

open Cascade Cascade.Reference Cascade.FinHigraph Organization.Supplier.Realization State.Present.Losses

variable {n : ℕ}

/-- The keys that hold of a bearer which is at the blob `x` alone. -/
def profile (H : FinHigraph n) (x : Fin n) : Set Key :=
  {k | (⟨n, H, fun y => if y = x then [0] else []⟩ : Org).atoms.holds k 0}

variable {H : FinHigraph n} {μ : Fin n → List ℕ}

private theorem mem_alone {x y : Fin n} : 0 ∈ (if y = x then [0] else []) ↔ y = x := by split <;> simp_all

private theorem constituentOf_iff_alone (X : Fin n) (b : ℕ) : ConstituentOf H μ X b ↔
    ∃ x, (H.sub x = [] ∧ b ∈ μ x) ∧ ConstituentOf H (fun y => if y = x then [0] else []) X 0 := by
  simp only [ConstituentOf, mem_alone]
  exact ⟨fun ⟨x, h, h0, hb⟩ => ⟨x, ⟨h0, hb⟩, x, h, h0, rfl⟩, fun ⟨_, ⟨h0, hb⟩, x, h, _, e⟩ => ⟨x, h, e ▸ h0, e ▸ hb⟩⟩

private theorem ordMeans_alone {b : ℕ} : ∀ {X : Fin n} {v : Value ℕ}, OrdMeans H μ X v → v = .atom b →
    ∃ x, (H.sub x = [] ∧ b ∈ μ x) ∧ OrdMeans H (fun y => if y = x then [0] else []) X (.atom 0)
  | X, _, .atom h0 hb, e => by
    cases e
    exact ⟨X, ⟨h0, hb⟩, .atom h0 (mem_alone.2 rfl)⟩
  | _, _, .union h1 h2 h3 h4, e =>
    let ⟨x, hx, h⟩ := ordMeans_alone h4 e
    ⟨x, hx, .union h1 h2 h3 h⟩

private theorem ordMeans_of_alone {b : ℕ} {x : Fin n} (hx : b ∈ μ x) : ∀ {X : Fin n} {v : Value ℕ},
    OrdMeans H (fun y => if y = x then [0] else []) X v → v = .atom 0 → OrdMeans H μ X (.atom b)
  | _, _, .atom h0 hb, e => by
    cases e
    exact .atom h0 (mem_alone.1 hb ▸ hx)
  | _, _, .union h1 h2 h3 h4, e => .union h1 h2 h3 (ordMeans_of_alone hx h4 e)

theorem holds_iff_profile (O : Org) (k : Key) (b : ℕ) :
    O.atoms.holds k b ↔ ∃ x, (O.H.sub x = [] ∧ b ∈ O.μ x) ∧ k ∈ profile O.H x := by
  cases k with
  | constituent X =>
    exact ⟨fun ⟨h, hb⟩ => let ⟨x, hx, h'⟩ := (constituentOf_iff_alone _ _).1 hb; ⟨x, hx, h, h'⟩,
      fun ⟨x, hx, h, h'⟩ => ⟨h, (constituentOf_iff_alone _ _).2 ⟨x, hx, h'⟩⟩⟩
  | member X =>
    exact ⟨fun ⟨h, hb⟩ => let ⟨x, hx, h'⟩ := ordMeans_alone hb rfl; ⟨x, hx, h, h'⟩,
      fun ⟨x, hx, h, h'⟩ => ⟨h, ordMeans_of_alone hx.2 h' rfl⟩⟩
  | inComponent X c =>
    exact ⟨fun ⟨h, hp, y, hy, hb⟩ => let ⟨x, hx, h'⟩ := (constituentOf_iff_alone _ _).1 hb; ⟨x, hx, h, hp, y, hy, h'⟩,
      fun ⟨x, hx, h, hp, y, hy, h'⟩ => ⟨h, hp, y, hy, (constituentOf_iff_alone _ _).2 ⟨x, hx, h'⟩⟩⟩
  | reaches Y ℓ =>
    exact ⟨fun ⟨h, y, a, h0, hb, hs, hw⟩ => ⟨y, ⟨h0, hb⟩, h, y, a, h0, mem_alone.2 rfl, hs, hw⟩,
      fun ⟨x, hx, h, y, a, h0, hb, hs, hw⟩ => ⟨h, y, a, h0, mem_alone.1 hb ▸ hx.2, hs, hw⟩⟩

theorem atomic_of_mem_profile {k : Key} {x : Fin n} (h : k ∈ profile H x) : H.sub x = [] := by
  obtain ⟨y, ⟨h0, hy⟩, -⟩ := (holds_iff_profile _ _ _).1 h
  exact mem_alone.1 hy ▸ h0

theorem constituent_mem_profile {X : ℕ} {x : Fin n} :
    .constituent X ∈ profile H x ↔ H.sub x = [] ∧ ∃ h : X < n, H.SubStar ⟨X, h⟩ x := by
  constructor
  · intro h
    obtain ⟨hX, y, hs, -, hy⟩ := id h
    exact ⟨atomic_of_mem_profile h, hX, mem_alone.1 hy ▸ hs⟩
  · rintro ⟨h0, hX, hs⟩
    exact ⟨hX, x, hs, h0, mem_alone.2 rfl⟩

theorem exists_placement (hc : H.acyclicCheck = true) (hd : H.disjointSource = true) (m : ℕ)
    (σ : ℕ → Option (Fin n)) : ∃ μ, (⟨n, H, μ⟩ : Org).wellFormed = true ∧ (∀ x, ∀ b ∈ μ x, b < m) ∧
      ∀ b < m, ∀ k, (⟨n, H, μ⟩ : Org).atoms.holds k b ↔ ∃ x ∈ σ b, k ∈ profile H x := by
  refine ⟨fun x => (List.range m).filter fun b => σ b = some x, ?_,
    fun x b hb => List.mem_range.1 (List.mem_filter.1 hb).1, fun b hb k => ?_⟩
  · rw [Org.wellFormed_eq_pairs]
    simp only [hc, hd, Bool.and_self, Bool.true_and, Org.atomicPairs, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true]
    intro x y
    by_cases e : x = y
    · exact .inl (.inl (.inl (beq_iff_eq.2 e)))
    · refine .inr fun b hb => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      simp [hb.2, e]
  · rw [holds_iff_profile]
    refine exists_congr fun x => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hb, true_and, Option.mem_def]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨atomic_of_mem_profile h.2, h.1⟩, h.2⟩⟩

theorem exists_universal_placement (hc : H.acyclicCheck = true) (hd : H.disjointSource = true) :
    ∃ μ₀, (⟨n, H, μ₀⟩ : Org).wellFormed = true ∧ ∀ μ, (⟨n, H, μ⟩ : Org).wellFormed = true →
      ∃ f : ℕ → ℕ, ∀ k b, (⟨n, H, μ⟩ : Org).atoms.holds k b ↔ (⟨n, H, μ₀⟩ : Org).atoms.holds k (f b) := by
  classical
  obtain ⟨μ₀, h₀, hlt, h⟩ := exists_placement hc hd n fun i => if h : i < n then some ⟨i, h⟩ else none
  refine ⟨μ₀, h₀, fun μ w => ⟨fun b => if h : ∃ x, H.sub x = [] ∧ b ∈ μ x then h.choose else n, fun k b => ?_⟩⟩
  rw [holds_iff_profile]
  by_cases hb : ∃ x, H.sub x = [] ∧ b ∈ μ x
  · simp only [dite_eq_left hb]
    rw [h _ hb.choose.2]
    simp only [Fin.is_lt, dite_eq_left, Fin.eta, Option.mem_def, Option.some.injEq, exists_eq_left']
    refine ⟨fun ⟨x, hx, hk⟩ => ?_, fun hk => ⟨_, hb.choose_spec, hk⟩⟩
    by_cases e : x = hb.choose
    · exact e ▸ hk
    · exact absurd hb.choose_spec.2 (Org.atomic_disjoint _ w e hx.1 hb.choose_spec.1 hx.2)
  · simp only [dite_eq_right hb]
    refine iff_of_false (fun ⟨x, hx, _⟩ => hb ⟨x, hx⟩) fun hk => ?_
    obtain ⟨x, ⟨-, hx⟩, -⟩ := (holds_iff_profile _ _ _).1 hk
    exact lt_irrefl n (hlt x n hx)

/-! ## Which sets of profiles occur -/

variable {K : ℕ}

/-- The chosen blobs `X` of which a bearer at `x` is a constituent. -/
def answers (O : Org) (X : Fin K → Fin O.n) (x : Fin O.n) : Set (Fin K) := {q | .constituent (X q) ∈ profile O.H x}

/-- The atomic blobs. -/
def atomicBlobs (O : Org) : Finset (Fin O.n) := Finset.univ.filter fun x => O.H.sub x = []

theorem mem_atomicBlobs_of_answers {O : Org} {X : Fin K → Fin O.n} {x : Fin O.n} {q : Fin K} (h : q ∈ answers O X x) :
    x ∈ atomicBlobs O :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, atomic_of_mem_profile (k := .constituent (X q)) h⟩

open Classical in
/-- `m` atomic blobs `j` and, over them, one blob for each `q`, containing the `j` in `col q`. -/
@[reducible] noncomputable def twoLevels (m : ℕ) (col : Fin K → Set (Fin m)) : Org where
  n := m + K
  H :=
    { sub := Fin.addCases (fun _ => []) fun q => ((List.finRange m).filter (· ∈ col q)).map (Fin.castAdd K)
      comp := fun _ _ => 0
      edge := [] }
  μ := fun _ => []

section TwoLevels
variable {m : ℕ} {col : Fin K → Set (Fin m)}

theorem twoLevels_sub_left (j : Fin m) : (twoLevels m col).H.sub (Fin.castAdd K j) = [] := by simp [twoLevels]

theorem twoLevels_mem_sub {q : Fin K} {y : Fin (m + K)} :
    y ∈ (twoLevels m col).H.sub (Fin.natAdd m q) ↔ ∃ j ∈ col q, Fin.castAdd K j = y := by
  simp only [twoLevels, Fin.addCases_right, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]

theorem twoLevels_wellFormed : (twoLevels m col).wellFormed = true := by
  rw [Org.wellFormed_eq_pairs]
  simp only [Bool.and_eq_true]
  refine ⟨⟨(twoLevels m col).H.check_of_acyclic ((twoLevels m col).H.acyclic_of_rank
    (r := fun x : Fin (m + K) => if x.val < m then 0 else 1) fun x y hy => ?_),
    decide_eq_true fun x y _ z _ h => absurd rfl h⟩,
    by simp [Org.atomicPairs, twoLevels]⟩
  revert hy
  refine Fin.addCases (motive := fun x : Fin (m + K) => y ∈ (twoLevels m col).H.sub x →
    (if y.val < m then 0 else 1) < if x.val < m then 0 else 1) (fun j hy => ?_) (fun q hy => ?_) x
  · rw [twoLevels_sub_left] at hy; cases hy
  · obtain ⟨j, -, rfl⟩ := twoLevels_mem_sub.1 hy
    simp

theorem twoLevels_answers (hcol : ∀ q, (col q).Nonempty) (x : Fin (m + K)) :
    answers (twoLevels m col) (fun q => Fin.natAdd m q) x = {q | ∃ j ∈ col q, Fin.castAdd K j = x} := by
  ext q
  refine constituent_mem_profile.trans ⟨fun ⟨h0, _, hs⟩ => ?_, ?_⟩
  · rcases Relation.ReflTransGen.cases_head hs with e | ⟨y, hy, hs⟩
    · obtain ⟨j, hj⟩ := hcol q
      have := twoLevels_mem_sub.2 ⟨j, hj, rfl⟩
      rw [show Fin.natAdd m q = x from e, h0] at this
      cases this
    · obtain ⟨j, hj, rfl⟩ := twoLevels_mem_sub.1 hy
      rcases Relation.ReflTransGen.cases_head hs with e | ⟨z, hz, -⟩
      · exact ⟨j, hj, e⟩
      · have hz : z ∈ (twoLevels m col).H.sub (Fin.castAdd K j) := hz
        rw [twoLevels_sub_left] at hz; cases hz
  · rintro ⟨j, hj, rfl⟩
    exact ⟨twoLevels_sub_left j, (Fin.natAdd m q).2, .single (twoLevels_mem_sub.2 ⟨j, hj, rfl⟩)⟩

theorem twoLevels_answers_left (hcol : ∀ q, (col q).Nonempty) (j : Fin m) :
    answers (twoLevels m col) (fun q => Fin.natAdd m q) (Fin.castAdd K j) = {q | j ∈ col q} := by
  rw [twoLevels_answers hcol]
  ext q
  simp [Fin.castAdd_injective m K |>.eq_iff]

theorem card_atomicBlobs_twoLevels (hcol : ∀ q, (col q).Nonempty) : (atomicBlobs (twoLevels m col)).card ≤ m := by
  have : atomicBlobs (twoLevels m col) ⊆ Finset.univ.image (Fin.castAdd K : Fin m → Fin (m + K)) := by
    intro x hx
    have h0 := (Finset.mem_filter.1 hx).2
    revert h0
    refine Fin.addCases (motive := fun x : Fin (m + K) => (twoLevels m col).H.sub x = [] → x ∈ _)
      (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun q h0 => ?_) x
    obtain ⟨j, hj⟩ := hcol q
    have := twoLevels_mem_sub.2 ⟨j, hj, rfl⟩
    rw [h0] at this
    cases this
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))

end TwoLevels

theorem exists_answers_iff {k : ℕ} (T : Set (Set (Fin K))) :
    (∃ (O : Org) (X : Fin K → Fin O.n), O.wellFormed = true ∧ (atomicBlobs O).card ≤ k ∧
        insert ∅ (Set.range (answers O X)) = T) ↔
      ∅ ∈ T ∧ (∀ q, ∃ p ∈ T, q ∈ p) ∧ (T \ {∅}).ncard ≤ k := by
  classical
  constructor
  · rintro ⟨O, X, w, hk, rfl⟩
    refine ⟨.inl rfl, fun q => ?_, ?_⟩
    · obtain ⟨a, ha, h0⟩ := Reorganization.Refinement.exists_atomic_below O.H (O.acyclic_of_wellFormed w) (X q)
      exact ⟨_, .inr ⟨a, rfl⟩, constituent_mem_profile.2 ⟨h0, (X q).2, ha⟩⟩
    · refine (Set.ncard_le_ncard (t := answers O X '' atomicBlobs O) ?_).trans
        ((Set.ncard_image_le (Finset.finite_toSet _)).trans ((Set.ncard_coe_finset _).trans_le hk))
      rintro _ ⟨rfl | ⟨x, rfl⟩, hne⟩
      · exact absurd rfl hne
      · obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.2 hne
        exact ⟨x, mem_atomicBlobs_of_answers hq, rfl⟩
  · rintro ⟨h0, h1, hk⟩
    let S : Finset (Set (Fin K)) := (T \ {∅}).toFinite.toFinset
    have hS {p} : p ∈ S ↔ p ∈ T ∧ p ≠ ∅ := by simp [S]
    let e := S.equivFin.symm
    have hcol (q : Fin K) : ({j | q ∈ (e j).1} : Set (Fin S.card)).Nonempty := by
      obtain ⟨p, hp, hq⟩ := h1 q
      exact ⟨e.symm ⟨p, hS.2 ⟨hp, fun h => by simp [h] at hq⟩⟩, by simpa using hq⟩
    refine ⟨twoLevels S.card fun q => {j | q ∈ (e j).1}, fun q => Fin.natAdd S.card q, twoLevels_wellFormed,
      (card_atomicBlobs_twoLevels hcol).trans ((Set.ncard_eq_toFinset_card _).symm.trans_le hk), ?_⟩
    ext p
    constructor
    · rintro (rfl | ⟨x, rfl⟩)
      · exact h0
      · rw [twoLevels_answers hcol]
        by_cases hx : ∃ j, Fin.castAdd K j = x
        · obtain ⟨j, rfl⟩ := hx
          convert (hS.1 (e j).2).1 using 1
          ext q
          simp [Fin.castAdd_injective S.card K |>.eq_iff]
        · refine Set.mem_of_eq_of_mem ?_ h0
          refine Set.eq_empty_of_forall_notMem fun q hq => ?_
          obtain ⟨j, -, h⟩ := hq
          exact hx ⟨j, h⟩
    · intro hp
      by_cases hne : p = ∅
      · exact .inl hne
      · refine .inr ⟨Fin.castAdd K (e.symm ⟨p, hS.2 ⟨hp, hne⟩⟩), ?_⟩
        rw [twoLevels_answers_left hcol]
        simp

/-! ## Losing blobs -/

variable {I ι : Type*} [Preorder I]

theorem exists_org_losing_iff {k : ℕ} (ρ : ι → Set (I × Fin K × Bool)) (hyes : ∀ q, ∃ i t, (t, q, true) ∈ ρ i) :
    (∃ (O : Org) (X : Fin K → Fin O.n), O.wellFormed = true ∧ (atomicBlobs O).card ≤ k ∧
        ∃ (dead : I → Set (Fin O.n)) (σ : ι → Option (Fin O.n)), Monotone dead ∧
          ∀ i, ∀ f ∈ ρ i, (∃ x, σ i = some x ∧ x ∉ dead f.1 ∧ f.2.1 ∈ answers O X x) ↔ f.2.2 = true) ↔
      Explained k ρ := by
  classical
  constructor
  · rintro ⟨O, X, -, hk, dead, σ, hd, h⟩
    let g : atomicBlobs O → Fin k := fun x => Fin.castLE hk ((atomicBlobs O).equivFin x)
    have hg : Function.Injective g := (Fin.castLE_injective hk).comp (atomicBlobs O).equivFin.injective
    refine ⟨fun q => {j | ∃ x, g x = j ∧ q ∈ answers O X x}, fun t => {j | ∃ x, g x = j ∧ x.1 ∈ dead t},
      fun i => (σ i).bind fun x => if hx : x ∈ atomicBlobs O then some (g ⟨x, hx⟩) else none,
      fun s t hst j ⟨x, hx, hs⟩ => ⟨x, hx, hd hst hs⟩, fun i f hf => Iff.trans ?_ (h i f hf)⟩
    constructor
    · rintro ⟨j, hj, hl, y, rfl, hq⟩
      obtain ⟨x, hx, hj⟩ := Option.bind_eq_some_iff.1 hj
      split at hj
      case isFalse => cases hj
      case isTrue hxa =>
        obtain rfl := hg (Option.some.inj hj)
        exact ⟨x, hx, fun hm => hl ⟨_, rfl, hm⟩, hq⟩
    · rintro ⟨x, hx, hl, hq⟩
      have hxa := mem_atomicBlobs_of_answers hq
      refine ⟨g ⟨x, hxa⟩, by simp [hx, hxa], ?_, _, rfl, hq⟩
      rintro ⟨y, e, hy⟩
      obtain rfl := hg e
      exact hl hy
  · rintro ⟨col, dead, σ, hd, h⟩
    have hcol (q : Fin K) : (col q).Nonempty := by
      obtain ⟨i, t, hi⟩ := hyes q
      obtain ⟨x, -, -, hx⟩ := (h i _ hi).2 rfl
      exact ⟨x, hx⟩
    refine ⟨twoLevels k col, fun q => Fin.natAdd k q, twoLevels_wellFormed, card_atomicBlobs_twoLevels hcol,
      fun t => Fin.castAdd K '' dead t, fun i => (σ i).map (Fin.castAdd K), fun s t hst => Set.image_mono (hd hst),
      fun i f hf => (Iff.trans ?_ (h i f hf))⟩
    constructor
    · rintro ⟨x, hx, hl, hq⟩
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
      rw [twoLevels_answers_left hcol] at hq
      exact ⟨j, hj, fun hm => hl ⟨j, hm, rfl⟩, hq⟩
    · rintro ⟨j, hj, hl, hq⟩
      refine ⟨Fin.castAdd K j, congrArg (Option.map _) hj, ?_, by rw [twoLevels_answers_left hcol]; exact hq⟩
      rintro ⟨j', hj', e⟩
      exact hl (Fin.castAdd_injective _ _ e ▸ hj')

theorem exists_org_reading_iff {k : ℕ} (T : ι → Fin K → Option Bool) (hyes : ∀ q, ∃ i, T i q = some true) :
    (∃ (O : Org) (X : Fin K → Fin O.n), O.wellFormed = true ∧ (atomicBlobs O).card ≤ k ∧
        ∀ i, ∃ p ∈ insert ∅ (Set.range (answers O X)), ∀ q, ∀ v ∈ T i q, q ∈ p ↔ v = true) ↔
      (Form.Splits.ProfileTrees.conflict fun i : {i // ∃ q, T i q = some true} => T i.1).Colorable k := by
  classical
  let ρ : ι → Set (Unit × Fin K × Bool) := fun i => {f | T i f.2.1 = some f.2.2}
  have key : Explained k ρ ↔
      (Form.Splits.ProfileTrees.conflict fun i : {i // ∃ q, T i q = some true} => T i.1).Colorable k := by
    rw [explained_at_once_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨.mk (fun i => c ⟨i.1, (), i.2⟩) ?_⟩
      rintro i j ⟨q, v, hv, v', hv', hne⟩ e
      cases v <;> cases v' <;> try exact hne rfl
      · exact hc _ _ e q hv hv'
      · exact hc _ _ e.symm q hv' hv
    · rintro ⟨c⟩
      exact ⟨fun i => c ⟨i.1, let ⟨_, h⟩ := i.2; h⟩, fun i j e q hq hq' =>
        c.valid ⟨q, false, hq, true, hq', Bool.false_ne_true⟩ e⟩
  rw [← key, ← exists_org_losing_iff ρ fun q => let ⟨i, hi⟩ := hyes q; ⟨i, (), hi⟩]
  refine exists_congr fun O => exists_congr fun X => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    choose p hp hq using h
    have this (i) : ∃ o : Option (Fin O.n), p i = {q | ∃ x, o = some x ∧ q ∈ answers O X x} := by
      rcases hp i with h | ⟨x, h⟩
      · exact ⟨none, by simp [h]⟩
      · exact ⟨some x, by simp [← h]⟩
    choose σ hσ using this
    refine ⟨fun _ => ∅, σ, fun _ _ _ => le_rfl, fun i ⟨_, q, v⟩ hf => ?_⟩
    rw [← hq i q v hf, hσ i]
    simp
  · rintro ⟨dead, σ, -, h⟩ i
    refine ⟨{q | ∃ x, σ i = some x ∧ x ∉ dead () ∧ q ∈ answers O X x}, ?_, fun q v hv => h i ((), q, v) hv⟩
    by_cases hx : ∃ x, σ i = some x ∧ x ∉ dead ()
    · obtain ⟨x, hx, hl⟩ := hx
      exact .inr ⟨x, by simp [hx, hl]⟩
    · exact .inl (Set.eq_empty_of_forall_notMem fun q ⟨x, h1, h2, _⟩ => hx ⟨x, h1, h2⟩)

theorem Examples.yes_needed : Explained 0 (fun _ : Unit => {((), (0 : Fin 1), false)}) ∧
    ¬∃ (O : Org) (_ : Fin 1 → Fin O.n), O.wellFormed = true ∧ (atomicBlobs O).card ≤ 0 := by
  refine ⟨⟨fun _ => ∅, fun _ => ∅, fun _ => none, fun _ _ _ => le_rfl, by simp⟩, ?_⟩
  rintro ⟨O, X, w, h⟩
  obtain ⟨a, -, ha⟩ := Reorganization.Refinement.exists_atomic_below O.H (O.acyclic_of_wellFormed w) (X 0)
  exact absurd (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩) (Nat.not_lt.2 h)

end Cascade.Organization.Occupancy.AtomicProfiles
