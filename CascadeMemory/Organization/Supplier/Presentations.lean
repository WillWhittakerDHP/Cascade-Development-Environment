import CascadeMemory.FinHigraph.Descendants.Cyclic
import CascadeMemory.Organization.Supplier.AtomicBlobs
import CascadeMemory.Organization.Supplier.UnknownOrganization
import Mathlib.Data.Nat.Pairing

/-!
# What each clause of well-formedness adds

`Org.wellFormed` asks three things of a presentation: acyclic containment, disjoint components (`disjointSource`) and
disjoint atomic blobs (`atomicPairs`).

* **Without any of them** the supplier obeys four of the five laws of `Organizational` (`structural_atoms`).
* **Acyclicity adds nothing.**  The two disjointness clauses give all five laws (`organizational_of_disjoint`).  A cyclic
  presentation with both says of its wholes, at every key and every bearer, what some well-formed organization says of
  them (`exists_acyclic`), and so gives every question in scope the same verdict (`exists_acyclic_verdicts`).  What holds
  of every well-formed organization and depends on finitely many keys and bearers holds of every such presentation
  (`of_wellFormed`).
* **Either disjointness clause alone adds nothing** at finitely many keys and bearers.  Every supplier with the four laws
  is there an acyclic presentation with disjoint components, even in the reflexive sense (`exists_presentation`), and
  also an acyclic one with disjoint atomic blobs (`exists_presentation_atomicPairs`).  So the verdict over the
  presentations of either kind, or over all, is the verdict over the suppliers with the four laws
  (`semanticAnswerOver_presentations`).

The fifth law, that no bearer is in three components of a whole, needs both disjointness clauses.
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.Presentations
open Cascade Cascade.Reference Cascade.FinHigraph Realization AtomicBlobs UnknownOrganization
open Cascade.FinHigraph.Descendants (mem_desc mem_cons_desc)

/-- The laws of `Organizational` other than the one on three components. -/
structure Structural (A : Atoms) : Prop where
  reaches_zero : ∀ X b, A.reaches b X 0 ↔ A.constituent X b
  reaches_succ : ∀ X b ℓ, A.reaches b X ℓ → A.reaches b X (ℓ + 1)
  constituent_of_member : ∀ X b, A.member X b → A.constituent X b
  components : ∀ X, (∃ c b, A.inComponent X c b) →
    ∀ b, ¬ A.member X b ∧ (A.constituent X b ↔ ∃ c, A.inComponent X c b)

theorem structural_atoms (O : Org) : Structural O.atoms where
  reaches_zero X b := by
    constructor
    · rintro ⟨hX, y, a, hy, hb, hs, k, hk, hw⟩
      obtain rfl : k = 0 := by omega
      cases hw
      exact ⟨hX, y, hs, hy, hb⟩
    · rintro ⟨hX, y, hs, hy, hb⟩
      exact ⟨hX, y, _, hy, hb, hs, 0, le_rfl, .nil _⟩
  reaches_succ X b ℓ := by
    rintro ⟨hX, y, a, hy, hb, hs, k, hk, hw⟩
    exact ⟨hX, y, a, hy, hb, hs, k, by omega, hw⟩
  constituent_of_member X b := by
    rintro ⟨hX, hm⟩
    refine ⟨hX, ?_⟩
    suffices key : ∀ x (v : Value ℕ), OrdMeans O.H O.μ x v → v = .atom b → ConstituentOf O.H O.μ x b from key _ _ hm rfl
    intro x v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => rintro ⟨⟩; exact ⟨_, .refl, h1, h2⟩
    | union _ _ hy _ ih => exact fun e => (constituentOf_iff _ _ _ _).2 (.inr ⟨_, hy, ih e⟩)
    | prod => rintro ⟨⟩
    | nil | cons => trivial
  components X := by
    rintro ⟨c, b₀, hX, hp, -⟩ b
    refine ⟨fun ⟨_, hm⟩ => not_means_atom_of_partitioned O.H O.μ hp b hm, ?_, ?_⟩
    · rintro ⟨_, hc⟩
      rcases (constituentOf_iff _ _ _ _).1 hc with ⟨h0, -⟩ | ⟨y, hy, hyb⟩
      · rw [O.H.partitioned_false_of_sub_nil h0] at hp; cases hp
      · exact ⟨O.H.comp ⟨X, hX⟩ y, hX, hp, y, (O.H.mem_component_iff _ _ _).2 ⟨hy, rfl⟩, hyb⟩
    · rintro ⟨c, _, _, y, hy, hyb⟩
      exact ⟨hX, (constituentOf_iff _ _ _ _).2 (.inr ⟨y, O.H.mem_sub_of_mem_component hy, hyb⟩)⟩

/-! ## Acyclicity -/

theorem atomicPairs_iff (O : Org) : O.atomicPairs = true ↔
    ∀ x y b, O.H.sub x = [] → O.H.sub y = [] → b ∈ O.μ x → b ∈ O.μ y → x = y := by
  simp only [Org.atomicPairs, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff, List.contains_iff_mem]
  exact forall₂_congr fun x y => ⟨fun h b hx hy hb hb' => by have := h; tauto, fun h => by
    by_contra hn
    push Not at hn
    obtain ⟨⟨⟨hxy, hx⟩, hy⟩, b, hb, hb'⟩ := hn
    exact hxy (h b hx hy hb hb')⟩

theorem organizational_of_disjoint {O : Org} (hd : O.H.disjointSource = true) (ha : O.atomicPairs = true) :
    Organizational O.atoms := by
  have h := structural_atoms O
  refine ⟨h.1, h.2, h.3, h.4, ?_⟩
  rintro X b c₁ c₂ c₃ ⟨hX, -, y₁, h₁, a₁, s₁, t₁, b₁⟩ ⟨_, -, y₂, h₂, a₂, s₂, t₂, b₂⟩ ⟨_, -, y₃, h₃, a₃, s₃, t₃, b₃⟩
  obtain rfl := (atomicPairs_iff O).1 ha _ _ _ t₁ t₂ b₁ b₂
  obtain rfl := (atomicPairs_iff O).1 ha _ _ _ t₁ t₃ b₁ b₃
  simp only [disjointSource, decide_eq_true_eq] at hd
  rw [mem_component_iff] at h₁ h₂ h₃
  obtain ⟨m₁, rfl⟩ := h₁
  obtain ⟨m₂, rfl⟩ := h₂
  obtain ⟨m₃, rfl⟩ := h₃
  have key {y z} (hy : y ∈ O.H.sub ⟨X, hX⟩) (hz : z ∈ O.H.sub ⟨X, hX⟩) (p : O.H.SubPlus y a₁) (q : O.H.SubPlus z a₁) :
      O.H.comp ⟨X, hX⟩ y = O.H.comp ⟨X, hX⟩ z :=
    by_contra fun hne => hd _ _ hy _ hz hne a₁ ((mem_desc _).2 p) ((mem_desc _).2 q)
  -- of three blobs that contain an atomic one, two are it or two contain it strictly
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 s₁ with e₁ | p₁ <;>
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 s₂ with e₂ | p₂ <;>
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 s₃ with e₃ | p₃
  · exact .inl (by rw [← e₁, ← e₂])
  · exact .inl (by rw [← e₁, ← e₂])
  · exact .inr (.inl (by rw [← e₁, ← e₃]))
  · exact .inr (.inr (key m₂ m₃ p₂ p₃))
  · exact .inr (.inr (by rw [← e₂, ← e₃]))
  · exact .inr (.inl (key m₁ m₃ p₁ p₃))
  · exact .inl (key m₁ m₂ p₁ p₂)
  · exact .inl (key m₁ m₂ p₁ p₂)

theorem componentsDisjoint_of_disjointStar {O : Org} (hs : O.H.disjointStar = true) (ha : O.atomicPairs = true) :
    ComponentsDisjoint O.atoms := by
  rintro X b c₁ c₂ ⟨hX, -, y₁, h₁, a₁, s₁, t₁, b₁⟩ ⟨_, -, y₂, h₂, a₂, s₂, t₂, b₂⟩
  obtain rfl := (atomicPairs_iff O).1 ha _ _ _ t₁ t₂ b₁ b₂
  simp only [disjointStar, decide_eq_true_eq] at hs
  rw [mem_component_iff] at h₁ h₂
  obtain ⟨m₁, rfl⟩ := h₁
  obtain ⟨m₂, rfl⟩ := h₂
  by_contra hne
  exact hs _ _ m₁ _ m₂ hne a₁ ((mem_cons_desc _).2 s₁) ((mem_cons_desc _).2 s₂)

theorem exists_bounds (O : Org) : ∃ R L, (∀ k b, O.atoms.holds k b → b < R) ∧
    ∀ X b ℓ, O.atoms.reaches b X ℓ → O.atoms.reaches b X L := by
  classical
  have mem {k b} (hk : O.atoms.holds k b) : ∃ y, b ∈ O.μ y := by
    cases k with
    | constituent X => obtain ⟨_, a, _, _, hb⟩ := hk; exact ⟨a, hb⟩
    | member X => obtain ⟨_, a, _, _, hb⟩ := (structural_atoms O).constituent_of_member X b hk; exact ⟨a, hb⟩
    | inComponent X c => obtain ⟨_, _, _, _, a, _, _, hb⟩ := hk; exact ⟨a, hb⟩
    | reaches X ℓ => obtain ⟨_, y, _, _, hb, _⟩ := hk; exact ⟨y, hb⟩
  have hR k b (hk : O.atoms.holds k b) : b < ((List.finRange O.n).flatMap O.μ).sum + 1 := by
    obtain ⟨y, hy⟩ := mem hk
    exact Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_flatMap.2 ⟨y, List.mem_finRange y, hy⟩))
  let f : ℕ × ℕ → ℕ := fun p => if e : ∃ ℓ, O.atoms.reaches p.2 p.1 ℓ then Nat.find e else 0
  refine ⟨_, (Finset.range O.n ×ˢ Finset.range (((List.finRange O.n).flatMap O.μ).sum + 1)).sup f, hR,
    fun X b ℓ hr => ?_⟩
  have e : ∃ ℓ, O.atoms.reaches (X, b).2 (X, b).1 ℓ := ⟨ℓ, hr⟩
  have hle := Finset.le_sup (f := f)
    (Finset.mk_mem_product (Finset.mem_range.2 hr.1) (Finset.mem_range.2 (hR (.reaches X ℓ) b hr)))
  simp only [f, dite_eq_left e] at hle
  obtain ⟨hX, y, a, h1, h2, h3, k, hk, hw⟩ := Nat.find_spec e
  exact ⟨hX, y, a, h1, h2, h3, k, hk.trans hle, hw⟩

theorem exists_acyclic {O : Org} (hd : O.H.disjointSource = true) (ha : O.atomicPairs = true) :
    ∃ O' : Org, O'.wellFormed = true ∧ O.n ≤ O'.n ∧ (O.H.disjointStar = true → O'.H.disjointStar = true) ∧
      ∀ k, k.whole < O.n → ∀ b, (O'.atoms.holds k b ↔ O.atoms.holds k b) := by
  obtain ⟨R, L, hR, hL⟩ := exists_bounds O
  obtain ⟨O', h', hn, hs, hag⟩ := exists_org_eq (organizational_of_disjoint hd ha) (N := O.n) (fun k b _ => hR k b)
    fun X b ℓ _ => hL X b ℓ
  exact ⟨O', h', hn ▸ Nat.le_add_right _ _, fun h => hs (componentsDisjoint_of_disjointStar h ha), hag⟩

theorem exists_acyclic_verdicts {O : Org} (hd : O.H.disjointSource = true) (ha : O.atomicPairs = true) :
    ∃ O' : Org, O'.wellFormed = true ∧ ∀ (I : Input) (q : Question), Supplied.checkWF I.toA O.n = true →
      Supplied.checkQ I.toA O.n q = true →
        semanticAnswer { I with org := O' } q = semanticAnswer { I with org := O } q := by
  obtain ⟨O', h', -, -, hag⟩ := exists_acyclic hd ha
  refine ⟨O', h', fun I q hw hq => ?_⟩
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congr fun k hk b _ => hag k (whole_lt hw hq k hk) b

theorem of_wellFormed {P : Atoms → Prop} {K : List Key} {B : List ℕ}
    (hP : ∀ A A' : Atoms, (∀ k ∈ K, ∀ b ∈ B, (A.holds k b ↔ A'.holds k b)) → P A → P A')
    (h : ∀ O : Org, O.wellFormed = true → P O.atoms) {O : Org} (hd : O.H.disjointSource = true)
    (ha : O.atomicPairs = true) : P O.atoms := by
  obtain ⟨O', h', -, -, hag⟩ := exists_org_agree (organizational_of_disjoint hd ha) K B 0
  exact hP _ _ hag (h O' h')

/-! ## One disjointness clause -/

/-- The same blobs, with every bearer read through `f`. -/
def relabel (O : Org) (f : ℕ → ℕ) : Org := ⟨O.n, O.H, fun x => (O.μ x).map f⟩

theorem constituentOf_map {n : ℕ} (H : FinHigraph n) (μ : Fin n → List ℕ) (f : ℕ → ℕ) (x : Fin n) (b : ℕ) :
    ConstituentOf H (fun x => (μ x).map f) x b ↔ ∃ m, f m = b ∧ ConstituentOf H μ x m := by
  simp only [ConstituentOf, List.mem_map]
  constructor
  · rintro ⟨a, h1, h2, m, hm, e⟩; exact ⟨m, e, a, h1, h2, hm⟩
  · rintro ⟨m, e, a, h1, h2, hm⟩; exact ⟨a, h1, h2, m, hm, e⟩

theorem means_map {n : ℕ} (H : FinHigraph n) (μ : Fin n → List ℕ) (f : ℕ → ℕ) (x : Fin n) (b : ℕ) :
    OrdMeans H (fun x => (μ x).map f) x (.atom b) ↔ ∃ m, f m = b ∧ OrdMeans H μ x (.atom m) := by
  constructor
  · intro h
    suffices key : ∀ x (v : Value ℕ), OrdMeans H (fun x => (μ x).map f) x v → ∀ b', v = .atom b' →
        ∃ m, f m = b' ∧ OrdMeans H μ x (.atom m) from key _ _ h b rfl
    intro x v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => intro b' e; cases e; obtain ⟨m, hm, e⟩ := List.mem_map.1 h2; exact ⟨m, e, .atom h1 hm⟩
    | union h1 hp hy _ ih => intro b' e; obtain ⟨m, e, h⟩ := ih b' e; exact ⟨m, e, .union h1 hp hy h⟩
    | prod _ _ _ => intro b' e; cases e
    | nil => trivial
    | cons _ _ _ _ _ => trivial
  · rintro ⟨m, rfl, h⟩
    suffices key : ∀ x (v : Value ℕ), OrdMeans H μ x v → ∀ m, v = .atom m →
        OrdMeans H (fun x => (μ x).map f) x (.atom (f m)) from key _ _ h m rfl
    intro x v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => intro b' e; cases e; exact .atom h1 (List.mem_map_of_mem h2)
    | union h1 hp hy _ ih => intro b' e; exact .union h1 hp hy (ih b' e)
    | prod _ _ _ => intro b' e; cases e
    | nil => trivial
    | cons _ _ _ _ _ => trivial

theorem holds_relabel (O : Org) (f : ℕ → ℕ) (k : Key) (b : ℕ) :
    (relabel O f).atoms.holds k b ↔ ∃ m, f m = b ∧ O.atoms.holds k m := by
  cases k with
  | constituent X =>
    show (∃ h : X < O.n, ConstituentOf O.H (fun x => (O.μ x).map f) ⟨X, h⟩ b) ↔
      ∃ m, f m = b ∧ ∃ h : X < O.n, ConstituentOf O.H O.μ ⟨X, h⟩ m
    simp only [constituentOf_map]; tauto
  | member X =>
    show (∃ h : X < O.n, OrdMeans O.H (fun x => (O.μ x).map f) ⟨X, h⟩ (.atom b)) ↔
      ∃ m, f m = b ∧ ∃ h : X < O.n, OrdMeans O.H O.μ ⟨X, h⟩ (.atom m)
    simp only [means_map]; tauto
  | inComponent X c =>
    show (∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧ ∃ y ∈ O.H.component ⟨X, h⟩ c,
        ConstituentOf O.H (fun x => (O.μ x).map f) y b) ↔
      ∃ m, f m = b ∧ ∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧ ∃ y ∈ O.H.component ⟨X, h⟩ c,
        ConstituentOf O.H O.μ y m
    simp only [constituentOf_map]
    constructor
    · rintro ⟨h, hp, y, hy, m, e, hc⟩; exact ⟨m, e, h, hp, y, hy, hc⟩
    · rintro ⟨m, e, h, hp, y, hy, hc⟩; exact ⟨h, hp, y, hy, m, e, hc⟩
  | reaches X ℓ =>
    show (∃ h : X < O.n, ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ (O.μ y).map f ∧ O.H.SubStar a y ∧
        ∃ k ≤ ℓ, O.H.Walk k a ⟨X, h⟩) ↔
      ∃ m, f m = b ∧ ∃ h : X < O.n, ∃ y a : Fin O.n, O.H.sub y = [] ∧ m ∈ O.μ y ∧ O.H.SubStar a y ∧
        ∃ k ≤ ℓ, O.H.Walk k a ⟨X, h⟩
    simp only [List.mem_map]
    constructor
    · rintro ⟨h, y, a, h1, ⟨m, hm, e⟩, h2⟩; exact ⟨m, e, h, y, a, h1, hm, h2⟩
    · rintro ⟨m, e, h, y, a, h1, hm, h2⟩; exact ⟨h, y, a, h1, ⟨m, hm, e⟩, h2⟩

theorem exists_presentation {A : Atoms} (h : Structural A) (keys : List Key) (bearers : List ℕ) (N : ℕ) :
    ∃ O : Org, O.H.acyclicCheck = true ∧ O.H.disjointStar = true ∧ N ≤ O.n ∧
      ∀ k ∈ keys, ∀ b ∈ bearers, (O.atoms.holds k b ↔ A.holds k b) := by
  classical
  have mono {X b j k} (hjk : j ≤ k) (hr : A.reaches b X j) : A.reaches b X k := by
    induction hjk with
    | refl => exact hr
    | step _ ih => exact h.reaches_succ _ _ _ ih
  let len : Key → ℕ := fun k => match k with | .reaches _ ℓ => ℓ | _ => 0
  let lab : Key → ℕ := fun k => match k with | .inComponent _ c => c | _ => 0
  let M := N + (keys.map Key.whole).sum + 1
  let L := (keys.map len).sum
  let P : ℕ → Prop := fun X => ∃ c b, A.inComponent X c b
  -- a component of each constituent of a whole with components
  let w : ℕ → ℕ → ℕ := fun X b => if e : ∃ c, A.inComponent X c b then e.choose else 0
  have hw : ∀ {X b}, (∃ c, A.inComponent X c b) → A.inComponent X (w X b) b := fun {X b} e => by
    simp only [w, dite_eq_left e]; exact e.choose_spec
  -- the copy `j` of the bearer `b` stands in the component `j` of every whole with components
  let copies : List ℕ := bearers.flatMap fun b => (keys.map lab ++ keys.map fun k => w k.whole b).map (Nat.pair b)
  let C : ℕ → ℕ → Prop := fun X n => n ∈ copies ∧ A.constituent X n.unpair.1 ∧
    (P X → A.inComponent X n.unpair.2 n.unpair.1)
  let B : Atoms := ⟨fun X n => C X n, fun X n => n ∈ copies ∧ A.member X n.unpair.1,
    fun X c n => n ∈ copies ∧ c = n.unpair.2 ∧ A.inComponent X c n.unpair.1,
    fun n X ℓ => if min ℓ L = 0 then C X n else n ∈ copies ∧ A.reaches n.unpair.1 X (min ℓ L)⟩
  have hCr : ∀ {X n}, C X n → ∀ ℓ, A.reaches n.unpair.1 X ℓ := fun hC ℓ =>
    mono (Nat.zero_le ℓ) ((h.reaches_zero _ _).2 hC.2.1)
  have hB : Organizational B := by
    refine ⟨fun X n => by simp [B], fun X n ℓ hr => ?_, fun X n hm => ⟨hm.1, h.constituent_of_member _ _ hm.2,
      fun ⟨c, b, hc⟩ => absurd hm.2 (h.components X ⟨c, b, hc⟩ _).1⟩, ?_,
      fun X n c₁ c₂ c₃ h₁ h₂ _ => .inl (h₁.2.1.trans h₂.2.1.symm)⟩
    · simp only [B] at hr ⊢
      split at hr
      · split
        · exact hr
        · exact ⟨hr.1, hCr hr _⟩
      · rw [ite_eq_right (by omega)]; exact ⟨hr.1, mono (by omega) hr.2⟩
    · rintro X ⟨c, n₀, -, -, hc⟩ n
      have hP : P X := ⟨_, _, hc⟩
      refine ⟨fun hm => (h.components X hP _).1 hm.2, fun hC => ⟨_, hC.1, rfl, hC.2.2 hP⟩, ?_⟩
      rintro ⟨c', hn, rfl, hc'⟩
      exact ⟨hn, (h.components X hP _).2.2 ⟨_, hc'⟩, fun _ => hc'⟩
  have hmem : ∀ {k n}, B.holds k n → n ∈ copies := by
    intro k n hk
    cases k with
    | constituent X => exact hk.1
    | member X => exact hk.1
    | inComponent X c => exact hk.1
    | reaches X ℓ => simp only [Atoms.holds, B] at hk; split at hk <;> exact hk.1
  obtain ⟨O, hO, hn, hs, hag⟩ := exists_org_eq hB (N := M) (L := L) (R := copies.sum + 1)
    (fun k n _ hk => by have := List.single_le_sum (by simp) _ (hmem hk); omega)
    (fun X n ℓ _ hr => by
      simp only [B, Nat.min_self] at hr ⊢
      split at hr
      · split
        · exact hr
        · exact ⟨hr.1, hCr hr _⟩
      · rw [ite_eq_right (by omega)]; exact ⟨hr.1, mono (by omega) hr.2⟩)
  refine ⟨relabel O fun n => n.unpair.1, O.acyclic_of_wellFormed hO,
    hs fun X n c₁ c₂ h₁ h₂ => h₁.2.1.trans h₂.2.1.symm,
    show N ≤ O.n by rw [hn]; exact (show N ≤ M by omega).trans (Nat.le_add_right _ _), fun k hk b hb => ?_⟩
  have hM : k.whole < M := by
    have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Key.whole) hk); omega
  have hl : len k ≤ L := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := len) hk)
  have cw : Nat.pair b (w k.whole b) ∈ copies := List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨_,
    List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩), rfl⟩⟩
  have cl : Nat.pair b (lab k) ∈ copies := List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨_,
    List.mem_append_left _ (List.mem_map.2 ⟨k, hk, rfl⟩), rfl⟩⟩
  have hC : A.constituent k.whole b → C k.whole (Nat.pair b (w k.whole b)) := fun hc => by
    refine ⟨cw, by simpa using hc, fun hP => ?_⟩
    simpa using hw ((h.components _ hP b).2.1 hc)
  rw [holds_relabel]
  simp only [hag k hM]
  cases k with
  | constituent X =>
    exact ⟨fun ⟨n, e, hn⟩ => e ▸ hn.2.1, fun hc => ⟨_, by simp, hC hc⟩⟩
  | member X =>
    exact ⟨fun ⟨n, e, hn⟩ => e ▸ hn.2, fun hc => ⟨_, by simp, cw, by simpa [Atoms.holds] using hc⟩⟩
  | inComponent X c =>
    exact ⟨fun ⟨n, e, hn⟩ => e ▸ hn.2.2, fun hc => ⟨_, by simp, cl, by simp [lab], by simpa [Atoms.holds] using hc⟩⟩
  | reaches X ℓ =>
    simp only [len] at hl
    simp only [Atoms.holds, B, Nat.min_eq_left hl]
    split
    · rename_i h0; subst h0
      rw [h.reaches_zero]
      exact ⟨fun ⟨n, e, hn⟩ => e ▸ hn.2.1, fun hc => ⟨_, by simp, hC hc⟩⟩
    · exact ⟨fun ⟨n, e, hn⟩ => e ▸ hn.2, fun hc => ⟨_, by simp, cw, by simpa [Atoms.holds] using hc⟩⟩

theorem exists_presentation_atomicPairs {A : Atoms} (h : Structural A) (keys : List Key) (bearers : List ℕ) (N : ℕ) :
    ∃ O : Org, O.H.acyclicCheck = true ∧ O.atomicPairs = true ∧ N ≤ O.n ∧
      ∀ k ∈ keys, ∀ b ∈ bearers, (O.atoms.holds k b ↔ A.holds k b) := by
  obtain ⟨O, hc, -, hn, hag⟩ := exists_presentation h keys bearers (N + (keys.map Key.whole).sum + 1)
  obtain ⟨O', ha, hn', hc', hag'⟩ := exists_atomicPairs O
  refine ⟨O', hc' hc, ha, by omega, fun k hk b hb => (hag' k ?_ b).trans (hag k hk b hb)⟩
  have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Key.whole) hk)
  omega

theorem semanticAnswerOver_presentations (N : ℕ) (I : InputA) (q : Question) :
    semanticAnswerOver {A | ∃ O : Org, N ≤ O.n ∧ A = O.atoms} I q = semanticAnswerOver {A | Structural A} I q ∧
      semanticAnswerOver
          {A | ∃ O : Org, O.H.acyclicCheck = true ∧ O.H.disjointStar = true ∧ N ≤ O.n ∧ A = O.atoms} I q =
        semanticAnswerOver {A | Structural A} I q ∧
      semanticAnswerOver
          {A | ∃ O : Org, O.H.acyclicCheck = true ∧ O.atomicPairs = true ∧ N ≤ O.n ∧ A = O.atoms} I q =
        semanticAnswerOver {A | Structural A} I q := by
  refine ⟨semanticAnswerOver_congr fun a => ⟨?_, ?_⟩, semanticAnswerOver_congr fun a => ⟨?_, ?_⟩,
    semanticAnswerOver_congr fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨O, -, rfl⟩, h⟩; exact ⟨_, structural_atoms O, h⟩
  · rintro ⟨A, hA, h⟩
    obtain ⟨O, -, -, hN, hag⟩ := exists_presentation hA (relevantKeys I q) I.candBearers N
    exact ⟨_, ⟨O, hN, rfl⟩, (possibleAnsA_congr hag a).2 h⟩
  · rintro ⟨_, ⟨O, -, -, -, rfl⟩, h⟩; exact ⟨_, structural_atoms O, h⟩
  · rintro ⟨A, hA, h⟩
    obtain ⟨O, hc, hs, hN, hag⟩ := exists_presentation hA (relevantKeys I q) I.candBearers N
    exact ⟨_, ⟨O, hc, hs, hN, rfl⟩, (possibleAnsA_congr hag a).2 h⟩
  · rintro ⟨_, ⟨O, -, -, -, rfl⟩, h⟩; exact ⟨_, structural_atoms O, h⟩
  · rintro ⟨A, hA, h⟩
    obtain ⟨O, hc, ha, hN, hag⟩ := exists_presentation_atomicPairs hA (relevantKeys I q) I.candBearers N
    exact ⟨_, ⟨O, hc, ha, hN, rfl⟩, (possibleAnsA_congr hag a).2 h⟩

end Cascade.Organization.Supplier.Presentations
