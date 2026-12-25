import CascadeMemory.Organization.Supplier.Realization

/-!
# One atomic blob for each bearer

Every presentation of an organization, well formed or not, has one with pairwise disjoint atomic blobs that says the
same of its wholes, at every key and every bearer (`exists_atomicPairs`), and is acyclic when it is.  So the clause of
`Org.wellFormed` on atomic blobs, taken without the one on components, asks nothing of what a presentation says.

The construction gives each bearer an atomic blob of its own and puts these into the old atomic blobs.  It does not
keep the clause on components: blobs in two components that held one bearer now share a strict descendant.
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.AtomicBlobs
open Cascade Cascade.Reference Cascade.FinHigraph Realization

/-- Each bearer below `R` gets an atomic blob of its own; the old atomic blobs contain those of their bearers. -/
def splitH {n : ℕ} (H : FinHigraph n) (μ : Fin n → List ℕ) (R : ℕ) : FinHigraph (n + R) where
  sub := Fin.addCases (fun x => if H.sub x = [] then ((List.finRange R).filter fun b => b.val ∈ μ x).map (Fin.natAdd n)
          else (H.sub x).map (Fin.castAdd R)) fun _ => []
  comp := fun x y => Fin.addCases (fun x => Fin.addCases (fun y => H.comp x y) (fun _ => 0) y) (fun _ => 0) x
  edge := H.edge.map fun e => (Fin.castAdd R e.1, Fin.castAdd R e.2)

def splitμ (n R : ℕ) : Fin (n + R) → List ℕ := Fin.addCases (fun _ => []) fun b => [b.val]

def split (O : Org) (R : ℕ) : Org := ⟨O.n + R, splitH O.H O.μ R, splitμ O.n R⟩

variable {n R : ℕ} {H : FinHigraph n} {μ : Fin n → List ℕ}

abbrev old (x : Fin n) : Fin (n + R) := Fin.castAdd R x

abbrev new (b : Fin R) : Fin (n + R) := Fin.natAdd n b

theorem old_or_new (z : Fin (n + R)) : (∃ x, z = old x) ∨ ∃ b, z = new b :=
  Fin.addCases (motive := fun z : Fin (n + R) => (∃ x, z = old x) ∨ ∃ b, z = new b)
    (fun x => .inl ⟨x, rfl⟩) (fun b => .inr ⟨b, rfl⟩) z

theorem old_ne_new {x : Fin n} {b : Fin R} : old (R := R) x ≠ new b := fun h => by
  have := congrArg Fin.val h; simp at this; omega

theorem old_inj {x y : Fin n} : old (R := R) x = old y ↔ x = y := (Fin.castAdd_injective n R).eq_iff

theorem new_inj {x y : Fin R} : new (n := n) x = new y ↔ x = y := (Fin.natAdd_injective R n).eq_iff

theorem sub_new (b : Fin R) : (splitH H μ R).sub (new b) = [] := by simp only [splitH, new, Fin.addCases_right]

theorem mu_new (b : Fin R) : (splitμ n R) (new b) = [b.val] := Fin.addCases_right b

theorem mu_old (x : Fin n) : (splitμ n R) (old x) = [] := Fin.addCases_left x

theorem sub_old (x : Fin n) : (splitH H μ R).sub (old x) = if H.sub x = [] then
    ((List.finRange R).filter fun b => b.val ∈ μ x).map (Fin.natAdd n) else (H.sub x).map (Fin.castAdd R) :=
  by simp only [splitH, old, Fin.addCases_left]

theorem comp_old (x y : Fin n) : (splitH H μ R).comp (old x) (old y) = H.comp x y := by
  simp [splitH, old]

theorem comp_new (x : Fin n) (b : Fin R) : (splitH H μ R).comp (old x) (new b) = 0 := by
  simp [splitH, old, new]

theorem old_mem {x y : Fin n} : old y ∈ (splitH H μ R).sub (old x) ↔ y ∈ H.sub x := by
  rw [sub_old]
  split
  · rename_i h; simp only [h, List.not_mem_nil, iff_false, List.mem_map, not_exists, not_and]
    exact fun b _ e => old_ne_new e.symm
  · simp only [List.mem_map]
    exact ⟨fun ⟨z, hz, e⟩ => old_inj.1 e ▸ hz, fun h => ⟨y, h, rfl⟩⟩

theorem new_mem {x : Fin n} {b : Fin R} : new b ∈ (splitH H μ R).sub (old x) ↔ H.sub x = [] ∧ b.val ∈ μ x := by
  rw [sub_old]
  split
  · rename_i h
    simp only [h, true_and, List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq]
    exact ⟨fun ⟨z, hz, e⟩ => new_inj.1 e ▸ hz, fun h => ⟨b, h, rfl⟩⟩
  · rename_i h
    simp only [h, false_and, iff_false, List.mem_map, not_exists, not_and]
    exact fun z _ e => old_ne_new e

theorem ex_sub {x : Fin n} {p : Fin (n + R) → Prop} : (∃ z ∈ (splitH H μ R).sub (old x), p z) ↔
    (∃ y ∈ H.sub x, p (old y)) ∨ (H.sub x = [] ∧ ∃ b : Fin R, b.val ∈ μ x ∧ p (new b)) := by
  constructor
  · rintro ⟨z, hz, h⟩
    rcases old_or_new z with ⟨y, rfl⟩ | ⟨b, rfl⟩
    · exact .inl ⟨y, old_mem.1 hz, h⟩
    · exact .inr ⟨(new_mem.1 hz).1, b, (new_mem.1 hz).2, h⟩
  · rintro (⟨y, hy, h⟩ | ⟨h0, b, hb, h⟩)
    exacts [⟨_, old_mem.2 hy, h⟩, ⟨_, new_mem.2 ⟨h0, hb⟩, h⟩]

theorem const_new (b' : Fin R) (b : ℕ) : ConstituentOf (splitH H μ R) (splitμ n R) (new b') b ↔ b = b' := by
  rw [constituentOf_iff, sub_new, mu_new]; simp

theorem const_old (hR : ∀ x, ∀ b ∈ μ x, b < R) (x : Fin n) (b : ℕ) :
    ConstituentOf (splitH H μ R) (splitμ n R) (old x) b ↔ ConstituentOf H μ x b := by
  constructor
  · rintro ⟨y, hs, h1, h2⟩
    suffices ∀ z, (splitH H μ R).SubStar z y → ∀ x, z = old x → ConstituentOf H μ x b from this _ hs _ rfl
    intro z hz
    induction hz using Relation.ReflTransGen.head_induction_on with
    | refl => rintro x rfl; rw [mu_old] at h2; cases h2
    | @head z w hzw hw ih =>
      rintro x rfl
      rcases old_or_new w with ⟨w, rfl⟩ | ⟨b', rfl⟩
      · exact (constituentOf_iff ..).2 (.inr ⟨w, old_mem.1 hzw, ih _ rfl⟩)
      · obtain rfl := (const_new b' b).1 ⟨y, hw, h1, h2⟩
        exact (constituentOf_iff ..).2 (.inl (new_mem.1 hzw))
  · rintro ⟨y, hs, h1, h2⟩
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl => exact (constituentOf_iff ..).2 (.inr ⟨new ⟨b, hR _ _ h2⟩, new_mem.2 ⟨h1, h2⟩, (const_new ..).2 rfl⟩)
    | head h _ ih => exact (constituentOf_iff ..).2 (.inr ⟨_, old_mem.2 h, ih⟩)

theorem part_old (x : Fin n) : (splitH H μ R).partitioned (old x) = H.partitioned x := by
  rw [Bool.eq_iff_iff, partitioned_iff, partitioned_iff, ex_sub]
  constructor
  · rintro (⟨y, hy, h⟩ | ⟨h0, b, -, h⟩) <;> rw [ex_sub] at h
    · rcases h with ⟨z, hz, h⟩ | ⟨h0, -⟩
      · rw [comp_old, comp_old] at h; exact ⟨y, hy, z, hz, h⟩
      · rw [h0] at hy; cases hy
    · rcases h with ⟨z, hz, h⟩ | ⟨-, c, -, h⟩
      · rw [h0] at hz; cases hz
      · rw [comp_new, comp_new] at h; exact (h rfl).elim
  · rintro ⟨y, hy, z, hz, h⟩
    exact .inl ⟨y, hy, _, old_mem.2 hz, by rwa [comp_old, comp_old]⟩

theorem means_old (hR : ∀ x, ∀ b ∈ μ x, b < R) (x : Fin n) (b : ℕ) :
    OrdMeans (splitH H μ R) (splitμ n R) (old x) (.atom b) ↔ OrdMeans H μ x (.atom b) := by
  constructor
  · intro h
    suffices key : ∀ z (v : Value ℕ), OrdMeans (splitH H μ R) (splitμ n R) z v → ∀ x, z = old x → v = .atom b →
        OrdMeans H μ x (.atom b) from key _ _ h _ rfl rfl
    intro z v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => rintro x rfl -; rw [mu_old] at h2; cases h2
    | @union _ w _ h1 hp hy hw ih =>
      rintro x rfl e
      rcases old_or_new w with ⟨w, rfl⟩ | ⟨b', rfl⟩
      · exact .union (List.ne_nil_of_mem (old_mem.1 hy)) (by rwa [part_old] at hp) (old_mem.1 hy) (ih _ rfl e)
      · subst e
        rcases (ordMeans_atom_iff ..).1 hw with ⟨-, h⟩ | ⟨-, _, h, -⟩
        · rw [mu_new] at h; obtain rfl := List.mem_singleton.1 h
          exact .atom (new_mem.1 hy).1 (new_mem.1 hy).2
        · rw [sub_new] at h; cases h
    | prod _ _ _ => rintro _ _ e; cases e
    | nil => trivial
    | cons _ _ _ _ _ => trivial
  · intro h
    suffices key : ∀ x (v : Value ℕ), OrdMeans H μ x v → v = .atom b →
        OrdMeans (splitH H μ R) (splitμ n R) (old x) (.atom b) from key _ _ h rfl
    intro x v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | @atom x d h1 h2 =>
      intro e; cases e
      refine (ordMeans_atom_iff ..).2 (.inr ⟨?_, new ⟨b, hR _ _ h2⟩, new_mem.2 ⟨h1, h2⟩,
        .atom (sub_new _) (by rw [mu_new]; simp)⟩)
      rw [part_old, ← Bool.not_eq_true, partitioned_iff, h1]; simp
    | union h1 hp hy _ ih =>
      intro e; exact (ordMeans_atom_iff ..).2 (.inr ⟨by rwa [part_old], _, old_mem.2 hy, ih e⟩)
    | prod _ _ _ => intro e; cases e
    | nil => trivial
    | cons _ _ _ _ _ => trivial

theorem walk_old {k : ℕ} {a : Fin (n + R)} {z : Fin n} :
    (splitH H μ R).Walk k a (old z) ↔ ∃ a', a = old a' ∧ H.Walk k a' z := by
  constructor
  · intro h
    suffices ∀ y, (splitH H μ R).Walk k a y → ∀ z, y = old z → ∃ a', a = old a' ∧ H.Walk k a' z from this _ h _ rfl
    clear h
    intro y hy
    induction hy with
    | nil => rintro z rfl; exact ⟨z, rfl, .nil _⟩
    | snoc _ he ih =>
      rintro z rfl
      obtain ⟨⟨u, v⟩, he', e⟩ := List.mem_map.1 he
      have e2 := (Prod.ext_iff.1 e).2; obtain rfl := (Prod.ext_iff.1 e).1
      obtain rfl := old_inj.1 (e2 : old (R := R) v = old z)
      obtain ⟨a', rfl, hw⟩ := ih _ rfl
      exact ⟨a', rfl, .snoc hw he'⟩
  · rintro ⟨a, rfl, h⟩
    induction h with
    | nil => exact .nil _
    | snoc _ he ih => exact .snoc ih (List.mem_map.2 ⟨_, he, rfl⟩)

theorem comp_ex (hR : ∀ x, ∀ b ∈ μ x, b < R) (x : Fin n) (c b : ℕ) (hp : H.partitioned x = true) :
    (∃ y ∈ (splitH H μ R).component (old x) c, ConstituentOf (splitH H μ R) (splitμ n R) y b) ↔
      ∃ y ∈ H.component x c, ConstituentOf H μ y b := by
  have h0 : H.sub x ≠ [] := fun h => by rw [partitioned_iff, h] at hp; simp at hp
  simp only [mem_component_iff, and_assoc]
  refine (ex_sub (p := fun y => (splitH H μ R).comp (old x) y = c ∧
    ConstituentOf (splitH H μ R) (splitμ n R) y b)).trans ?_
  simp only [h0, false_and, or_false, comp_old, const_old hR]

variable {O : Org}

theorem holds_split (hR : ∀ x, ∀ b ∈ O.μ x, b < R) {k : Key} (hk : k.whole < O.n) (b : ℕ) :
    (split O R).atoms.holds k b ↔ O.atoms.holds k b := by
  have hk' : k.whole < (split O R).n := Nat.lt_add_right R hk
  cases k with
  | constituent X =>
    exact ⟨fun ⟨_, h⟩ => ⟨hk, (const_old hR ⟨X, hk⟩ b).1 h⟩, fun ⟨_, h⟩ => ⟨hk', (const_old hR ⟨X, hk⟩ b).2 h⟩⟩
  | member X =>
    exact ⟨fun ⟨_, h⟩ => ⟨hk, (means_old hR ⟨X, hk⟩ b).1 h⟩, fun ⟨_, h⟩ => ⟨hk', (means_old hR ⟨X, hk⟩ b).2 h⟩⟩
  | inComponent X c =>
    have e := part_old (H := O.H) (μ := O.μ) (R := R) ⟨X, hk⟩
    exact ⟨fun ⟨_, hp, h⟩ => have hp := e.symm.trans hp; ⟨hk, hp, (comp_ex hR ⟨X, hk⟩ c b hp).1 h⟩,
      fun ⟨_, hp, h⟩ => ⟨hk', e.trans hp, (comp_ex hR ⟨X, hk⟩ c b hp).2 h⟩⟩
  | reaches X ℓ =>
    constructor
    · rintro ⟨_, y, a, h1, h2, h3, m, hm, hw⟩
      obtain ⟨a, rfl, hw'⟩ := (walk_old (H := O.H) (μ := O.μ) (R := R) (z := ⟨X, hk⟩)).1 hw
      obtain ⟨y, h3, h1, h2⟩ := (const_old hR a b).1 ⟨y, h3, h1, h2⟩
      exact ⟨hk, y, a, h1, h2, h3, m, hm, hw'⟩
    · rintro ⟨_, y, a, h1, h2, h3, m, hm, hw⟩
      obtain ⟨y, h3, h1, h2⟩ := (const_old hR a b).2 ⟨y, h3, h1, h2⟩
      exact ⟨hk', y, _, h1, h2, h3, m, hm, (walk_old (z := ⟨X, hk⟩)).2 ⟨a, rfl, hw⟩⟩

theorem split_atomicPairs : (split O R).atomicPairs = true := by
  simp only [Org.atomicPairs, List.all_eq_true, List.mem_finRange, true_implies]
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  simp only [Bool.or_eq_true]
  refine .inr (List.all_eq_true.2 fun b hb => ?_)
  rcases old_or_new (n := O.n) (R := R) x with ⟨x, rfl⟩ | ⟨b₁, rfl⟩
  · have hb : b ∈ splitμ O.n R (old x) := hb
    rw [mu_old] at hb; cases hb
  rcases old_or_new (n := O.n) (R := R) y with ⟨y, rfl⟩ | ⟨b₂, rfl⟩
  · have : (split O R).μ (old y) = [] := mu_old y
    simp [this]
  · have h1 : (split O R).μ (new b₁) = [b₁.val] := mu_new b₁
    have h2 : (split O R).μ (new b₂) = [b₂.val] := mu_new b₂
    rw [h1] at hb; obtain rfl := List.mem_singleton.1 hb
    rw [h2]
    have : b₁.val ≠ b₂.val := fun e => hxy (by rw [Fin.ext e])
    simp [this]

theorem split_acyclic (h : O.H.acyclicCheck = true) : (split O R).H.acyclicCheck = true := by
  refine (splitH O.H O.μ R).check_of_acyclic ((splitH O.H O.μ R).acyclic_of_rank
    (r := Fin.addCases (fun x => O.H.rankF O.n x + 1) fun _ => 0) fun x y hy => ?_)
  rcases old_or_new x with ⟨x, rfl⟩ | ⟨b, rfl⟩
  · rcases old_or_new y with ⟨y, rfl⟩ | ⟨b, rfl⟩
    · have := O.H.rankOK_of_check h x y (old_mem.1 hy)
      simpa [old] using this
    · simp [old, new]
  · rw [sub_new] at hy; cases hy

theorem exists_atomicPairs (O : Org) : ∃ O' : Org, O'.atomicPairs = true ∧ O.n ≤ O'.n ∧
    (O.H.acyclicCheck = true → O'.H.acyclicCheck = true) ∧
      ∀ k, k.whole < O.n → ∀ b, (O'.atoms.holds k b ↔ O.atoms.holds k b) :=
  ⟨split O (((List.finRange O.n).flatMap O.μ).sum + 1), split_atomicPairs, Nat.le_add_right _ _, split_acyclic,
    fun _ hk b => holds_split (fun x b hb => Nat.lt_succ_of_le (
      List.single_le_sum (by simp) _ (List.mem_flatMap.2 ⟨x, List.mem_finRange x, hb⟩))) hk b⟩

end Cascade.Organization.Supplier.AtomicBlobs
