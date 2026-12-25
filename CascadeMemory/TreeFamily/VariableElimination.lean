import Mathlib

/-!
# Eliminating the nodes of any network of constraints

A node of a network is removed by replacing the constraints that mention it by one constraint on the other nodes they
mention, satisfied when some value of the node satisfies them all.  This is exact for every network and every order of
elimination (`sat_eliminateAll`).  If no step involves more than `m` nodes, the eliminated one included, and no node has
more than `d ≥ 1` values, then eliminating `n` nodes from `e` constraints takes at most `(e + n) * d ^ m` evaluations of
constraints (`evaluations_le`).

A tree eliminated from the leaves, every node before its parent, has `m ≤ 2`; if the constraints may also mention the
nodes of a set `s`, none of them eliminated before another node, then `m ≤ s.card + 2` (`maxInvolved_le`, with `s` empty
for a tree).  A single cycle, with constraints on its consecutive pairs `i, i + 1` in `Fin (n + 1)` and eliminated in
cyclic order, has `m ≤ 3` (`maxInvolved_cycle_le`).  A star with `n + 1` nodes, eliminated from its centre, has
`n + 1 ≤ m` (`le_maxInvolved_star`).
-/

set_option autoImplicit false

namespace Cascade.TreeFamily.VariableElimination

variable {K : Type} {V : K → Type}

/-- A condition on the values at the nodes of its scope. -/
structure Constraint (V : K → Type) where
  scope : Finset K
  Holds : (∀ k, V k) → Prop
  congr {x y : ∀ k, V k} : (∀ k ∈ scope, x k = y k) → (Holds x ↔ Holds y)

/-- The assignments of the network. -/
def Sat (cs : List (Constraint V)) (x : ∀ k, V k) : Prop := ∀ c ∈ cs, c.Holds x

variable [DecidableEq K]

/-- The constraints that mention `k`. -/
def bucket (k : K) (cs : List (Constraint V)) : List (Constraint V) := cs.filter (k ∈ ·.scope)

/-- The nodes involved in eliminating `k`: itself and those that share a constraint with it. -/
def involved (k : K) (cs : List (Constraint V)) : Finset K :=
  insert k ((bucket k cs).foldr (fun c s => c.scope ∪ s) ∅)

theorem scope_subset_involved {k : K} {cs : List (Constraint V)} {c : Constraint V} (hc : c ∈ bucket k cs) :
    c.scope ⊆ involved k cs := by
  refine .trans ?_ (Finset.subset_insert _ _)
  generalize bucket k cs = b at hc
  induction b with
  | nil => simp at hc
  | cons c' b ih =>
    obtain rfl | hc := List.mem_cons.1 hc
    exacts [Finset.subset_union_left, (ih hc).trans Finset.subset_union_right]

/-- Replace the constraints that mention `k` by one on the other nodes involved. -/
def eliminate (k : K) (cs : List (Constraint V)) : List (Constraint V) :=
  { scope := (involved k cs).erase k
    Holds := fun x => ∃ v, Sat (bucket k cs) (Function.update x k v)
    congr := fun {x y} h => exists_congr fun v => forall₂_congr fun c hc => c.congr fun j hj => by
      by_cases e : j = k
      · subst e; simp
      · simp [e, h j (Finset.mem_erase.2 ⟨e, scope_subset_involved hc hj⟩)] } :: cs.filter (k ∉ ·.scope)

theorem sat_eliminate (k : K) (cs : List (Constraint V)) (x : ∀ k, V k) :
    Sat (eliminate k cs) x ↔ ∃ v, Sat cs (Function.update x k v) := by
  have free (c : Constraint V) (hc : k ∉ c.scope) v : c.Holds (Function.update x k v) ↔ c.Holds x :=
    c.congr fun j hj => Function.update_of_ne (by rintro rfl; exact hc hj) _ _
  simp only [eliminate, Sat, List.forall_mem_cons, bucket, List.mem_filter, decide_eq_true_eq, and_imp]
  constructor
  · rintro ⟨⟨v, h⟩, h'⟩
    exact ⟨v, fun c hc => if hk : k ∈ c.scope then h c hc hk else (free c hk v).2 (h' c hc hk)⟩
  · rintro ⟨v, h⟩
    exact ⟨⟨v, fun c hc _ => h c hc⟩, fun c hc hk => (free c hk v).1 (h c hc)⟩

/-- Eliminate the listed nodes in order. -/
def eliminateAll : List K → List (Constraint V) → List (Constraint V)
  | [], cs => cs
  | k :: ks, cs => eliminateAll ks (eliminate k cs)

theorem sat_eliminateAll : ∀ (ks : List K) (cs : List (Constraint V)) (x : ∀ k, V k),
    Sat (eliminateAll ks cs) x ↔ ∃ y, (∀ k ∉ ks, y k = x k) ∧ Sat cs y
  | [], cs, x => ⟨fun h => ⟨x, fun _ _ => rfl, h⟩, fun ⟨y, h, hy⟩ => funext (fun k => h k (by simp)) ▸ hy⟩
  | k :: ks, cs, x => by
    simp only [eliminateAll, sat_eliminateAll ks, sat_eliminate]
    constructor
    · rintro ⟨y, h, v, hy⟩
      refine ⟨_, fun j hj => ?_, hy⟩
      rw [List.mem_cons, not_or] at hj
      rw [Function.update_of_ne hj.1, h j hj.2]
    · rintro ⟨y, h, hy⟩
      refine ⟨Function.update y k (if k ∈ ks then y k else x k), fun j hj => ?_, y k, by simpa using hy⟩
      by_cases e : j = k
      · subst e; simp [hj]
      · rw [Function.update_of_ne e, h j (by simp [e, hj])]

/-- The largest number of nodes involved in one step, one more than the width of the elimination order. -/
def maxInvolved : List K → List (Constraint V) → ℕ
  | [], _ => 0
  | k :: ks, cs => max (involved k cs).card (maxInvolved ks (eliminate k cs))

theorem maxInvolved_le (parent : K → K) (s : Finset K) : ∀ (ks : List K) (cs : List (Constraint V)),
    (∀ k ∈ ks, parent k ∈ ks) → ks.Pairwise (fun a b => a ∉ insert (parent b) s) →
    (∀ c ∈ cs, ∃ j ∈ ks, c.scope ⊆ insert j (insert (parent j) s)) → maxInvolved ks cs ≤ s.card + 2
  | [], _, _, _, _ => Nat.zero_le _
  | k :: ks, cs, hp, ho, h => by
    obtain ⟨hk, ho⟩ := List.pairwise_cons.1 ho
    have hi : involved k cs ⊆ insert k (insert (parent k) s) := by
      have (b : List (Constraint V)) (hb : ∀ c ∈ b, c.scope ⊆ insert k (insert (parent k) s)) :
          b.foldr (fun c s => c.scope ∪ s) ∅ ⊆ insert k (insert (parent k) s) := by
        induction b with
        | nil => simp
        | cons c b ih =>
          exact Finset.union_subset (hb c (by simp)) (ih fun c hc => hb c (by simp [hc]))
      refine Finset.insert_subset (by simp) (this _ fun c hc => ?_)
      obtain ⟨hc, hkc⟩ := List.mem_filter.1 hc
      obtain ⟨j, hj, hs⟩ := h c hc
      obtain rfl | hj := List.mem_cons.1 hj
      · exact hs
      · obtain rfl | h' := Finset.mem_insert.1 (hs (of_decide_eq_true hkc))
        exacts [hs, absurd h' (hk j hj)]
    refine max_le ((Finset.card_le_card hi).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_insert_le _ _)))) ?_
    obtain _ | ⟨k', ks⟩ := ks
    · exact Nat.zero_le _
    -- a scope that only the eliminated node accounted for is accounted for by its parent
    have up (S : Finset K) (hS : k ∉ S) (hs : S ⊆ insert k (insert (parent k) s)) :
        ∃ j ∈ k' :: ks, S ⊆ insert j (insert (parent j) s) := by
      have hs := (Finset.subset_insert_iff_of_notMem hS).1 hs
      obtain e | hm := List.mem_cons.1 (hp k (by simp))
      · refine ⟨k', by simp, fun i hi => ?_⟩
        obtain rfl | h := Finset.mem_insert.1 (hs hi)
        exacts [absurd (e ▸ hi) hS, by simp [h]]
      · exact ⟨_, hm, hs.trans (Finset.insert_subset_insert _ (Finset.subset_insert _ _))⟩
    refine maxInvolved_le parent s (k' :: ks) _ (fun j hj => ?_) ho fun c hc => ?_
    · exact (List.mem_cons.1 (hp j (List.mem_cons_of_mem _ hj))).resolve_left fun e =>
        hk j hj (by simp [e])
    · obtain rfl | hc := List.mem_cons.1 hc
      · exact up _ (Finset.notMem_erase _ _) ((Finset.erase_subset _ _).trans hi)
      · obtain ⟨hc, hkc⟩ := List.mem_filter.1 hc
        obtain ⟨j, hj, hs⟩ := h c hc
        obtain rfl | hj := List.mem_cons.1 hj
        exacts [up _ (of_decide_eq_true hkc) hs, ⟨j, hj, hs⟩]

theorem maxInvolved_cycle_le {n : ℕ} {V : Fin (n + 1) → Type} (cs : List (Constraint V))
    (h : ∀ c ∈ cs, ∃ i, c.scope ⊆ {i, i + 1}) : maxInvolved (List.finRange (n + 1)) cs ≤ 3 := by
  refine maxInvolved_le (fun i => if i = Fin.last n then i else i + 1) {Fin.last n} _ cs
    (fun _ _ => List.mem_finRange _) ((List.pairwise_lt_finRange _).imp fun {a b} hab => ?_) fun c hc => ?_
  · have ha : a ≠ Fin.last n := (hab.trans_le (Fin.le_last b)).ne
    have hb : a ≠ if b = Fin.last n then b else b + 1 := by
      split_ifs with e
      · exact hab.ne
      · exact (hab.trans (Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 e))).ne
    simp [ha, hb]
  · obtain ⟨i, hi⟩ := h c hc
    by_cases e : i = Fin.last n
    · refine ⟨0, List.mem_finRange _, hi.trans ?_⟩
      subst e
      intro j hj
      simp only [Fin.last_add_one, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      tauto
    · refine ⟨i, List.mem_finRange _, hi.trans ?_⟩
      intro j hj
      simp only [e, if_false, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      tauto

theorem le_maxInvolved_star {n : ℕ} {V : Fin (n + 1) → Type} (cs : List (Constraint V))
    (h : ∀ i : Fin n, ∃ c ∈ cs, c.scope = {0, i.succ}) (ks : List (Fin (n + 1))) :
    n + 1 ≤ maxInvolved (0 :: ks) cs := by
  have : involved 0 cs = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    refine Fin.cases (by simp [involved]) (fun i => ?_) j
    obtain ⟨c, hc, e⟩ := h i
    exact scope_subset_involved (c := c) (by simp [bucket, hc, e]) (by simp [e])
  exact le_max_of_le_left (by simp [this])

variable [∀ k, Fintype (V k)]

/-- The evaluations of constraints when each step tests every constraint that mentions the node at every assignment of
the nodes involved. -/
def evaluations : List K → List (Constraint V) → ℕ
  | [], _ => 0
  | k :: ks, cs => (∏ j ∈ involved k cs, Fintype.card (V j)) * (bucket k cs).length + evaluations ks (eliminate k cs)

theorem evaluations_le {d : ℕ} (h1 : 1 ≤ d) (hd : ∀ k, Fintype.card (V k) ≤ d) :
    ∀ (ks : List K) (cs : List (Constraint V)),
    evaluations ks cs ≤ (cs.length + ks.length) * d ^ maxInvolved ks cs
  | [], _ => Nat.zero_le _
  | k :: ks, cs => by
    set D := d ^ maxInvolved (k :: ks) cs
    have h₁ : ∏ j ∈ involved k cs, Fintype.card (V j) ≤ D :=
      (Finset.prod_le_pow_card _ _ _ fun j _ => hd j).trans (Nat.pow_le_pow_right h1 (le_max_left _ _))
    have h₂ := (evaluations_le h1 hd ks (eliminate k cs)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right (involved k cs).card _)))
    have h₃ : (bucket k cs).length + (eliminate k cs).length = cs.length + 1 := by
      have := List.length_eq_length_filter_add (l := cs) (k ∈ ·.scope)
      simp only [eliminate, bucket, List.length_cons, decide_not]
      omega
    calc _ ≤ D * (bucket k cs).length + ((eliminate k cs).length + ks.length) * D :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h₁) h₂
      _ = ((bucket k cs).length + (eliminate k cs).length + ks.length) * D := by ring
      _ = _ := by rw [h₃, List.length_cons]; ring

end Cascade.TreeFamily.VariableElimination
