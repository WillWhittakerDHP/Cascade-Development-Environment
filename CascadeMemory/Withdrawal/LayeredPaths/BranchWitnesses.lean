import CascadeMemory.Withdrawal.LayeredPaths.MinimalWithdrawals

/-!
# Minimal withdrawals on a path with branches

In a join tree with one blocker set per row, the path between two nodes has branches at its nodes, and once the values
on the path are given the branches are independent.  So a branch enters only through the withdrawals that open it at
each value of its node.  Suppose that with nothing withdrawn some whole opens the left end and some whole the right end,
but none both; that internal nodes have at most `k` values; and that at each of these at most `w` minimal withdrawals
open the branches.  Then `(k - 2) * w` takes the place of `k - 2` in the bound for paths
(`minimal_availWith_encard_le`), and for `k ≥ 2` and `w ≥ 1` this is attained (`branched_bound_attained`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {n : ℕ} {ρ : Type}

/-- Some path from `lo` to `ro` is available under `W` with its branches open: `A l x W` says that `W` opens the
branches at layer `l` when the value there is `x`. -/
def Layered.AvailWith (S : Layered n ρ) (A : ∀ l, S.V l → Finset ρ → Prop) (W : Finset ρ) : Prop :=
  ∃ p : S.Path, S.Avl W p ∧ (∀ l, A l (p l) W) ∧ p 0 = S.lo ∧ p (Fin.last n) = S.ro

theorem Layered.minimal_availWith_encard_le (S : Layered n ρ) {A : ∀ l, S.V l → Finset ρ → Prop} {k w : ℕ}
    (hA : ∀ l x, Monotone (A l x)) (h1 : ∃ p : S.Path, S.Avl ∅ p ∧ (∀ l, A l (p l) ∅) ∧ p 0 = S.lo)
    (h2 : ∃ p : S.Path, S.Avl ∅ p ∧ (∀ l, A l (p l) ∅) ∧ p (Fin.last n) = S.ro) (h3 : ¬ S.AvailWith A ∅)
    (hk : S.InternalCardLe k)
    (hw : ∀ l, l ≠ 0 → l ≠ Fin.last n → ∀ x, {W | Minimal (A l x) W}.encard ≤ w) :
    {W | Minimal (S.AvailWith A) W}.encard ≤ ∑ r ∈ range n, (n - r) * ((k - 2) * w) ^ r := by
  classical
  -- a value together with a minimal withdrawal that opens its branches
  let N (l) (x : S.V l) : Set (Finset ρ) := {W | Minimal (A l x) W ∧ (l = 0 ∨ l = Fin.last n → W = ∅)}
  have hN l x : (N l x).Finite := by
    by_cases h : l = 0 ∨ l = Fin.last n
    · exact (Set.finite_singleton ∅).subset fun W hW => hW.2 h
    · rw [not_or] at h
      exact (Set.finite_of_encard_le_coe (hw l h.1 h.2 x)).subset fun W hW => hW.1
  have := fun l x => (hN l x).to_subtype
  have hmin {l x} (h : A l x ∅) : Minimal (A l x) ∅ := ⟨h, fun _ _ _ => empty_subset _⟩
  have hemp {l x W} (h : A l x ∅) (hW : Minimal (A l x) W) : W = ∅ := subset_empty.1 (hW.2 h (empty_subset _))
  obtain ⟨P, hP, hPA, hP0⟩ := h1
  obtain ⟨Q, hQ, hQA, hQn⟩ := h2
  let S' : Layered n ρ :=
    { V := fun l => Σ x, N l x
      fin := fun l => Fintype.ofFinite _
      poss := fun i v v' => S.poss i v.1 v'.1
      B := fun i v v' => S.B i v.1 v'.1 ∪ v'.2
      lo := ⟨S.lo, ∅, hmin (hP0 ▸ hPA 0), fun _ => rfl⟩
      ro := ⟨S.ro, ∅, hmin (hQn ▸ hQA _), fun _ => rfl⟩ }
  let P' : S'.Path := fun l => ⟨P l, ∅, hmin (hPA l), fun _ => rfl⟩
  let Q' : S'.Path := fun l => ⟨Q l, ∅, hmin (hQA l), fun _ => rfl⟩
  have hP' : S'.Avl ∅ P' := fun i => ⟨(hP i).1, by simpa [S', P'] using (hP i).2⟩
  have hQ' : S'.Avl ∅ Q' := fun i => ⟨(hQ i).1, by simpa [S', Q'] using (hQ i).2⟩
  have ext {l} {x y : S.V l} (h : x = y) (hx hy) : (⟨x, ∅, hx⟩ : S'.V l) = ⟨y, ∅, hy⟩ := by subst h; rfl
  have havail : S'.Avail = S.AvailWith A := by
    ext W
    constructor
    · rintro ⟨p, hp, h0, hn⟩
      refine ⟨fun l => (p l).1, fun i => ⟨(hp i).1, union_subset_left (hp i).2⟩, fun l => ?_,
        congrArg Sigma.fst h0, congrArg Sigma.fst hn⟩
      refine hA l _ ?_ (p l).2.2.1.1
      induction l using Fin.cases with
      | zero => exact ((p 0).2.2.2 (.inl rfl)).le.trans (empty_subset _)
      | succ i => exact union_subset_right (hp i).2
    · rintro ⟨p, hp, hpA, h0, hn⟩
      choose m hm hmin' using fun l => exists_minimal_le_of_wellFoundedLT (A l (p l)) W (hpA l)
      have hv l (h : l = 0 ∨ l = Fin.last n) : m l = ∅ := by
        refine hemp ?_ (hmin' l)
        rcases h with rfl | rfl
        · exact h0 ▸ hP0 ▸ hPA 0
        · exact hn ▸ hQn ▸ hQA _
      refine ⟨fun l => ⟨p l, m l, hmin' l, hv l⟩, fun i => ⟨(hp i).1, union_subset (hp i).2 (hm _)⟩, ?_, ?_⟩
      · have := hv 0 (.inl rfl)
        exact Sigma.ext h0 (by simp only [S']; congr! 1; simp [h0])
      · have := hv _ (.inr rfl)
        exact Sigma.ext hn (by simp only [S']; congr! 1; simp [hn])
  have hcard : S'.InternalCardLe ((k - 2) * w + 2) := by
    intro l h0 hn
    have hne : P l ≠ Q l := fun h => S'.disj (by rwa [havail]) hP' (ext hP0 _ _) hQ' (ext hQn _ _) l (ext h _ _)
    have one {x} (hx : A l x ∅) : Nat.card (N l x) ≤ 1 := by
      have : Subsingleton (N l x) := ⟨fun a b => Subtype.ext ((hemp hx a.2.1).trans (hemp hx b.2.1).symm)⟩
      exact Finite.card_le_one_iff_subsingleton.2 this
    have le x : Nat.card (N l x) ≤ w := by
      have h := (Set.encard_le_encard (show N l x ⊆ _ from fun W hW => hW.1)).trans (hw l h0 hn x)
      rw [← (hN l x).cast_ncard_eq] at h
      exact_mod_cast h
    have : Nat.card (S'.V l) = ∑ x, Nat.card (N l x) := Nat.card_sigma
    rw [Fintype.card_eq_nat_card, this, ← add_sum_erase _ _ (mem_univ (P l)),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ (Q l)⟩)]
    have hc := sum_le_card_nsmul ((univ.erase (P l)).erase (Q l)) (fun x => Nat.card (N l x)) w fun x _ => le x
    rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ,
      smul_eq_mul] at hc
    have hk' := Nat.mul_le_mul_right w (Nat.sub_le_sub_right (hk l h0 hn) 2)
    have := one (hPA l)
    have := one (hQA l)
    rw [Nat.sub_sub, one_add_one_eq_two] at hc
    omega
  have := S'.minimal_encard_le _ ⟨P', hP', ext hP0 _ _⟩ ⟨Q', hQ', ext hQn _ _⟩ (by rwa [havail]) hcard
  rwa [havail] at this

/-! ## The bound is attained -/

/-- The values `a = inl false`, `b = inl true` and `c` more at every layer. -/
abbrev BVal (c : ℕ) := Bool ⊕ Fin c

/-- A report for every transition and `w` more for every layer. -/
abbrev BRep (n c w : ℕ) := (Fin n × BVal c × BVal c) ⊕ (Fin (n + 1) × Fin w)

variable {c w : ℕ}

/-- As in `SharpBound.sharp`, a transition is free if it leaves `b` or enters `a`, and otherwise has its own report. -/
abbrev branched (n c w : ℕ) : Layered n (BRep n c w) where
  V := fun _ => BVal c
  poss := fun _ _ _ => True
  B := fun i x y => if x = .inl true ∨ y = .inl false then ∅ else {.inl (i, x, y)}
  lo := .inl false
  ro := .inl true

/-- At a value other than `a` and `b`, a layer has one branch, with `w` values blocked by one report each. -/
def branchOpen (l : Fin (n + 1)) (x : BVal c) (W : Finset (BRep n c w)) : Prop :=
  ∀ e, x = .inr e → ∃ s, .inr (l, s) ∈ W

/-- A path that leaves `a` after layer `i`, joins `b` at layer `j`, and in between has the values `g` and branch
values. -/
abbrev Course (n c w : ℕ) :=
  Σ ij : {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2}, {l // l ∈ Ioo ij.1.1 ij.1.2} → Fin c × Fin w

/-- The values of a course. -/
def Course.path (g : Course n c w) (l : Fin (n + 1)) : BVal c :=
  if h : l ∈ Ioo g.1.1.1 g.1.1.2 then .inr (g.2 ⟨l, h⟩).1 else if l ≤ g.1.1.1 then .inl false else .inl true

open Classical in
/-- The reports that block a course. -/
noncomputable def Course.reports (g : Course n c w) : Finset (BRep n c w) :=
  univ.filter fun
    | .inl (m, x, y) => (x ≠ .inl true ∧ y ≠ .inl false) ∧ x = g.path m.castSucc ∧ y = g.path m.succ
    | .inr (l, s) => ∃ h, s = (g.2 ⟨l, h⟩).2

theorem Course.inl_mem (g : Course n c w) {m x y} : .inl (m, x, y) ∈ g.reports ↔
    (x ≠ .inl true ∧ y ≠ .inl false) ∧ x = g.path m.castSucc ∧ y = g.path m.succ := by simp [reports]

theorem Course.inr_mem (g : Course n c w) {l s} : .inr (l, s) ∈ g.reports ↔ ∃ h, s = (g.2 ⟨l, h⟩).2 := by
  simp [reports]

theorem Course.path_a (g : Course n c w) (l) : g.path l = .inl false ↔ l ≤ g.1.1.1 := by
  unfold path
  split_ifs with h h' <;> simp_all

theorem Course.path_b (g : Course n c w) (l) : g.path l = .inl true ↔ g.1.1.2 ≤ l := by
  have := g.1.2
  unfold path
  split_ifs with h h'
  · simpa using (mem_Ioo.1 h).2
  · simpa using h'.trans_lt this
  · simpa [not_le.1 h'] using h

theorem Course.avail (g : Course n c w) : (branched n c w).AvailWith branchOpen g.reports := by
  refine ⟨g.path, fun i => ⟨trivial, ?_⟩, fun l e he => ?_, (g.path_a 0).2 (Fin.zero_le _),
    (g.path_b _).2 (Fin.le_last _)⟩
  · simp only
    split_ifs with h
    · exact empty_subset _
    · simpa [inl_mem, not_or] using h
  · have h : l ∈ Ioo g.1.1.1 g.1.1.2 := by
      rw [mem_Ioo, ← not_le, ← not_le, ← g.path_a, ← g.path_b, he]; simp
    exact ⟨(g.2 ⟨l, h⟩).2, g.inr_mem.2 ⟨h, rfl⟩⟩

theorem Course.eq_path (g : Course n c w) {W : Finset (BRep n c w)} (hW : W ⊆ g.reports)
    {q : Fin (n + 1) → BVal c} (hq : (branched n c w).Avl W q) (h0 : q 0 = .inl false)
    (hn : q (Fin.last n) = .inl true) : q = g.path := by
  have step (m : Fin n) (h1 : q m.castSucc ≠ .inl true) (h2 : q m.succ ≠ .inl false) :
      q m.castSucc = g.path m.castSucc ∧ q m.succ = g.path m.succ := by
    have := (hq m).2
    simp only [h1, h2, or_self, if_false, singleton_subset_iff] at this
    exact (g.inl_mem.1 (hW this)).2
  have down {m : Fin n} (h : g.path m.castSucc = .inl true) : g.path m.succ = .inl true :=
    (g.path_b _).2 (((g.path_b _).1 h).trans Fin.castSucc_lt_succ.le)
  have ha l : q l = .inl false → g.path l = .inl false := by
    induction l using Fin.reverseInduction with
    | last => simp [hn]
    | cast m ih =>
      intro h
      by_cases h' : q m.succ = .inl false
      · exact (g.path_a _).2 (Fin.castSucc_lt_succ.le.trans ((g.path_a _).1 (ih h')))
      · exact (step m (by simp [h]) h').1 ▸ h
  have hb l : g.path l = .inl true → q l = .inl true := by
    induction l using Fin.reverseInduction with
    | last => exact fun _ => hn
    | cast m ih => exact fun h => by_contra fun h' => h' ((step m h' (by simp [ih (down h)])).1.trans h)
  funext l
  induction l using Fin.induction with
  | zero => exact h0.trans (ha 0 h0).symm
  | succ m ih =>
    by_cases h2 : q m.succ = .inl false
    · exact h2.trans (ha _ h2).symm
    by_cases h1 : q m.castSucc = .inl true
    · have := down (ih ▸ h1)
      exact (hb _ this).trans this.symm
    · exact (step m h1 h2).2

theorem Course.eq_reports (g : Course n c w) {W : Finset (BRep n c w)} (hW : W ⊆ g.reports)
    (h : (branched n c w).AvailWith branchOpen W) : W = g.reports := by
  obtain ⟨q, hq, hb, h0, hn⟩ := h
  obtain rfl := g.eq_path hW hq h0 hn
  refine hW.antisymm fun t ht => ?_
  obtain ⟨m, x, y⟩ | ⟨l, s⟩ := t
  · obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := g.inl_mem.1 ht
    simpa [h1, h2] using (hq m).2
  · obtain ⟨h, rfl⟩ := g.inr_mem.1 ht
    obtain ⟨s, hs⟩ := hb l (g.2 ⟨l, h⟩).1 (by simp [path, h])
    obtain ⟨_, rfl⟩ := g.inr_mem.1 (hW hs)
    exact hs

theorem Course.reports_injective : Function.Injective (Course.reports (n := n) (c := c) (w := w)) := by
  intro g g' h
  obtain ⟨q, hq, -, h0, hn⟩ := g.avail
  have hp : g.path = g'.path := (g.eq_path subset_rfl hq h0 hn).symm.trans (g'.eq_path h.le hq h0 hn)
  obtain ⟨⟨⟨i, j⟩, hij⟩, f⟩ := g
  obtain ⟨⟨⟨i', j'⟩, hij'⟩, f'⟩ := g'
  obtain rfl : i = i' := eq_of_forall_le_iff fun l => by
    rw [← path_a ⟨⟨(i, j), hij⟩, f⟩, hp, path_a]
  obtain rfl : j = j' := eq_of_forall_ge_iff fun l => by
    rw [← path_b ⟨⟨(i, j), hij⟩, f⟩, hp, path_b]
  congr 1
  funext ⟨l, hl⟩
  have h1 := congrFun hp l
  have h2 : .inr (l, (f ⟨l, hl⟩).2) ∈ reports ⟨⟨(i, j), hij'⟩, f'⟩ := h ▸ (inr_mem _).2 ⟨hl, rfl⟩
  simp only [path, hl, dite_true, Sum.inr.injEq] at h1
  exact Prod.ext h1 ((inr_mem _).1 h2).2

theorem branched_bound_attained (n c : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    let A := branchOpen (n := n) (c := c) (w := w)
    (∀ l x, Monotone (A l x)) ∧
      (∃ p, (branched n c w).Avl ∅ p ∧ (∀ l, A l (p l) ∅) ∧ p 0 = (branched n c w).lo) ∧
      (∃ p, (branched n c w).Avl ∅ p ∧ (∀ l, A l (p l) ∅) ∧ p (Fin.last n) = (branched n c w).ro) ∧
      ¬ (branched n c w).AvailWith A ∅ ∧ (branched n c w).InternalCardLe (c + 2) ∧
      (∀ l x, {W | Minimal (A l x) W}.encard ≤ w) ∧
      {W | Minimal ((branched n c w).AvailWith A) W}.encard = ∑ r ∈ range n, (n - r) * (c * w) ^ r := by
  classical
  intro A
  have hA l x : Monotone (A l x) := fun W W' h hx e he => (hx e he).imp fun s hs => h hs
  have h1 : ∃ p, (branched n c w).Avl ∅ p ∧ (∀ l, A l (p l) ∅) ∧ p 0 = (branched n c w).lo :=
    ⟨fun _ => .inl false, fun _ => ⟨trivial, by simp⟩, fun _ _ h => (nomatch h), rfl⟩
  have h2 : ∃ p, (branched n c w).Avl ∅ p ∧ (∀ l, A l (p l) ∅) ∧ p (Fin.last n) = (branched n c w).ro :=
    ⟨fun _ => .inl true, fun _ => ⟨trivial, by simp⟩, fun _ _ h => (nomatch h), rfl⟩
  have h3 : ¬ (branched n c w).AvailWith A ∅ := by
    rintro ⟨q, hq, -, h0, hn⟩
    have h l : q l = .inl false := by
      induction l using Fin.induction with
      | zero => exact h0
      | succ m ih =>
        by_contra h
        simpa [ih, h] using (hq m).2
    exact absurd ((h _).symm.trans hn) (by simp)
  have hk : (branched n c w).InternalCardLe (c + 2) := fun _ _ _ => by simp [add_comm]
  have hw' l x : {W | Minimal (A l x) W}.encard ≤ w := by
    obtain x | e := x
    · refine (Set.encard_le_encard (t := {∅}) fun W hW => ?_).trans (by simpa using hw)
      exact subset_empty.1 (hW.2 (fun _ h => (nomatch h)) (empty_subset _))
    · refine (Set.encard_le_encard (t := Set.range fun s : Fin w => {.inr (l, s)}) fun W hW => ?_).trans ?_
      · obtain ⟨s, hs⟩ := hW.1 e rfl
        exact ⟨s, (singleton_subset_iff.2 hs).antisymm (hW.2 (fun _ _ => ⟨s, by simp⟩) (singleton_subset_iff.2 hs))⟩
      · rw [Function.Injective.encard_range fun _ _ h => by simpa using h]
        simp
  refine ⟨hA, h1, h2, h3, hk, hw', le_antisymm ?_ ?_⟩
  · simpa using (branched n c w).minimal_availWith_encard_le hA h1 h2 h3 hk fun l _ _ => hw' l
  · have hcard : Fintype.card (Course n c w) = ∑ r ∈ range n, (n - r) * (c * w) ^ r := by
      have := pairSum_eq_M n (c * w + 2)
      simp only [M, Nat.add_sub_cancel] at this
      rw [Fintype.card_sigma, ← this, ← sum_subtype_eq_sum_filter]
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fin.card_Ioo]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    rw [← hcard, ← ENat.card_eq_coe_fintype_card, ← Course.reports_injective.encard_range]
    refine Set.encard_le_encard ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨g.avail, fun W hW h => (g.eq_reports h hW).ge⟩

end Cascade.Withdrawal.LayeredPaths
