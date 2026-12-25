import CascadeMemory.Answer.Field.Repricing.CheapestExplanations

/-!
# The cut points of a report's price

A cut point of report `i` is a finite price at which the field changes from the price one below, for some prices of
the other reports.  With finitely many explanations `succ_mem_cuts_iff` gives the cut points in terms of the fixed
costs, the rejected reports and the answers, and with finitely many reports as well `cuts_infinite_iff` says when
there are infinitely many: at some prices `w`, moved along a direction `v`, an explanation that rejects `i` and one
that does not each stay cheapest of their kind while the second falls ever further behind, so that they tie at ever
larger prices of `i`; and at `w` one of the two gives an answer that no cheapest explanation of the other kind gives.
Hence the necessary conditions `of_cuts_infinite`, which are not sufficient (`Dominated.no_cuts`).

For finite prices of a report, `Equiv` can be tested at finite prices of the others (`equiv_iff_nat`); for the infinite
price it cannot (`OneEach.infinite_price_differs`).  With at least two reports, and for each report one
explanation that rejects it alone, at no fixed cost and with an answer of its own, no two prices of a report are
interchangeable (`OneEach.equiv_iff`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing
open Finset Function

namespace Field
variable {ι E α : Type*} (P : Repricing.Field ι E α)

theorem F_min {w : ι → ℕ∞} {g : E} {N : ℕ∞} (hN : P.K w g < N) : P.F (fun j => min (w j) N) = P.F w := by
  have le (e : E) : P.K (fun j => min (w j) N) e ≤ P.K w e :=
    add_le_add le_rfl (Finset.sum_le_sum fun _ _ => min_le_left _ _)
  have entry (u : ι → ℕ∞) (e : E) (j : ι) (hj : j ∈ P.D e) : u j ≤ P.K u e :=
    (Finset.single_le_sum (f := u) (fun _ _ => zero_le) hj).trans le_add_self
  have eq (e : E) (h : P.K (fun j => min (w j) N) e < N) : P.K (fun j => min (w j) N) e = P.K w e :=
    congrArg (P.c e + ·) (Finset.sum_congr rfl fun j hj =>
      min_eq_left ((min_lt_iff.1 ((entry _ e j hj).trans_lt h)).resolve_right (lt_irrefl N)).le)
  ext x
  constructor
  · rintro ⟨m, ⟨ht, hm⟩, rfl⟩
    have := eq m ((hm g).trans_lt ((le g).trans_lt hN))
    exact RankedRuns.Field.mem_field_iff_exists.2 ⟨m, rfl, this ▸ ht, fun f => this ▸ (hm f).trans (le f)⟩
  · rintro ⟨m, ⟨ht, hm⟩, rfl⟩
    refine ⟨m, ⟨(le m).trans_lt ht, fun f => ?_⟩, rfl⟩
    rcases lt_or_ge (P.K (fun j => min (w j) N) f) N with h | h
    · exact (le m).trans (eq f h ▸ hm f)
    · exact ((le m).trans ((hm g).trans hN.le)).trans h

variable [DecidableEq ι]

theorem equiv_iff_nat (i : ι) (a b : ℕ) :
    P.Equiv i a b ↔ ∀ w : ι → ℕ, P.F (update (fun j => ↑(w j)) i ↑a) = P.F (update (fun j => ↑(w j)) i ↑b) := by
  refine ⟨fun h w => h _, fun h w => ?_⟩
  have fin (a b : ℕ) (g : E) (h : P.K (update w i a) g < ⊤) : P.K (update w i b) g < ⊤ := by
    by_cases hg : i ∈ P.D g
    · rw [P.K_update_of_mem w hg] at h ⊢
      exact WithTop.add_lt_top.2 ⟨(WithTop.add_lt_top.1 h).1, ENat.natCast_lt_top b⟩
    · rw [P.K_update_of_not_mem w hg] at h ⊢; exact h
  by_cases hg : ∃ g, P.K (update w i a) g < ⊤
  · obtain ⟨g, hg⟩ := hg
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hg.ne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (fin a b g hg).ne
    let N : ℕ := a + b + m + n + 1
    have cap (c : ℕ) (hc : c ≤ N) (h : P.K (update w i c) g < N) :
        P.F (update (fun j => ((min (w j) N).toNat : ℕ∞)) i c) = P.F (update w i c) := by
      rw [← P.F_min h]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simpa using hc
      · simp [hj, ENat.coe_toNat]
    rw [← cap a (by omega) (hm ▸ by norm_cast; omega), ← cap b (by omega) (hn ▸ by norm_cast; omega)]
    exact h _
  · have empty (c : ℕ) (hc : ∀ g, ¬ P.K (update w i c) g < ⊤) : P.F (update w i c) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨e, he, _⟩ => hc e he.1
    rw [empty a (not_exists.1 hg), empty b fun g hb => hg ⟨g, fin b a g hb⟩]

/-- The finite prices of report `i` at which the field changes from the price one below, for some other prices. -/
def cuts (i : ι) : Set ℕ := {t | ¬ P.Equiv i ↑(t - 1) ↑t}

/-- What the prices `w` of the reports other than `i` add to the cost of `e`. -/
def load (i : ι) (w : ι → ℕ) (e : E) : ℕ := ∑ j ∈ (P.D e).erase i, w j

/-- The cost of `e` at the prices `w` when report `i` is free, for an explanation of finite fixed cost. -/
def rest (i : ι) (w : ι → ℕ) (e : E) : ℕ := (P.c e).toNat + P.load i w e

/-- For the costs `r`, `e` is cheapest among the explanations of finite fixed cost that reject `i`, and `f` among those
that do not. -/
def Cheapest (i : ι) (r : E → ℕ) (e f : E) : Prop :=
  (P.c e ≠ ⊤ ∧ i ∈ P.D e ∧ ∀ g, P.c g ≠ ⊤ → i ∈ P.D g → r e ≤ r g) ∧
    P.c f ≠ ⊤ ∧ i ∉ P.D f ∧ ∀ g, P.c g ≠ ⊤ → i ∉ P.D g → r f ≤ r g

/-- No explanation that does not reject `i` ties with `f` and gives the answer of `e`. -/
def OnlyWith (i : ι) (r : E → ℕ) (e f : E) : Prop := ∀ g, P.c g ≠ ⊤ → i ∉ P.D g → P.q g = P.q e → r f < r g

/-- No explanation that rejects `i` ties with `e` and gives the answer of `f`. -/
def OnlyWithout (i : ι) (r : E → ℕ) (e f : E) : Prop := ∀ g, P.c g ≠ ⊤ → i ∈ P.D g → P.q g = P.q f → r e < r g

theorem mem_F_nat (i : ι) (w : ι → ℕ) (t : ℕ) (x : α) :
    x ∈ P.F (update (fun j => ↑(w j)) i ↑t) ↔ ∃ m, P.q m = x ∧ P.c m ≠ ⊤ ∧ ∀ g, P.c g ≠ ⊤ →
      P.rest i w m + (if i ∈ P.D m then t else 0) ≤ P.rest i w g + if i ∈ P.D g then t else 0 := by
  have cost (e : E) (he : P.c e ≠ ⊤) :
      P.K (update (fun j => ↑(w j)) i ↑t) e = ↑(P.rest i w e + if i ∈ P.D e then t else 0) := by
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 he
    by_cases h : i ∈ P.D e
    · rw [P.K_update_of_mem _ h]; simp [rest, load, h, ← hc]
    · rw [P.K_update_of_not_mem _ h]; simp [rest, load, h, ← hc, K]
  have top (e : E) (he : P.c e = ⊤) : P.K (update (fun j => ↑(w j)) i ↑t) e = ⊤ := by simp [K, he]
  refine RankedRuns.Field.mem_field_iff_exists.trans (exists_congr fun m => and_congr_right fun _ => ?_)
  by_cases hm : P.c m = ⊤
  · simp [hm, top]
  · rw [cost m hm]
    refine ⟨fun h => ⟨hm, fun g hg => by have := h.2 g; rw [cost g hg] at this; exact_mod_cast this⟩,
      fun h => ⟨ENat.natCast_lt_top _, fun g => ?_⟩⟩
    by_cases hg : P.c g = ⊤
    · simp [top g hg]
    · rw [cost g hg]; exact_mod_cast h.2 g hg

theorem succ_mem_cuts_iff [Finite E] (i : ι) (t : ℕ) :
    t + 1 ∈ P.cuts i ↔ ∃ w e f, P.Cheapest i (P.rest i w) e f ∧
      (P.rest i w f = P.rest i w e + t ∧ P.OnlyWith i (P.rest i w) e f ∨
        P.rest i w f = P.rest i w e + t + 1 ∧ P.OnlyWithout i (P.rest i w) e f) := by
  have least (w : ι → ℕ) (s : ℕ) (m : E) (hm : P.c m ≠ ⊤) : ∃ g, P.c g ≠ ⊤ ∧ ∀ h, P.c h ≠ ⊤ →
      P.rest i w g + (if i ∈ P.D g then s else 0) ≤ P.rest i w h + if i ∈ P.D h then s else 0 := by
    have : Nonempty {g // P.c g ≠ ⊤} := ⟨⟨m, hm⟩⟩
    obtain ⟨g, hg⟩ := Finite.exists_min fun g : {g // P.c g ≠ ⊤} => P.rest i w g + if i ∈ P.D g then s else 0
    exact ⟨g, g.2, fun h hh => hg ⟨h, hh⟩⟩
  rw [cuts, Set.mem_setOf, equiv_iff_nat, not_forall]
  refine exists_congr fun w => ?_
  rw [Set.ext_iff, not_forall, Nat.add_sub_cancel]
  simp only [mem_F_nat]
  constructor
  · rintro ⟨x, hx⟩
    by_cases h : ∃ m, P.q m = x ∧ P.c m ≠ ⊤ ∧ ∀ g, P.c g ≠ ⊤ →
      P.rest i w m + (if i ∈ P.D m then t else 0) ≤ P.rest i w g + if i ∈ P.D g then t else 0
    · obtain ⟨m, rfl, hc, hm⟩ := h
      obtain ⟨g, hgc, hg⟩ := least w (t + 1) m hc
      refine ⟨m, g, ?_⟩
      grind [Cheapest, OnlyWith]
    · obtain ⟨m, rfl, hc, hm⟩ := (not_iff.1 hx).1 h
      obtain ⟨g, hgc, hg⟩ := least w t m hc
      refine ⟨g, m, ?_⟩
      grind [Cheapest, OnlyWithout]
  · rintro ⟨e, f, hef, h | h⟩
    · refine ⟨P.q e, fun hx => ?_⟩
      grind [Cheapest, OnlyWith]
    · refine ⟨P.q f, fun hx => ?_⟩
      grind [Cheapest, OnlyWithout]

theorem rest_add (i : ι) (w v : ι → ℕ) (n : ℕ) (e : E) :
    P.rest i (w + n • v) e = P.rest i w e + n * P.load i v e := by
  simp [rest, load, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]

theorem cuts_infinite_iff [Finite E] [Finite ι] (i : ι) :
    (P.cuts i).Infinite ↔ ∃ w v e f, P.Cheapest i (P.rest i w) e f ∧
      (P.OnlyWith i (P.rest i w) e f ∨ P.OnlyWithout i (P.rest i w) e f) ∧
        P.Cheapest i (P.load i v) e f ∧ P.load i v e < P.load i v f := by
  constructor
  · intro h
    -- cut points more than one apart
    have (n : ℕ) : ∃ t, n ≤ t ∧ t + 1 ∈ P.cuts i := by
      obtain ⟨t, ht, hn⟩ := h.exists_gt n
      exact ⟨t - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    choose next hn hcut using this
    let s : ℕ → ℕ := fun n => n.rec (next 0) fun _ t => next (t + 2)
    have hs (n : ℕ) : s n + 2 ≤ s (n + 1) := hn _
    have hsm {m n : ℕ} (hmn : m < n) : s m + 2 ≤ s n := by
      induction n, hmn using Nat.le_induction with
      | base => exact hs m
      | succ n _ ih => have := hs n; omega
    have hsc (n : ℕ) : s n + 1 ∈ P.cuts i := by cases n <;> exact hcut _
    choose w e f hC hT using fun n => (P.succ_mem_cuts_iff i _).1 (hsc n)
    -- the same two explanations at two of them, with larger prices and larger excess costs at the second
    obtain ⟨m, n, hmn, he, hw, hr⟩ := ((Finite.wellQuasiOrdered (α := E × E) (· = ·)).prod
      (wellQuasiOrdered_le (α := (ι → ℕ) × (E → ℕ)))) fun n =>
        ((e n, f n), w n, fun g => P.rest i (w n) g - P.rest i (w n) (if i ∈ P.D g then e n else f n))
    have hee : e m = e n := congrArg Prod.fst he
    have hff : f m = f n := congrArg Prod.snd he
    have hv : w n = w m + 1 • (w n - w m) := by
      ext j; have := hw j; simp only [one_smul, Pi.add_apply, Pi.sub_apply] at *; omega
    generalize w n - w m = v at hv
    have hl (g : E) : P.rest i (w n) g = P.rest i (w m) g + P.load i v g := by rw [hv, rest_add, one_mul]
    have hd := hsm hmn
    have hCn := hC n
    have hTn := hT n
    simp only [← hee, ← hff, Cheapest, hl] at hCn hTn hr
    refine ⟨w m, v, e m, f m, hC m, (hT m).imp And.right And.right,
      ⟨⟨hCn.1.1, hCn.1.2.1, fun g hg hi => ?_⟩, hCn.2.1, hCn.2.2.1, fun g hg hi => ?_⟩, ?_⟩
    · have h1 := hr g; have h2 := (hC m).1.2.2 g hg hi; have h3 := hCn.1.2.2 g hg hi
      simp only [hi, if_true] at h1; omega
    · have h1 := hr g; have h2 := (hC m).2.2.2 g hg hi; have h3 := hCn.2.2.2 g hg hi
      simp only [hi, if_false] at h1; omega
    · rcases hT m with h1 | h1 <;> rcases hTn with h2 | h2 <;> omega
  · rintro ⟨w, v, e, f, h, ho, hv, hlt⟩
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    let n := P.rest i w e + N + 1
    have mul {a b : E} (h : P.load i v a ≤ P.load i v b) : n * P.load i v a ≤ n * P.load i v b :=
      Nat.mul_le_mul_left n h
    have far : n * P.load i v e + n ≤ n * P.load i v f := Nat.mul_le_mul_left n hlt
    have hc : P.Cheapest i (P.rest i (w + n • v)) e f := by
      simp only [Cheapest, rest_add] at *
      exact ⟨⟨h.1.1, h.1.2.1, fun g hg hi => add_le_add (h.1.2.2 g hg hi) (mul (hv.1.2.2 g hg hi))⟩,
        h.2.1, h.2.2.1, fun g hg hi => add_le_add (h.2.2.2 g hg hi) (mul (hv.2.2.2 g hg hi))⟩
    obtain ⟨d, hd⟩ : ∃ d, P.rest i (w + n • v) f = P.rest i (w + n • v) e + N + 1 + d :=
      Nat.exists_eq_add_of_le (by simp only [rest_add]; omega)
    rcases ho with ho | ho
    · refine ⟨N + 1 + d + 1, (P.succ_mem_cuts_iff i _).2 ⟨_, e, f, hc, .inl ⟨by omega, fun g hg hi hq => ?_⟩⟩, by omega⟩
      rw [rest_add, rest_add]
      exact add_lt_add_of_lt_of_le (ho g hg hi hq) (mul (hv.2.2.2 g hg hi))
    · refine ⟨N + d + 1, (P.succ_mem_cuts_iff i _).2 ⟨_, e, f, hc, .inr ⟨by omega, fun g hg hi hq => ?_⟩⟩, by omega⟩
      rw [rest_add, rest_add]
      exact add_lt_add_of_lt_of_le (ho g hg hi hq) (mul (hv.1.2.2 g hg hi))

theorem of_cuts_infinite [Finite E] [Finite ι] {i : ι} (h : (P.cuts i).Infinite) :
    (∀ g, P.D g = ∅ → P.c g = ⊤) ∧
      ∃ e f, P.c e ≠ ⊤ ∧ P.c f ≠ ⊤ ∧ i ∈ P.D e ∧ i ∉ P.D f ∧ P.q e ≠ P.q f ∧ ¬ P.D f ⊆ P.D e := by
  obtain ⟨w, v, e, f, h, ho, hv, hlt⟩ := (P.cuts_infinite_iff i).1 h
  refine ⟨fun g hg => ?_, e, f, h.1.1, h.2.1, h.1.2.1, h.2.2.1, fun hq => ?_, fun hD => ?_⟩
  · by_contra hc
    have := hv.2.2.2 g hc (by simp [hg])
    simp only [load, hg, Finset.erase_empty, Finset.sum_empty] at this hlt
    omega
  · rcases ho with ho | ho
    · exact lt_irrefl _ (ho f h.2.1 h.2.2.1 hq.symm)
    · exact lt_irrefl _ (ho e h.1.1 h.1.2.1 hq)
  · refine hlt.not_ge (Finset.sum_le_sum_of_subset fun j hj => ?_)
    have := Finset.mem_erase.1 hj
    exact Finset.mem_erase.2 ⟨this.1, hD this.2⟩

end Field

/-- One explanation for each report, rejecting it alone, at no fixed cost; `q` gives its answer. -/
def oneEach {ι α : Type*} (q : ι → α) : Repricing.Field ι ι α := ⟨0, fun i => {i}, q⟩

namespace OneEach
variable {ι α : Type*}

theorem K_eq (q : ι → α) (w : ι → ℕ∞) : (oneEach q).K w = w := by funext e; simp [Field.K, oneEach]

variable [DecidableEq ι]

theorem equiv_iff [Nontrivial ι] (i : ι) (a b : ℕ∞) : (oneEach (id : ι → ι)).Equiv i a b ↔ a = b := by
  have lt {a b : ℕ∞} (hab : a < b) (h : (oneEach (id : ι → ι)).Equiv i a b) : False := by
    obtain ⟨j, hj⟩ := exists_ne i
    have hi : i ∈ (oneEach (id : ι → ι)).F (update (fun _ => a) i a) :=
      RankedRuns.Field.mem_field_iff_exists.2 ⟨i, rfl, by simp [K_eq, hab.lt_top], by simp [K_eq]⟩
    obtain ⟨k, ⟨-, hle⟩, hk⟩ := h _ ▸ hi
    obtain rfl : k = i := hk
    simpa [K_eq, hj, hab.not_ge] using hle j
  refine ⟨fun h => ?_, fun h => h ▸ (oneEach id).equiv_refl i a⟩
  rcases lt_trichotomy a b with hab | hab | hab
  exacts [(lt hab h).elim, hab, (lt hab h.symm).elim]

theorem infinite_price_differs [Nontrivial ι] (i : ι) (a : ℕ) :
    (∀ w : ι → ℕ, (oneEach fun _ : ι => ()).F (update (fun j => ↑(w j)) i ↑a) =
      (oneEach fun _ : ι => ()).F (update (fun j => ↑(w j)) i ⊤)) ∧ ¬ (oneEach fun _ : ι => ()).Equiv i a ⊤ := by
  have mem (u : ι → ℕ∞) : () ∈ (oneEach fun _ : ι => ()).F u ↔ ∃ j, u j < ⊤ := by
    have : Nonempty ι := ⟨i⟩
    obtain ⟨m, hm⟩ := ciInf_mem u
    have hle (j : ι) : u m ≤ u j := hm ▸ iInf_le u j
    refine RankedRuns.Field.mem_field_iff_exists.trans
      ⟨fun ⟨e, _, he, _⟩ => ⟨e, K_eq (fun _ => ()) u ▸ he⟩, fun ⟨j, hj⟩ => ⟨m, rfl, ?_⟩⟩
    rw [K_eq]; exact ⟨(hle j).trans_lt hj, hle⟩
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨fun w => Set.ext fun _ => ?_, fun h => ?_⟩
  · refine iff_of_true ((mem _).2 ⟨j, ?_⟩) ((mem _).2 ⟨j, ?_⟩) <;> simp [hj]
  · obtain ⟨k, hk⟩ := (mem _).1 (h (fun _ => ⊤) ▸ (mem _).2 ⟨i, by simp⟩)
    by_cases hki : k = i <;> simp [hki] at hk

end OneEach

/-- Report `0` is rejected by an explanation of `true` with no fixed cost, and report `1` by one of `false` with fixed
cost 1 and one of `true` with none. -/
def Dominated.account : Repricing.Field (Fin 2) (Fin 3) Bool := ⟨![0, 1, 0], ![{0}, {1}, {1}], ![true, false, true]⟩

theorem Dominated.no_cuts : (∀ g, account.D g ≠ ∅) ∧ (∀ g, account.c g ≠ ⊤) ∧ 0 ∈ account.D 0 ∧ 0 ∉ account.D 1 ∧
    account.q 0 ≠ account.q 1 ∧ ¬ account.D 1 ⊆ account.D 0 ∧ account.cuts 0 = ∅ := by
  have hc : ∀ g, account.c g ≠ ⊤ := by intro g; fin_cases g <;> simp [account]
  refine ⟨by decide, hc, by decide, by decide, by decide, by decide, Set.eq_empty_of_forall_notMem ?_⟩
  rintro (_ | t) ht
  · exact ht (account.equiv_refl 0 _)
  obtain ⟨w, e, f, ⟨⟨-, he, -⟩, -, hf, hle⟩, h⟩ := (account.succ_mem_cuts_iff 0 t).1 ht
  have h2 := hle 2 (hc 2) (by decide)
  obtain rfl : e = 0 := (by decide : ∀ e, 0 ∈ account.D e → e = 0) e he
  have hf2 : f = 2 := by
    rcases (by decide : ∀ f, 0 ∉ account.D f → f = 1 ∨ f = 2) f hf with rfl | rfl
    · simp [Field.rest, Field.load, account] at h2
    · rfl
  subst hf2
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact lt_irrefl _ (h 2 (hc 2) (by decide) rfl)
  · exact lt_irrefl _ (h 0 (hc 0) (by decide) rfl)

end Cascade.Answer.Field.Repricing
