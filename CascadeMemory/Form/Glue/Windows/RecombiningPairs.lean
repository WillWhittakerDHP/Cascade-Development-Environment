import CascadeMemory.Form.Glue.Windows.AcyclicWindows
import CascadeMemory.Form.Glue.Windows.RecombinationSteps
import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Classes closed under recombining two members

A class `S` of complete conditions is `PairClosed U` when it contains every condition that agrees, on each window, with
one or the other of two of its members.  On covering windows this says that `S` satisfies the multivalued dependencies
that the windows impose: whenever each window lies in `K ∪ A` or in `K ∪ Aᶜ`, two members that agree on `K` can
exchange their values off `K ∪ A` (`pairClosed_iff_dependencies`).

If the windows have running intersection, a nonempty class closed under recombining two members contains every condition
whose windows all occur in it (`hull_subset_of_pairClosed`).  For finitely many windows and at least two values at every
place this is so exactly when the windows can be ordered with running intersection
(`hull_subset_of_pairClosed_iff`), hence exactly when they glue on the full product (`glue_univ_iff_pairClosed`).

The hypotheses are needed.  Infinitely many copies of the window of all places have the closure property and no finite
order (`pairClosed_infinite_windows`), and so have the three pairs of three places when there is one value
(`pairClosed_one_value`).  Without windows the empty class is closed and its hull is everything
(`pairClosed_empty_no_windows`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.RecombiningPairs

open Set JoinDependency RecombinationSteps Splits.LocalHull Histories.JointReturns.PossibleRecords

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

/-- `S` contains the hull of each two of its members. -/
def PairClosed (U : ι → Set P) (S : Set (∀ p, V p)) : Prop := ∀ x ∈ S, ∀ y ∈ S, H U {x, y} ⊆ S

theorem mem_hull_pair_iff {x y z : ∀ p, V p} : z ∈ H U {x, y} ↔ ∀ i, AgreeOn (U i) z x ∨ AgreeOn (U i) z y := by
  simp [H]

theorem pairClosed_iff_dependencies (hcov : ∀ p, ∃ i, p ∈ U i) (S : Set (∀ p, V p)) :
    PairClosed U S ↔ ∀ K A : Set P, (∀ i, U i ⊆ K ∪ A ∨ U i ⊆ K ∪ Aᶜ) → ∀ x ∈ S, ∀ y ∈ S, AgreeOn K x y →
      ∀ z, AgreeOn (K ∪ A) z x → AgreeOn (K ∪ Aᶜ) z y → z ∈ S := by
  constructor
  · intro h K A hc x hx y hy _ z h1 h2
    exact h x hx y hy (mem_hull_pair_iff.2 fun i => (hc i).imp (fun k p hp => h1 p (k hp)) fun k p hp => h2 p (k hp))
  · intro h x hx y hy z hz
    rw [mem_hull_pair_iff] at hz
    refine h {p | x p = y p} {p | z p = x p} (fun i => (hz i).imp (fun k p hp => .inr (k p hp)) fun k p hp => ?_)
      x hx y hy (fun p hp => hp) z ?_ ?_
    · by_cases e : z p = x p
      · exact .inl (e.symm.trans (k p hp))
      · exact .inr e
    · rintro p (hp | hp)
      · obtain ⟨i, hi⟩ := hcov p
        rcases hz i with k | k
        exacts [k p hi, (k p hi).trans (Eq.symm hp)]
      · exact hp
    · rintro p (hp | hp) <;> obtain ⟨i, hi⟩ := hcov p <;> rcases hz i with k | k
      exacts [(k p hi).trans hp, k p hi, (hp (k p hi)).elim, k p hi]

theorem hull_subset_of_pairClosed {n : ℕ} {U : Fin n → Set P} (hU : RunningIntersection U) {S : Set (∀ p, V p)}
    (hne : S.Nonempty) (hS : PairClosed U S) : H U S ⊆ S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨s, hs⟩ := hne
    exact fun x _ => hS s hs s hs fun i => i.elim0
  have : NeZero n := ⟨hn.ne'⟩
  have jd (T : Set (∀ p, V p)) : JD (H U T) U := fun g hg => ⟨g, fun i => by
    obtain ⟨s, hs, h⟩ := mem_field_iff.1 (hg i)
    obtain ⟨d, hd, h'⟩ := hs i
    exact ⟨d, hd, fun p hp => (h p hp).symm.trans (h' p hp)⟩, fun _ _ => rfl⟩
  have h : JD S U := (jd_iff_steps hU).2 fun k hk s hs t ht hst =>
    let ⟨w, hw, h⟩ := (jd_iff_steps hU).1 (jd {s, t}) k hk s (subset_hull U _ (.inl rfl)) t
      (subset_hull U _ (.inr rfl)) hst
    ⟨w, hS s hs t ht hw, h⟩
  intro x hx
  obtain ⟨s, hs, e⟩ := h x fun i => mem_field_iff.2 ((hx i).imp fun d hd => ⟨hd.1, fun p hp => (hd.2 p hp).symm⟩)
  exact hS s hs s hs fun i => ⟨s, .inl rfl, fun p hp => (e p ⟨i, hp⟩).symm⟩

private theorem exists_not_closed_of_parts [∀ p, Nontrivial (V p)] {K : Type} {B : K → Set P}
    (hne : ∀ a, (B a).Nonempty)
    (hmiss : ∀ i, ∃ a, ∀ p ∈ U i, p ∉ B a) (hdisj : ∀ a b, ∀ p ∈ B a, p ∈ B b → a = b) (hK : Nonempty K)
    (hcon : ∀ a, ∀ T : Set P, (∀ i, ∀ p ∈ B a, ∀ q ∈ B a, p ∈ U i → q ∈ U i → (p ∈ T ↔ q ∈ T)) →
      ∀ p ∈ B a, ∀ q ∈ B a, (p ∈ T ↔ q ∈ T))
    (hjoin : ∀ a b, a ≠ b → ∃ i, ∃ p ∈ B a, ∃ q ∈ B b, p ∈ U i ∧ q ∈ U i)
    (hseen : ∀ a, ∀ p ∈ B a, ∃ i, p ∈ U i) :
    ∃ S : Set (∀ p, V p), S.Nonempty ∧ PairClosed U S ∧ ¬ H U S ⊆ S := by
  classical
  choose mark blank hmb using fun p => exists_pair_ne (V p)
  let S : Set (∀ p, V p) := {x | ∃ a, ∀ b, ∀ p ∈ B b, x p = if b = a then mark p else blank p}
  let r : K → ∀ p, V p := fun a p => if p ∈ B a then mark p else blank p
  have hr a : r a ∈ S := ⟨a, fun b p hp => by
    by_cases h : b = a
    · subst h; simp [r, hp]
    · have h' : p ∉ B a := fun h' => h (hdisj b a p hp h')
      simp [r, h, h']⟩
  refine ⟨S, ⟨_, hr (Classical.arbitrary K)⟩, ?_, fun h => ?_⟩
  · rintro x ⟨a, ha⟩ y ⟨b, hb⟩ z hz
    rw [mem_hull_pair_iff] at hz
    by_cases hab : a = b
    · subst hab
      refine ⟨a, fun c p hp => ?_⟩
      obtain ⟨i, hi⟩ := hseen c p hp
      rcases hz i with h | h
      exacts [(h p hi).trans (ha c p hp), (h p hi).trans (hb c p hp)]
    let T : Set P := {p | z p = mark p}
    -- each part is wholly marked or not at all
    have hT c p (hp : p ∈ B c) q (hq : q ∈ B c) : p ∈ T ↔ q ∈ T := by
      refine hcon c T (fun i p hp q hq hpi hqi => ?_) p hp q hq
      rcases hz i with h | h
      · simp only [T, mem_ofPred_eq, h p hpi, h q hqi, ha c p hp, ha c q hq]
        split <;> simp [(hmb _).symm]
      · simp only [T, mem_ofPred_eq, h p hpi, h q hqi, hb c p hp, hb c q hq]
        split <;> simp [(hmb _).symm]
    have val c p (hp : p ∈ B c) : z p = mark p ∨ z p = blank p := by
      obtain ⟨i, hi⟩ := hseen c p hp
      rcases hz i with h | h
      · rw [h p hi, ha c p hp]; split <;> simp
      · rw [h p hi, hb c p hp]; split <;> simp
    have other c (h1 : c ≠ a) (h2 : c ≠ b) p (hp : p ∈ B c) : z p = blank p := by
      obtain ⟨i, hi⟩ := hseen c p hp
      rcases hz i with h | h
      · rw [h p hi, ha c p hp, ite_eq_right h1]
      · rw [h p hi, hb c p hp, ite_eq_right h2]
    obtain ⟨i, p, hp, q, hq, hpi, hqi⟩ := hjoin a b hab
    have full {c p} (hp : p ∈ B c) (h : z p = mark p) q (hq : q ∈ B c) : z q = mark q := (hT c p hp q hq).1 h
    have none {c p} (hp : p ∈ B c) (h : z p = blank p) q (hq : q ∈ B c) : z q = blank q :=
      (val c q hq).resolve_left fun e => hmb p (((hT c q hq p hp).1 e).symm.trans h)
    rcases hz i with h | h
    · have e1 := (h p hpi).trans (ha a p hp)
      have e2 := (h q hqi).trans (ha b q hq)
      rw [ite_eq_left rfl] at e1; rw [ite_eq_right (Ne.symm hab)] at e2
      refine ⟨a, fun c p' hp' => ?_⟩
      split
      · next e => subst e; exact full hp e1 p' hp'
      · next e =>
          by_cases e' : c = b
          · subst e'; exact none hq e2 p' hp'
          · exact other c e e' p' hp'
    · have e1 := (h p hpi).trans (hb a p hp)
      have e2 := (h q hqi).trans (hb b q hq)
      rw [ite_eq_right hab] at e1; rw [ite_eq_left rfl] at e2
      refine ⟨b, fun c p' hp' => ?_⟩
      split
      · next e => subst e; exact full hq e2 p' hp'
      · next e =>
          by_cases e' : c = a
          · subst e'; exact none hp e1 p' hp'
          · exact other c e' e p' hp'
  · have hb : blank ∈ H U S := fun i => by
      obtain ⟨a, ha⟩ := hmiss i
      exact ⟨r a, hr a, fun p hp => by simp [r, ha p hp]⟩
    obtain ⟨a, ha⟩ := h hb
    obtain ⟨p, hp⟩ := hne a
    exact hmb p (by simpa using (ha a p hp).symm)

theorem hull_subset_of_pairClosed_iff [Finite ι] [∀ p, Nontrivial (V p)] :
    (∀ S : Set (∀ p, V p), S.Nonempty → PairClosed U S → H U S ⊆ S) ↔
      ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) := by
  classical
  constructor
  · intro h
    refine (exists_order_iff_cliques (A := fun i p => p ∈ U i)).2 ⟨fun n hn => ⟨fun φ => ?_⟩, fun K hK hcl => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      let c : ℕ → P := fun t => φ (Fin.ofNat _ t)
      have adj {s t} (hs : s < t) (ht : t < n + 4) :
          (Histories.JointReturns.CommonHistory.Together fun i p => p ∈ U i).Adj (c s) (c t) ↔
            t = s + 1 ∨ s = 0 ∧ t = n + 3 := by
        simp only [c, φ.map_adj_iff, SimpleGraph.cycleGraph_adj', Fin.sub_def, Fin.ofNat, Fin.val_mk]
        rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (hs.trans ht),
          Nat.mod_eq_of_lt (show n + 4 - t + s < n + 4 by omega),
          show n + 4 - s + t = t - s + (n + 4) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      have ne {s t} (hs : s < t) (ht : t < n + 4) : c s ≠ c t := fun e => by
        have := congrArg Fin.val (φ.injective e)
        simp only [Fin.ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (hs.trans ht)] at this
        omega
      have inj {s t} (hs : s < n + 4) (ht : t < n + 4) (e : c s = c t) : s = t := by
        rcases lt_trichotomy s t with h | h | h
        exacts [(ne h ht e).elim, h, (ne h hs e.symm).elim]
      -- the part of a place
      let lo : Fin 3 → ℕ := ![0, 1, 2]
      let hi : Fin 3 → ℕ := ![1, 2, n + 4]
      let B : Fin 3 → Set P := fun a => {p | ∃ t, lo a ≤ t ∧ t < hi a ∧ p = c t}
      have hhi a : hi a ≤ n + 4 := by fin_cases a <;> simp [hi]
      have hlo a : lo a < hi a := by fin_cases a <;> simp [hi, lo]
      have edge {s} (hs : s + 1 < n + 4) : ∃ i, c s ∈ U i ∧ c (s + 1) ∈ U i := ((adj (by omega) hs).2 (.inl rfl)).2
      have last : ∃ i, c 0 ∈ U i ∧ c (n + 3) ∈ U i := ((adj (by omega) (by omega)).2 (.inr ⟨rfl, rfl⟩)).2
      obtain ⟨S, h1, h2, h3⟩ := exists_not_closed_of_parts (V := V) (U := U) (B := B)
        (fun a => ⟨_, lo a, le_rfl, hlo a, rfl⟩) (fun i => by
          by_contra hno
          push Not at hno
          obtain ⟨_, h0, t0, _, h0', rfl⟩ := hno 0
          obtain ⟨_, h1, t1, h1'', h1', rfl⟩ := hno 1
          obtain ⟨_, h2, t, ht, ht', rfl⟩ := hno 2
          simp only [lo, hi, Matrix.cons_val] at h0' h1' h1'' ht ht'
          obtain rfl : t0 = 0 := by omega
          obtain rfl : t1 = 1 := by omega
          have e0 := (adj (by omega) ht').1 ⟨ne (by omega) ht', i, h0, h2⟩
          have e1 := (adj (by omega) ht').1 ⟨ne (by omega) ht', i, h1, h2⟩
          omega)
        (by
          rintro a b _ ⟨s, h1, h2, rfl⟩ ⟨t, h3, h4, e⟩
          obtain rfl := inj (h2.trans_le (hhi a)) (h4.trans_le (hhi b)) e
          fin_cases a <;> fin_cases b <;> simp [lo, hi] at h1 h2 h3 h4 ⊢ <;> omega)
        ⟨0⟩
        (by
          intro a T hT
          have key : ∀ t, lo a ≤ t → t < hi a → (c (lo a) ∈ T ↔ c t ∈ T) := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base => exact fun _ => Iff.rfl
            | succ t h ih =>
              intro ht
              obtain ⟨i, h1, h2⟩ := edge (ht.trans_le (hhi a))
              exact (ih (by omega)).trans (hT i _ ⟨t, h, by omega, rfl⟩ _ ⟨t + 1, by omega, ht, rfl⟩ h1 h2)
          rintro _ ⟨s, h1, h2, rfl⟩ _ ⟨t, h3, h4, rfl⟩
          exact (key s h1 h2).symm.trans (key t h3 h4))
        (by
          have m0 : c 0 ∈ B 0 := ⟨0, by simp [lo], by simp [hi], rfl⟩
          have m1 : c 1 ∈ B 1 := ⟨1, by simp [lo], by simp [hi], rfl⟩
          have m2 : c 2 ∈ B 2 := ⟨2, by simp [lo], by simp [hi], rfl⟩
          have m3 : c (n + 3) ∈ B 2 := ⟨n + 3, by simp [lo], by simp [hi], rfl⟩
          obtain ⟨i, i0, i1⟩ := edge (s := 0) (by omega)
          obtain ⟨j, j1, j2⟩ := edge (s := 1) (by omega)
          obtain ⟨k, k0, k3⟩ := last
          intro a b hab
          fin_cases a <;> fin_cases b
          · exact (hab rfl).elim
          · exact ⟨i, _, m0, _, m1, i0, i1⟩
          · exact ⟨k, _, m0, _, m3, k0, k3⟩
          · exact ⟨i, _, m1, _, m0, i1, i0⟩
          · exact (hab rfl).elim
          · exact ⟨j, _, m1, _, m2, j1, j2⟩
          · exact ⟨k, _, m3, _, m0, k3, k0⟩
          · exact ⟨j, _, m2, _, m1, j2, j1⟩
          · exact (hab rfl).elim)
        (by
          rintro a _ ⟨s, h1, h2, rfl⟩
          have := h2.trans_le (hhi a)
          by_cases hs : s + 1 < n + 4
          · exact (edge hs).imp fun _ => And.left
          · obtain rfl : s = n + 3 := by omega
            exact last.imp fun _ => And.right)
      exact h3 (h S h1 h2)
    · by_contra hno
      obtain ⟨S, -, hc, hS, hone⟩ := exists_minimal_unwatched hK hcl hno
      choose miss hmiss hmiss' using hS
      have pair (a b : S) : ∃ i, a.1 ∈ U i ∧ b.1 ∈ U i := by
        obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show ({a.1, b.1} : Finset P).card < S.card from (Finset.card_le_two).trans_lt (by omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
        obtain ⟨i, hi⟩ := hone z hz
        exact ⟨i, hi _ a.2 (Ne.symm hz'.1), hi _ b.2 (Ne.symm hz'.2)⟩
      obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨D, h1, h2, h3⟩ := exists_not_closed_of_parts (V := V) (U := U) (B := fun a : S => {a.1})
        (fun a => ⟨_, rfl⟩)
        (fun i => ⟨⟨miss i, hmiss i⟩, fun p hp e => hmiss' i ((show p = miss i from e) ▸ hp)⟩)
        (fun a b p h1 h2 => Subtype.ext ((show p = a.1 from h1).symm.trans h2)) ⟨⟨x, hx⟩⟩
        (by rintro a T - p rfl q rfl; rfl)
        (fun a b _ => (pair a b).imp fun _ h => ⟨_, rfl, _, rfl, h⟩)
        (by rintro a p rfl; exact (pair a a).imp fun _ => And.left)
      exact h3 (h D h1 h2)
  · rintro ⟨n, σ, hσ⟩ S hne hS x hx
    refine hull_subset_of_pairClosed hσ hne (fun s hs t ht w hw => hS s hs t ht ?_) fun k => hx (σ k)
    exact σ.surjective.forall.2 hw

theorem glue_univ_iff_pairClosed [Finite ι] [∀ p, Nontrivial (V p)] : Glue (V := V) univ U ↔
    ∀ S : Set (∀ p, V p), S.Nonempty → PairClosed U S → H U S ⊆ S :=
  AcyclicWindows.glue_univ_iff.trans hull_subset_of_pairClosed_iff.symm

/-! ### The hypotheses -/

theorem pairClosed_infinite_windows :
    let U : ℕ → Set ℕ := fun _ => univ
    (∀ S : Set (ℕ → Bool), S.Nonempty → PairClosed U S → H U S ⊆ S) ∧
      ¬ ∃ (n : ℕ) (σ : Fin n ≃ ℕ), RunningIntersection fun k => U (σ k) := by
  refine ⟨fun S _ _ x hx => ?_, fun ⟨n, σ, _⟩ => ?_⟩
  · obtain ⟨d, hd, h⟩ := hx 0
    rwa [show x = d from funext fun p => h p trivial]
  · exact (Finite.of_equiv _ σ).false

private def tri (i : Fin 3) : Set (Fin 3) := {p | p ≠ i}

private theorem tri_not : ¬ ∃ (n : ℕ) (σ : Fin n ≃ Fin 3), RunningIntersection fun k => tri (σ k) := by
  rintro ⟨n, σ, h⟩
  have hn : n = 3 := by simpa using Fintype.card_congr σ
  subst hn
  obtain ⟨m, hm, h⟩ := h 2 (by decide)
  have i1 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have i2 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  have i3 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h0 := h (σ 0) i1.symm ⟨1, by decide, i3⟩
  have h1 := h (σ 1) i2.symm ⟨0, by decide, i3.symm⟩
  have : m = 0 ∨ m = 1 := by have : m.val < 2 := hm; omega
  rcases this with rfl | rfl
  exacts [h0 rfl, h1 rfl]

theorem pairClosed_one_value :
    let U : Fin 3 → Set (Fin 3) := fun i => {p | p ≠ i}
    (∀ S : Set (Fin 3 → Unit), S.Nonempty → PairClosed U S → H U S ⊆ S) ∧
      ¬ ∃ (n : ℕ) (σ : Fin n ≃ Fin 3), RunningIntersection fun k => U (σ k) :=
  ⟨fun _ ⟨s, hs⟩ _ x _ => by rwa [Subsingleton.elim x s], tri_not⟩

theorem pairClosed_empty_no_windows : PairClosed (V := fun _ : Unit => Bool) (fun i : Empty => i.elim) ∅ ∧
    ¬ H (X := fun _ : Unit => Bool) (fun i : Empty => i.elim) ∅ ⊆ ∅ :=
  ⟨by simp [PairClosed], fun h => h (a := fun _ => true) fun i => i.elim⟩

end Cascade.Form.Glue.Windows.RecombiningPairs
