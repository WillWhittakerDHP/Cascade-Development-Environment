import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Withdrawal.LayeredPaths.MinimalWithdrawals

/-!
# Monotone circuits and formulas for availability on layered paths

With internal layers of at most `k ≥ 1` values and blocker sets of at most `β` reports, availability has a monotone
circuit of `n * (k * (k * (2 * β + 3) + 1)) + 1` gates, computing layer by layer which values a path from `lo` reaches
(`Layered.availCircuit`): linear in `n` for fixed `k` and `β`. Splitting a layered path at its middle layer,
availability between two values is the disjunction over the middle value of availability on the two halves, which gives
a monotone formula with at most `(2 * k) ^ Nat.clog 2 n * (β + 1)` leaves and depth at most
`Nat.clog 2 n * (Nat.clog 2 k + 1) + Nat.clog 2 β` (`Layered.availFormula`), that is `(β + 1) * n ^ log₂ (2 * k)` leaves
when `n` is a power of two: polynomial in `n` for fixed `k` and `β`, while the list of minimal withdrawals can have
`2 ^ (n - 1)` members already at `k = 4` (`two_pow_le_M`). The same segments from `lo` are the messages at the cuts in
the search for a report separating two withdrawals (`Layered.cutAnswer`, `Layered.exists_cut_search`).

`log_sq_le_depth` (`Wanted`) states that this depth is of the least possible order when `k` is about `n ^ 0.1` and `β`
is `1`: on some layered paths every monotone formula has depth of order at least `(log n) ^ 2`.  It follows from
the theorem of Karchmer and Wigderson as reported by SRC-0243 (arXiv 2504.08914v1, Theorem 3.4, p. 7), there for the
depth of circuits, which unfold to formulas of the same depth.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {ρ : Type*}

/-- `f` is computed by a monotone formula in the reports with at most `s` leaves, each a report or a constant, and depth
at most `d`. -/
inductive MonotoneFormula : (Finset ρ → Prop) → ℕ → ℕ → Prop
  | report (r : ρ) : MonotoneFormula (r ∈ ·) 1 0
  | const (p : Prop) : MonotoneFormula (fun _ => p) 1 0
  | and {f g : Finset ρ → Prop} {s t d e : ℕ} : MonotoneFormula f s d → MonotoneFormula g t e →
      MonotoneFormula (fun W => f W ∧ g W) (s + t) (max d e + 1)
  | or {f g : Finset ρ → Prop} {s t d e : ℕ} : MonotoneFormula f s d → MonotoneFormula g t e →
      MonotoneFormula (fun W => f W ∨ g W) (s + t) (max d e + 1)
  | mono {f : Finset ρ → Prop} {s t d e : ℕ} : MonotoneFormula f s d → s ≤ t → d ≤ e → MonotoneFormula f t e

namespace MonotoneFormula

lemma congr {f g : Finset ρ → Prop} {s d : ℕ} (h : MonotoneFormula f s d) (e : ∀ W, f W ↔ g W) :
    MonotoneFormula g s d :=
  (funext fun W => propext (e W) : f = g) ▸ h

lemma balanced (isOr : Bool) {ι : Type*} {f : ι → Finset ρ → Prop} {t d : ℕ} (e : ℕ) :
    ∀ s : Finset ι, s.Nonempty → s.card ≤ 2 ^ e → (∀ i ∈ s, MonotoneFormula (f i) t d) →
      MonotoneFormula (fun W => if isOr then ∃ i ∈ s, f i W else ∀ i ∈ s, f i W) (s.card * t) (d + e) := by
  classical
  induction e with
  | zero =>
    intro s hs hc h
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by simpa using hc) hs.card_pos)
    exact ((h a (mem_singleton_self a)).congr fun W => by cases isOr <;> simp).mono (by simp) le_rfl
  | succ e ih =>
    intro s hs hc h
    by_cases h1 : s.card ≤ 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm h1 hs.card_pos)
      exact ((h a (mem_singleton_self a)).congr fun W => by cases isOr <;> simp).mono (by simp) (by omega)
    obtain ⟨u, hus, hu⟩ := Finset.exists_subset_card_eq (s := s) (n := s.card / 2) (by omega)
    have hv : (s \ u).card = s.card - s.card / 2 := by rw [card_sdiff_of_subset hus, hu]
    have hu' : u.Nonempty := Finset.card_pos.1 (by omega)
    have hv' : (s \ u).Nonempty := Finset.card_pos.1 (by omega)
    have Fu := ih u hu' (by rw [hu, pow_succ] at *; omega) fun i hi => h i (hus hi)
    have Fv := ih (s \ u) hv' (by rw [hv, pow_succ] at *; omega) fun i hi => h i (mem_sdiff.1 hi).1
    have hs : s = u ∪ (s \ u) := (union_sdiff_of_subset hus).symm
    have hcard : u.card * t + (s \ u).card * t = s.card * t := by rw [← add_mul, hu, hv]; congr 1; omega
    cases isOr
    · refine ((Fu.and Fv).congr fun W => ?_).mono hcard.le (by omega)
      conv_rhs => rw [hs]
      simp only [Bool.false_eq_true, if_false, mem_union, or_imp, forall_and]
    · refine ((Fu.or Fv).congr fun W => ?_).mono hcard.le (by omega)
      conv_rhs => rw [hs]
      simp only [if_true, mem_union, or_and_right, exists_or]

lemma subset (B : Finset ρ) : MonotoneFormula (B ⊆ ·) (B.card + 1) (Nat.clog 2 B.card) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · exact ((const True).congr fun W => by simp).mono (by simp) (Nat.zero_le _)
  · refine ((balanced false (f := fun r W => r ∈ W) (t := 1) (d := 0) _ B hB (Nat.le_pow_clog one_lt_two _)
      fun r _ => report r).congr fun W => ?_).mono (by simp) (by simp)
    simp [subset_iff]

lemma exists_mem {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Finset ρ → Prop} {t d e : ℕ}
    (hse : s.card ≤ 2 ^ e) (h : ∀ i ∈ s, MonotoneFormula (f i) t d) :
    MonotoneFormula (fun W => ∃ i ∈ s, f i W) (s.card * t) (d + e) :=
  (balanced true e s hs hse h).congr fun W => by simp

end MonotoneFormula

/-- A monotone circuit in the reports: a list of gates, each a report, a constant, or the conjunction or disjunction of
two gates further on in the list, so that gates may be shared. Its size is the length of the list. -/
inductive MonotoneCircuit : List (Finset ρ → Prop) → Prop
  | nil : MonotoneCircuit []
  | report {gs : List (Finset ρ → Prop)} (r : ρ) : MonotoneCircuit gs → MonotoneCircuit ((r ∈ ·) :: gs)
  | const {gs : List (Finset ρ → Prop)} (p : Prop) : MonotoneCircuit gs → MonotoneCircuit ((fun _ => p) :: gs)
  | and {gs : List (Finset ρ → Prop)} {f g : Finset ρ → Prop} : MonotoneCircuit gs → f ∈ gs → g ∈ gs →
      MonotoneCircuit ((fun W => f W ∧ g W) :: gs)
  | or {gs : List (Finset ρ → Prop)} {f g : Finset ρ → Prop} : MonotoneCircuit gs → f ∈ gs → g ∈ gs →
      MonotoneCircuit ((fun W => f W ∨ g W) :: gs)

namespace MonotoneCircuit

lemma subset (B : Finset ρ) {L : List (Finset ρ → Prop)} (hL : MonotoneCircuit L) :
    ∃ H, MonotoneCircuit (H ++ L) ∧ (B ⊆ ·) ∈ H ++ L ∧ H.length ≤ 2 * B.card + 1 := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨[fun _ => True], hL.const True, by
      rw [show (fun W : Finset ρ => (∅ : Finset ρ) ⊆ W) = fun _ => True by funext W; simp]; simp, by simp⟩
  | insert a B ha ih =>
    obtain ⟨H, hH, hm, hl⟩ := ih
    refine ⟨(fun W => a ∈ W ∧ B ⊆ W) :: (a ∈ ·) :: H, ?_, ?_, ?_⟩
    · exact (hH.report a).and (.head _) (.tail _ hm)
    · rw [show (fun W : Finset ρ => insert a B ⊆ W) = fun W => a ∈ W ∧ B ⊆ W by funext W; simp [insert_subset_iff]]
      simp
    · simp [card_insert_of_notMem ha]; omega

lemma exists_mem {ι : Type*} (s : Finset ι) (f : ι → Finset ρ → Prop) (t : ℕ) (Q : List (Finset ρ → Prop) → Prop)
    (hQ : ∀ L H, Q L → Q (H ++ L))
    (h : ∀ i ∈ s, ∀ L, MonotoneCircuit L → Q L → ∃ H, MonotoneCircuit (H ++ L) ∧ f i ∈ H ++ L ∧ H.length ≤ t)
    (L : List (Finset ρ → Prop)) (hL : MonotoneCircuit L) (hQL : Q L) :
    ∃ H, MonotoneCircuit (H ++ L) ∧ (fun W => ∃ i ∈ s, f i W) ∈ H ++ L ∧ H.length ≤ s.card * (t + 1) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[fun _ => False], hL.const False, ?_, by simp⟩
    rw [show (fun W => ∃ i ∈ (∅ : Finset ι), f i W) = fun _ => False by funext W; simp]; simp
  | insert a s ha ih =>
    obtain ⟨H1, c1, m1, l1⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨H2, c2, m2, l2⟩ := h a (mem_insert_self a s) (H1 ++ L) c1 (hQ _ _ hQL)
    refine ⟨(fun W => f a W ∨ ∃ i ∈ s, f i W) :: (H2 ++ H1), ?_, ?_, ?_⟩
    · simpa using c2.or m2 (List.mem_append_right _ m1)
    · rw [show (fun W => ∃ i ∈ insert a s, f i W) = fun W => f a W ∨ ∃ i ∈ s, f i W by funext W; simp]
      simp
    · simp [card_insert_of_notMem ha]; nlinarith

lemma forall_mem {ι : Type*} (s : Finset ι) (F : ι → Finset ρ → Prop) (t : ℕ) (Q : List (Finset ρ → Prop) → Prop)
    (hQ : ∀ L H, Q L → Q (H ++ L))
    (h : ∀ i ∈ s, ∀ L, MonotoneCircuit L → Q L → ∃ H, MonotoneCircuit (H ++ L) ∧ F i ∈ H ++ L ∧ H.length ≤ t)
    (L : List (Finset ρ → Prop)) (hL : MonotoneCircuit L) (hQL : Q L) :
    ∃ H, MonotoneCircuit (H ++ L) ∧ (∀ i ∈ s, F i ∈ H ++ L) ∧ H.length ≤ s.card * t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], hL, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨H1, c1, m1, l1⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨H2, c2, m2, l2⟩ := h a (mem_insert_self a s) (H1 ++ L) c1 (hQ _ _ hQL)
    refine ⟨H2 ++ H1, by simpa using c2, fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · simpa using m2
      · simpa using Or.inr (List.mem_append.1 (m1 i hi))
    · simp [card_insert_of_notMem ha]; nlinarith

end MonotoneCircuit

namespace Layered

variable {n : ℕ} (S : Layered n ρ)

/-- Some path has the values `x` at layer `a` and `y` at layer `b`, and between them its links are available under
`W`. -/
def Seg (W : Finset ρ) (a b : Fin (n + 1)) (x : S.V a) (y : S.V b) : Prop :=
  ∃ p : S.Path, p a = x ∧ p b = y ∧
    ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → S.poss i (p i.castSucc) (p i.succ) ∧ S.B i (p i.castSucc) (p i.succ) ⊆ W

theorem seg_split {W : Finset ρ} {a m b : Fin (n + 1)} (ham : a ≤ m) (hmb : m ≤ b) (x : S.V a) (y : S.V b) :
    S.Seg W a b x y ↔ ∃ z, S.Seg W a m x z ∧ S.Seg W m b z y := by
  constructor
  · rintro ⟨p, hx, hy, hp⟩
    exact ⟨p m, ⟨p, hx, rfl, fun i h1 h2 => hp i h1 (h2.trans hmb)⟩,
      ⟨p, rfl, hy, fun i h1 h2 => hp i (ham.trans h1) h2⟩⟩
  · rintro ⟨z, ⟨p, hx, hz, hp⟩, ⟨q, hz', hy, hq⟩⟩
    refine ⟨S.splice p q m, by simp [splice, ham, hx], ?_, fun i h1 h2 => ?_⟩
    · by_cases h : b ≤ m
      · obtain rfl := le_antisymm h hmb
        simpa [splice, hz] using hz'.symm.trans hy
      · simp [splice, h, hy]
    · by_cases h3 : i.succ ≤ m
      · simpa [splice, h3, Fin.castSucc_lt_succ.le.trans h3] using hp i h1 h3
      · by_cases h4 : i.castSucc ≤ m
        · obtain rfl : i.castSucc = m := le_antisymm h4 (Fin.le_castSucc_iff.2 (not_le.1 h3))
          simpa [splice, h3, hz, ← hz'] using hq i le_rfl h2
        · simpa [splice, h3, h4] using hq i (not_le.1 h4).le h2

theorem seg_link [∀ l, Nonempty (S.V l)] (W : Finset ρ) (i : Fin n) (x : S.V i.castSucc) (y : S.V i.succ) :
    S.Seg W i.castSucc i.succ x y ↔ S.poss i x y ∧ S.B i x y ⊆ W := by
  classical
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ).ne'
  constructor
  · rintro ⟨p, rfl, rfl, hp⟩
    exact hp i le_rfl le_rfl
  · intro h
    refine ⟨Function.update (Function.update (fun _ => Classical.arbitrary _) i.castSucc x) i.succ y, ?_, by simp,
      fun j h1 h2 => ?_⟩
    · rw [Function.update_of_ne hne.symm, Function.update_self]
    · obtain rfl : j = i := le_antisymm (Fin.succ_le_succ_iff.1 (h2.trans_eq rfl)) (Fin.castSucc_le_castSucc_iff.1 h1)
      rwa [Function.update_self, Function.update_of_ne hne.symm, Function.update_self]

theorem segFormula [∀ l, Nonempty (S.V l)] {k β : ℕ} (hk : S.InternalCardLe k) (hk1 : 1 ≤ k)
    (hβ : ∀ i x y, (S.B i x y).card ≤ β) (d : ℕ) :
    ∀ a b : Fin (n + 1), a < b → (b : ℕ) ≤ a + 2 ^ d → ∀ x y,
      MonotoneFormula (fun W => S.Seg W a b x y) ((2 * k) ^ d * (β + 1))
        (d * (Nat.clog 2 k + 1) + Nat.clog 2 β) := by
  classical
  have base (d : ℕ) (a b : Fin (n + 1)) (hab : (b : ℕ) = a + 1) (x y) :
      MonotoneFormula (fun W => S.Seg W a b x y) ((2 * k) ^ d * (β + 1)) (d * (Nat.clog 2 k + 1) + Nat.clog 2 β) := by
    obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b :=
      ⟨⟨a, by omega⟩, Fin.ext rfl, Fin.ext (by simp [hab])⟩
    have hpos : 1 ≤ (2 * k) ^ d := Nat.one_le_pow _ _ (by omega)
    by_cases hp : S.poss i x y
    · exact ((MonotoneFormula.subset (S.B i x y)).congr fun W => by rw [S.seg_link]; simp [hp]).mono
        ((Nat.add_le_add_right (hβ i x y) 1).trans (Nat.le_mul_of_pos_left _ hpos))
        ((Nat.clog_mono_right 2 (hβ i x y)).trans (Nat.le_add_left _ _))
    · exact ((MonotoneFormula.const False).congr fun W => by rw [S.seg_link]; simp [hp]).mono
        (Nat.one_le_iff_ne_zero.2 (by positivity)) (Nat.zero_le _)
  induction d with
  | zero => exact fun a b hab hd => base 0 a b (by simp at hd; omega)
  | succ d ih =>
    intro a b hab hd x y
    by_cases h1 : (b : ℕ) = a + 1
    · exact base _ a b h1 x y
    have hab' : (a : ℕ) < b := hab
    let m : Fin (n + 1) := ⟨(a + b) / 2, by omega⟩
    have ham : a < m := Fin.lt_def.2 (by simp [m]; omega)
    have hmb : m < b := Fin.lt_def.2 (by simp [m]; omega)
    have hm : Fintype.card (S.V m) ≤ k := hk m (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) ham))
      (ne_of_lt (lt_of_lt_of_le hmb (Fin.le_last _)))
    rw [pow_succ] at hd
    have hd1 : (m : ℕ) ≤ a + 2 ^ d := by simp only [m]; omega
    have hd2 : (b : ℕ) ≤ m + 2 ^ d := by simp only [m]; omega
    have := (MonotoneFormula.exists_mem (s := univ) univ_nonempty (e := Nat.clog 2 k)
      (f := fun z W => S.Seg W a m x z ∧ S.Seg W m b z y)
      ((card_univ.trans_le hm).trans (Nat.le_pow_clog one_lt_two k))
      fun z _ => (ih a m ham hd1 x z).and (ih m b hmb hd2 z y))
    refine (this.congr fun W => by simp [S.seg_split ham.le hmb.le]).mono ?_ (by rw [max_self]; ring_nf; omega)
    rw [card_univ, pow_succ]
    calc Fintype.card (S.V m) * ((2 * k) ^ d * (β + 1) + (2 * k) ^ d * (β + 1))
        ≤ k * ((2 * k) ^ d * (β + 1) + (2 * k) ^ d * (β + 1)) := Nat.mul_le_mul_right _ hm
      _ = _ := by ring

theorem availFormula {k β : ℕ} (hk : S.InternalCardLe k) (hk1 : 1 ≤ k) (hβ : ∀ i x y, (S.B i x y).card ≤ β) :
    MonotoneFormula S.Avail ((2 * k) ^ Nat.clog 2 n * (β + 1)) (Nat.clog 2 n * (Nat.clog 2 k + 1) + Nat.clog 2 β) := by
  have hpos : 1 ≤ (2 * k) ^ Nat.clog 2 n * (β + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  by_cases hne : ∀ l, Nonempty (S.V l)
  swap
  · obtain ⟨l, hl⟩ := not_forall.1 hne
    exact ((MonotoneFormula.const False).congr fun W => ⟨False.elim, fun ⟨p, _⟩ => hl ⟨p l⟩⟩).mono hpos (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ((MonotoneFormula.const (S.Avail ∅)).congr fun W => ?_).mono hpos (Nat.zero_le _)
    exact ⟨fun ⟨p, _, h0, hn⟩ => ⟨p, fun i => i.elim0, h0, hn⟩, fun ⟨p, _, h0, hn⟩ => ⟨p, fun i => i.elim0, h0, hn⟩⟩
  refine (S.segFormula hk hk1 hβ _ 0 (Fin.last n) (Fin.lt_def.2 (by simp; omega))
    (by simpa using Nat.le_pow_clog one_lt_two n) S.lo S.ro).congr fun W => ?_
  exact ⟨fun ⟨p, h0, hn, hp⟩ => ⟨p, fun i => hp i (Fin.zero_le _) (Fin.le_last _), h0, hn⟩,
    fun ⟨p, hp, h0, hn⟩ => ⟨p, h0, hn, fun i _ _ => hp i⟩⟩

/-- For every number `n` of links some layered paths with at most `n ^ 0.1` values on each internal layer and at most
one report on each link need monotone formulas of depth at least a constant times `(log n) ^ 2`. -/
def log_sq_le_depth : Cascade.Wanted :=
  ⟨∃ C : ℕ, ∀ n : ℕ, ∃ (ρ : Type) (S : Layered n ρ) (k : ℕ), k ^ 10 ≤ n ∧ S.InternalCardLe k ∧
    (∀ i x y, (S.B i x y).card ≤ 1) ∧ ∀ s d, MonotoneFormula S.Avail s d → Nat.log 2 n ^ 2 ≤ C * d⟩

theorem availCircuit {k β : ℕ} (hk : S.InternalCardLe k) (hk1 : 1 ≤ k) (hβ : ∀ i x y, (S.B i x y).card ≤ β) :
    ∃ L, MonotoneCircuit L ∧ S.Avail ∈ L ∧ L.length ≤ n * (k * (k * (2 * β + 3) + 1)) + 1 := by
  classical
  by_cases hne : ∀ l, Nonempty (S.V l)
  swap
  · obtain ⟨l, hl⟩ := not_forall.1 hne
    refine ⟨[fun _ => False], MonotoneCircuit.nil.const False, ?_, by simp⟩
    rw [show S.Avail = fun _ => False from funext fun W => propext ⟨fun ⟨p, _⟩ => hl ⟨p l⟩, False.elim⟩]; simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨[fun _ => S.Avail ∅], MonotoneCircuit.nil.const _, ?_, by simp⟩
    rw [show S.Avail = fun _ => S.Avail ∅ from funext fun W => propext ⟨fun ⟨p, _, h0, hn⟩ =>
      ⟨p, fun i => i.elim0, h0, hn⟩, fun ⟨p, _, h0, hn⟩ => ⟨p, fun i => i.elim0, h0, hn⟩⟩]
    simp
  have two (a b : Fin (n + 1)) (hab : a ≠ b) (x : S.V a) (y : S.V b) : ∃ p : S.Path, p a = x ∧ p b = y :=
    ⟨Function.update (Function.update (fun l => Classical.arbitrary (S.V l)) a x) b y, by
      rw [Function.update_of_ne hab, Function.update_self], Function.update_self ..⟩
  have hl0 : Fin.last n ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this; omega
  let U (l : Fin (n + 1)) : Finset (S.V l) := univ.filter fun x =>
    (∃ p : S.Path, p 0 = S.lo ∧ p l = x) ∧ ∃ p : S.Path, p l = x ∧ p (Fin.last n) = S.ro
  have hU (l) : (U l).card ≤ k := by
    by_cases h0 : l = 0
    · subst h0
      refine (card_le_one.2 fun x hx y hy => ?_).trans hk1
      obtain ⟨⟨p, hp, rfl⟩, -⟩ := (mem_filter.1 hx).2
      obtain ⟨⟨q, hq, rfl⟩, -⟩ := (mem_filter.1 hy).2
      rw [hp, hq]
    by_cases hl : l = Fin.last n
    · subst hl
      refine (card_le_one.2 fun x hx y hy => ?_).trans hk1
      obtain ⟨-, p, rfl, hp⟩ := (mem_filter.1 hx).2
      obtain ⟨-, q, rfl, hq⟩ := (mem_filter.1 hy).2
      rw [hp, hq]
    · exact (card_filter_le _ _).trans (by rw [card_univ]; exact hk l h0 hl)
  let R (l : Fin (n + 1)) (x : S.V l) : Finset ρ → Prop := fun W => S.Seg W 0 l S.lo x
  let Q (l : Fin (n + 1)) (L : List (Finset ρ → Prop)) : Prop := ∀ x ∈ U l, R l x ∈ L
  have hQ (l) : ∀ L H, Q l L → Q l (H ++ L) := fun L H h x hx => List.mem_append_right _ (h x hx)
  have hrec (i : Fin n) (y : S.V i.succ) (W : Finset ρ) :
      R i.succ y W ↔ ∃ x ∈ U i.castSucc, R i.castSucc x W ∧ S.poss i x y ∧ S.B i x y ⊆ W := by
    simp only [R]
    rw [S.seg_split (Fin.zero_le _) Fin.castSucc_lt_succ.le]
    constructor
    · rintro ⟨z, h1, h2⟩
      obtain ⟨p, hp0, hpz, -⟩ := id h1
      exact ⟨z, mem_filter.2 ⟨mem_univ _, ⟨p, hp0, hpz⟩, two _ _ (Fin.castSucc_lt_last i).ne z S.ro⟩,
        h1, (S.seg_link W i z y).1 h2⟩
    · rintro ⟨x, -, h1, h2⟩
      exact ⟨x, h1, (S.seg_link W i x y).2 h2⟩
  have layer (l : Fin (n + 1)) :
      ∃ L, MonotoneCircuit L ∧ Q l L ∧ L.length ≤ l * (k * (k * (2 * β + 3) + 1)) + 1 := by
    induction l using Fin.induction with
    | zero =>
      refine ⟨[fun _ => True], MonotoneCircuit.nil.const True, fun x hx => ?_, by simp⟩
      obtain ⟨⟨p, hp, rfl⟩, -⟩ := (mem_filter.1 hx).2
      rw [show R 0 (p 0) = fun _ => True from funext fun W => propext ⟨fun _ => trivial, fun _ =>
        ⟨p, hp, rfl, fun i _ h => absurd h (not_le.2 i.succ_pos)⟩⟩]
      simp
    | succ i ih =>
      obtain ⟨L, hL, hQL, hl⟩ := ih
      have link (y : S.V i.succ) (x) (hx : x ∈ U i.castSucc) (L'' : List (Finset ρ → Prop))
          (hL'' : MonotoneCircuit L'') (hQ'' : Q i.castSucc L'') : ∃ H, MonotoneCircuit (H ++ L'') ∧
            (fun W => R i.castSucc x W ∧ S.poss i x y ∧ S.B i x y ⊆ W) ∈ H ++ L'' ∧ H.length ≤ 2 * β + 2 := by
        by_cases hp : S.poss i x y
        · obtain ⟨H1, c1, m1, l1⟩ := MonotoneCircuit.subset (S.B i x y) hL''
          refine ⟨(fun W => R i.castSucc x W ∧ S.B i x y ⊆ W) :: H1,
            c1.and (List.mem_append_right _ (hQ'' x hx)) m1, ?_, ?_⟩
          · rw [show (fun W => R i.castSucc x W ∧ S.poss i x y ∧ S.B i x y ⊆ W) =
              fun W => R i.castSucc x W ∧ S.B i x y ⊆ W from funext fun W => by simp [hp]]
            simp
          · have := hβ i x y; simp; omega
        · refine ⟨[fun _ => False], hL''.const False, ?_, by simp⟩
          rw [show (fun W => R i.castSucc x W ∧ S.poss i x y ∧ S.B i x y ⊆ W) = fun _ => False from
            funext fun W => by simp [hp]]
          simp
      have value (y) (_ : y ∈ U i.succ) (L' : List (Finset ρ → Prop)) (hL' : MonotoneCircuit L')
          (hQ' : Q i.castSucc L') : ∃ H, MonotoneCircuit (H ++ L') ∧ R i.succ y ∈ H ++ L' ∧
            H.length ≤ k * (2 * β + 3) + 1 := by
        obtain ⟨H', hH', hm', hlen'⟩ := MonotoneCircuit.exists_mem (U i.castSucc)
          (fun x W => R i.castSucc x W ∧ S.poss i x y ∧ S.B i x y ⊆ W) (2 * β + 2) (Q i.castSucc) (hQ _)
          (link y) L' hL' hQ'
        refine ⟨H', hH', ?_, ?_⟩
        · rw [show R i.succ y = _ from funext fun W => propext (hrec i y W)]; exact hm'
        · have := Nat.mul_le_mul_right (2 * β + 2 + 1) (hU i.castSucc); nlinarith
      obtain ⟨H, hH, hm, hlen⟩ := MonotoneCircuit.forall_mem (U i.succ) (R i.succ) (k * (2 * β + 3) + 1)
        (Q i.castSucc) (hQ _) value L hL hQL
      refine ⟨H ++ L, hH, hm, ?_⟩
      simp only [List.length_append, Fin.val_succ, Fin.coe_castSucc] at hl ⊢
      have := Nat.mul_le_mul_right (k * (2 * β + 3) + 1) (hU i.succ)
      nlinarith
  obtain ⟨L, hL, hQL, hl⟩ := layer (Fin.last n)
  refine ⟨L, hL, ?_, by simpa using hl⟩
  obtain ⟨p, hp0, hpn⟩ := two 0 (Fin.last n) hl0.symm S.lo S.ro
  have := hQL S.ro (mem_filter.2 ⟨mem_univ _, ⟨p, hp0, hpn⟩, ⟨p, hpn, hpn⟩⟩)
  rwa [show S.Avail = R (Fin.last n) S.ro from funext fun W => propext
    ⟨fun ⟨p, hp, h0, hn⟩ => ⟨p, h0, hn, fun i _ _ => hp i⟩,
      fun ⟨p, h0, hn, hp⟩ => ⟨p, fun i => hp i (Fin.zero_le _) (Fin.le_last _), h0, hn⟩⟩]

end Layered

end Cascade.Withdrawal.LayeredPaths
