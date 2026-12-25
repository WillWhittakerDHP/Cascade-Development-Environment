import Cascade.DescriptionCount
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Count

/-!
# Threshold questions about the description count

For a unary formula, "at least `n` descriptions satisfy it" is a formula of the reference language on any given input
(`fsem_atLeast`).  The formula depends on the input: for `2 ≤ n` no single sentence says "at least `n` descriptions
denote" on every input (`no_uniform_atLeast`).  Removing the constraints and reports keeps every possible count, for
any formula (`PossibleCount.of_premises`).  For a unary formula over an acyclic organization the possible counts lie in
the interval read from the candidates alone (`PossibleCount.mem_Icc`).
-/

set_option autoImplicit false

namespace Cascade.DescriptionCount
open Cascade Cascade.Answer

theorem cntR_eq_count (p : ℕ → Bool) (n : ℕ) : cntR p n = Nat.count (p ·) n := by
  induction n with
  | zero => simp [cntR]
  | succ n ih => rw [cntR_succ, Nat.count_succ, ih]

theorem PossibleCount.of_premises {I : Input} {φ : Fml} {k : ℕ} (h : PossibleCount I φ k) :
    PossibleCount { I with constraints := [], reports := [] } φ k := by
  obtain ⟨W, hW, rfl⟩ := h
  refine ⟨W, ⟨hW.dom, hW.exist, by simp, by simp⟩, ?_⟩
  unfold countOf
  congr 1
  funext x
  exact decide_eq_decide.2 (fsem_congr I { I with constraints := [], reports := [] } rfl rfl W _ _ _)

theorem PossibleCount.mem_Icc {I : Input} {φ : Fml} {k : ℕ} (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true)
    (h : PossibleCount I φ k) : k ∈ Set.Icc (countLo I φ) (countHi I φ) := by
  obtain ⟨W, hW, rfl⟩ := h
  have e (x : ℕ) : fsem I W I.laws [x] φ ↔ uev I.org (W.ref x) φ = true :=
    (fsem_usem I W I.laws x [] φ hu).trans (uev_iff I.org hc _ φ hu).symm
  refine ⟨cntR_mono _ fun x _ hx => ?_, cntR_mono _ fun x _ hx => ?_⟩
  · simpa [e] using List.all_eq_true.1 hx _ (hW.dom x)
  · exact List.any_eq_true.2 ⟨_, hW.dom x, by simpa [e] using hx⟩

/-- "At least `n` descriptions satisfy `φ`": some `n` of the declared descriptions all do.  It names every description,
so it depends on their number, which is part of the input. -/
def atLeast (I : Input) (φ : Fml) (n : ℕ) : Fml :=
  (((List.range I.nDesc).sublistsLen n).map fun S => (S.map (inst · φ)).foldr .and .tt).foldr .or .ff

theorem fsem_atLeast (I : Input) {φ : Fml} (hu : uf φ = true) (n : ℕ) (W : World) :
    fsem I W I.laws [] (atLeast I φ n) ↔ n ≤ countOf I φ W := by
  classical
  have hor (l : List Fml) : fsem I W I.laws [] (l.foldr .or .ff) ↔ ∃ ψ ∈ l, fsem I W I.laws [] ψ := by
    induction l with
    | nil => simp [fsem]
    | cons ψ l ih => simp [fsem_or, ih]
  have hand (l : List Fml) : fsem I W I.laws [] (l.foldr .and .tt) ↔ ∀ ψ ∈ l, fsem I W I.laws [] ψ := by
    induction l with
    | nil => simp [fsem]
    | cons ψ l ih => simp [fsem_and, ih]
  simp only [atLeast, hor, List.mem_map, exists_exists_and_eq_and, hand, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.mem_sublistsLen, fsem_inst I W I.laws [] _ φ hu, ← fsem_usem I W I.laws _ [] φ hu,
    countOf, cntR]
  constructor
  · rintro ⟨S, ⟨hS, rfl⟩, h⟩
    simpa [List.filter_eq_self.2 fun d hd => decide_eq_true (h d hd)] using
      (hS.filter fun x => decide (fsem I W I.laws [x] φ)).length_le
  · intro h
    refine ⟨_, ⟨(List.take_sublist n _).trans List.filter_sublist, List.length_take_of_le h⟩, fun d hd => ?_⟩
    simpa using (List.mem_filter.1 (List.mem_of_mem_take hd)).2

theorem no_uniform_atLeast {n : ℕ} (hn : 2 ≤ n) : ¬ ∃ ψ : Fml, ∀ (I : Input) (W : World), I.checkWF = true →
    Admissible I W → (fsem I W I.laws [] ψ ↔ n ≤ countOf I (.denotes (.v 0)) W) := by
  let I (m : ℕ) : Input :=
    ⟨m + n, List.replicate (m + n) [none, some 0], ⟨1, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => [0]⟩, [], [], [], []⟩
  let W (m a : ℕ) : World := ⟨fun d => if m ≤ d ∧ d < m + a then some 0 else none, fun _ => true, fun _ _ => true⟩
  let Same (m a b : ℕ) (e e' : List ℕ) : Prop := ∀ k, (W m a).ref (e.getD k 0) = (W m b).ref (e'.getD k 0)
  have tm (t : Tm) : ∃ N, ∀ m ≥ N, ∀ {a b e e'}, Same m a b e e' →
      (W m a).ref (t.eval e) = (W m b).ref (t.eval e') := by
    cases t with
    | v k => exact ⟨0, fun m _ a b e e' h => h k⟩
    | d i => exact ⟨i + 1, fun m hm a b e e' _ => by
        have : ¬ m ≤ i := by omega
        simp [W, Tm.eval, this]⟩
  have match' {m a b x : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hbn : b ≤ n) :
      ∃ y < m + n, (W m a).ref x = (W m b).ref y := by
    by_cases hx : m ≤ x ∧ x < m + a
    · exact ⟨m, by omega, by simp [W, hx, hb]⟩
    · exact ⟨0, by omega, by simp only [W, if_neg hx]; rw [if_neg (by omega)]⟩
  have cons {m a b e e' x y} (h : Same m a b e e') (hx : (W m a).ref x = (W m b).ref y) :
      Same m a b (x :: e) (y :: e') := by
    rintro (_ | k)
    · exact hx
    · exact h k
  have key (φ : Fml) : ∃ N, ∀ m ≥ N, ∀ a b, 0 < a → a ≤ n → 0 < b → b ≤ n → ∀ e e' : List ℕ, Same m a b e e' →
      (fsem (I m) (W m a) [] e φ ↔ fsem (I m) (W m b) [] e' φ) := by
    induction φ with
    | tt | ff => exact ⟨0, fun m _ a b _ _ _ _ e e' _ => by simp only [fsem]⟩
    | exists_ => exact ⟨0, fun m _ a b _ _ _ _ e e' _ => by simp only [fsem, W]⟩
    | law => exact ⟨0, fun m _ a b _ _ _ _ e e' _ => by simp [fsem]⟩
    | not p ih =>
      obtain ⟨N, h⟩ := ih
      exact ⟨N, fun m hm a b h1 h2 h3 h4 e e' he => by simp only [fsem, h m hm a b h1 h2 h3 h4 e e' he]⟩
    | and p q ihp ihq | or p q ihp ihq =>
      obtain ⟨N, h⟩ := ihp
      obtain ⟨M, k⟩ := ihq
      exact ⟨max N M, fun m hm a b h1 h2 h3 h4 e e' he => by
        simp only [fsem, h m (by omega) a b h1 h2 h3 h4 e e' he, k m (by omega) a b h1 h2 h3 h4 e e' he]⟩
    | denotes t | refIs t | constituent _ t | member _ t | inComponent _ _ t | reaches t =>
      obtain ⟨N, h⟩ := tm t
      exact ⟨N, fun m hm a b _ _ _ _ e e' he => by simp only [fsem, h m hm he]⟩
    | attrIs _ t =>
      obtain ⟨N, h⟩ := tm t
      exact ⟨N, fun m hm a b _ _ _ _ e e' he => by simp only [fsem, h m hm he]; rfl⟩
    | coref t u =>
      obtain ⟨N, h⟩ := tm t
      obtain ⟨M, k⟩ := tm u
      exact ⟨max N M, fun m hm a b _ _ _ _ e e' he => by simp only [fsem, h m (by omega) he, k m (by omega) he]⟩
    | allQ p q ihp ihq =>
      obtain ⟨N, h⟩ := ihp
      obtain ⟨M, k⟩ := ihq
      refine ⟨max 1 (max N M), fun m hm a b h1 h2 h3 h4 e e' he => ?_⟩
      simp only [fsem]
      constructor
      · intro H y hy hp
        obtain ⟨x, hx, hxy⟩ := match' (a := b) (x := y) (m := m) (by omega) h1 h2
        exact (k m (by omega) a b h1 h2 h3 h4 _ _ (cons he hxy.symm)).1
          (H x hx ((h m (by omega) a b h1 h2 h3 h4 _ _ (cons he hxy.symm)).2 hp))
      · intro H x hx hp
        obtain ⟨y, hy, hxy⟩ := match' (a := a) (x := x) (m := m) (by omega) h3 h4
        exact (k m (by omega) a b h1 h2 h3 h4 _ _ (cons he hxy)).2
          (H y hy ((h m (by omega) a b h1 h2 h3 h4 _ _ (cons he hxy)).1 hp))
    | someQ p q ihp ihq =>
      obtain ⟨N, h⟩ := ihp
      obtain ⟨M, k⟩ := ihq
      refine ⟨max 1 (max N M), fun m hm a b h1 h2 h3 h4 e e' he => ?_⟩
      simp only [fsem]
      constructor
      · rintro ⟨x, hx, hp, hq⟩
        obtain ⟨y, hy, hxy⟩ := match' (a := a) (x := x) (m := m) (by omega) h3 h4
        exact ⟨y, hy, (h m (by omega) a b h1 h2 h3 h4 _ _ (cons he hxy)).1 hp,
          (k m (by omega) a b h1 h2 h3 h4 _ _ (cons he hxy)).1 hq⟩
      · rintro ⟨y, hy, hp, hq⟩
        obtain ⟨x, hx, hxy⟩ := match' (a := b) (x := y) (m := m) (by omega) h1 h2
        exact ⟨x, hx, (h m (by omega) a b h1 h2 h3 h4 _ _ (cons he hxy.symm)).2 hp,
          (k m (by omega) a b h1 h2 h3 h4 _ _ (cons he hxy.symm)).2 hq⟩
  rintro ⟨ψ, h⟩
  obtain ⟨N, hN⟩ := key ψ
  have adm (m a : ℕ) (ha : a ≤ n) : Admissible (I m) (W m a) := by
    refine ⟨fun d => ?_, fun _ _ _ _ => rfl, by simp [I], by simp [I]⟩
    by_cases hd : d < m + n
    · by_cases hx : m ≤ d ∧ d < m + a <;> simp [I, W, Input.candOf, hd, hx]
    · have : ¬ (m ≤ d ∧ d < m + a) := by omega
      simp [I, W, Input.candOf, hd, this]
  have wf (m : ℕ) : (I m).checkWF = true := by
    have : (I 0).org.wellFormed = true := by simp only [I]; decide +kernel
    simpa [Input.checkWF, I] using this
  classical
  have cnt (m a : ℕ) (ha : a ≤ n) : countOf (I m) (.denotes (.v 0)) (W m a) = a := by
    have e : (fun x => decide (fsem (I m) (W m a) (I m).laws [x] (.denotes (.v 0)))) =
        fun x => decide (m ≤ x ∧ x < m + a) := by
      funext x; simp [fsem, W, Tm.eval]
    rw [countOf, e, cntR_eq_count, Nat.count_eq_card_filter_range]
    have : (Finset.range (m + n)).filter (fun x => m ≤ x ∧ x < m + a) = Finset.Ico m (m + a) := by
      ext x; simp; omega
    simp only [I, decide_eq_true_eq, this, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h1 := (h (I (N + 1)) (W (N + 1) n) (wf _) (adm _ _ le_rfl)).2 (cnt _ _ le_rfl).ge
  have h2 := (h (I (N + 1)) (W (N + 1) 1) (wf _) (adm _ _ (by omega))).1
    ((hN (N + 1) (by omega) n 1 (by omega) le_rfl (by omega) (by omega) [] [] fun k => by simp [W]).1 h1)
  rw [cnt _ _ (by omega)] at h2
  omega

end Cascade.DescriptionCount
