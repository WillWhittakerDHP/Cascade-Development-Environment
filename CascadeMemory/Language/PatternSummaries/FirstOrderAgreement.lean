import Mathlib.ModelTheory.Semantics
import CascadeMemory.Language.PatternSummaries.Retention

/-!
# First-order agreement of descriptions

A finite description `t : X → Finset F` is a first-order structure with one unary predicate for each property.  Two
descriptions satisfy the same sentences of quantifier rank at most `r` iff their multiplicities clipped at `r` agree
(`rank_agree_iff`), and the same equality-free sentences iff their supports agree (`eqFree_agree_iff`).  `X` may be
empty.
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.FirstOrderAgreement

open Finset FirstOrder.Language
open scoped FirstOrder

/-- The relation symbols: one unary predicate for each property. -/
inductive Has (F : Type) : ℕ → Type
  | has (f : F) : Has F 1

/-- The first-order language of the properties in `F`. -/
def unary (F : Type) : FirstOrder.Language := ⟨fun _ => Empty, Has F⟩

/-- The quantifier rank of a formula: the greatest depth of nested quantifiers. -/
def rank {L : FirstOrder.Language} {α : Type} : ∀ {n}, L.BoundedFormula α n → ℕ
  | _, .imp φ ψ => max (rank φ) (rank ψ)
  | _, .all φ => rank φ + 1
  | _, _ => 0

/-- The formula has no equality symbol. -/
def EqFree {L : FirstOrder.Language} {α : Type} : ∀ {n}, L.BoundedFormula α n → Prop
  | _, .equal _ _ => False
  | _, .imp φ ψ => EqFree φ ∧ EqFree ψ
  | _, .all φ => EqFree φ
  | _, _ => True

variable {F X Y : Type}

/-- The structure of a description: `f` holds of `x` when `f ∈ t x`. -/
abbrev struct (t : X → Finset F) : (unary F).Structure X where
  funMap := Empty.elim
  RelMap | .has f, xs => f ∈ t (xs 0)

/-- The sentence `φ` is true of the description `t`. -/
def Sat (t : X → Finset F) (φ : (unary F).Sentence) : Prop := @Sentence.Realize _ X (struct t) φ

theorem realize_iff_of_backForth (t : X → Finset F) (u : Y → Finset F) {e : Prop}
    (E : ℕ → ∀ n, (Fin n → X) → (Fin n → Y) → Prop)
    (atoms : ∀ {k n xs ys}, E k n xs ys → ∀ i, t (xs i) = u (ys i))
    (eqs : e → ∀ {k n xs ys}, E k n xs ys → ∀ i j, xs i = xs j ↔ ys i = ys j)
    (forth : ∀ {k n xs ys}, E (k + 1) n xs ys → ∀ x, ∃ y, E k _ (Fin.snoc xs x) (Fin.snoc ys y))
    (back : ∀ {k n xs ys}, E (k + 1) n xs ys → ∀ y, ∃ x, E k _ (Fin.snoc xs x) (Fin.snoc ys y))
    {n : ℕ} (φ : (unary F).BoundedFormula Empty n) (hφ : EqFree φ ∨ e) {k : ℕ} (hk : rank φ ≤ k)
    {xs : Fin n → X} {ys : Fin n → Y} (h : E k n xs ys) :
    let T : (unary F).Structure X := struct t
    let U : (unary F).Structure Y := struct u
    φ.Realize default xs ↔ φ.Realize default ys := by
  intro T U
  induction φ generalizing k with
  | falsum => rfl
  | equal a b =>
    obtain (⟨⟨⟩⟩ | i) | ⟨⟨⟩⟩ := a
    obtain (⟨⟨⟩⟩ | j) | ⟨⟨⟩⟩ := b
    exact eqs (hφ.resolve_left id) h i j
  | rel R ts =>
    obtain ⟨f⟩ := R
    change f ∈ t ((ts 0).realize _) ↔ f ∈ u ((ts 0).realize _)
    obtain (⟨⟨⟩⟩ | i) | ⟨⟨⟩⟩ := ts 0
    exact iff_of_eq (congrArg (f ∈ ·) (atoms h i))
  | imp φ ψ iφ iψ =>
    exact imp_congr (iφ (hφ.imp_left And.left) (le_of_max_le_left hk) h)
      (iψ (hφ.imp_left And.right) (le_of_max_le_right hk) h)
  | all φ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hk)
    have ih' {x y} := ih (xs := Fin.snoc xs x) (ys := Fin.snoc ys y) hφ (Nat.le_of_succ_le_succ hk)
    exact ⟨fun H y => (back h y).elim fun x hx => (ih' hx).1 (H x),
      fun H x => (forth h x).elim fun y hy => (ih' hy).2 (H y)⟩

/-- At least `j` constituents have exactly the pattern `T`. -/
noncomputable def atLeast [Finite F] (T : Finset F) (j : ℕ) : (unary F).Sentence :=
  open Classical in
  (BoundedFormula.iInf (fun p : {p : Fin j × Fin j // p.1 ≠ p.2} => ∼((&p.1.1).bdEqual &p.1.2)) ⊓
    BoundedFormula.iInf fun p : Fin j × F =>
      if p.2 ∈ T then Relations.boundedFormula₁ (L := unary F) (Has.has p.2) &p.1
      else ∼(Relations.boundedFormula₁ (L := unary F) (Has.has p.2) &p.1)).exs

theorem iInf_closed {L : FirstOrder.Language} {β : Type} [Finite β] {n : ℕ} (P : L.BoundedFormula Empty n → Prop)
    (top : P ⊤) (inf : ∀ φ ψ, P φ → P ψ → P (φ ⊓ ψ)) {f : β → L.BoundedFormula Empty n} (h : ∀ b, P (f b)) :
    P (.iInf f) := by
  let := Fintype.ofFinite β
  have (l : List β) : P ((l.map f).foldr (· ⊓ ·) ⊤) := by
    induction l with
    | nil => exact top
    | cons b l ih => exact inf _ _ (h b) ih
  exact this _

theorem rank_exs {L : FirstOrder.Language} {n : ℕ} (φ : L.BoundedFormula Empty n) : rank φ.exs = rank φ + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [BoundedFormula.exs, ih]; change max (max _ 0 + 1) 0 + n = _; omega

theorem rank_atLeast [Finite F] (T : Finset F) (j : ℕ) : rank (atLeast T j) = j := by
  have inf {n} (φ ψ : (unary F).BoundedFormula Empty n) (h : rank φ = 0) (h' : rank ψ = 0) : rank (φ ⊓ ψ) = 0 := by
    change max (max _ (max _ _)) _ = 0
    simp [h, h', rank]
  rw [atLeast, rank_exs, inf]
  · exact zero_add j
  · exact iInf_closed (rank · = 0) rfl inf fun _ => rfl
  · refine iInf_closed (rank · = 0) rfl inf fun p => ?_
    split <;> rfl

theorem eqFree_atLeast_one [Finite F] (T : Finset F) : EqFree (atLeast T 1) := by
  have inf {n} (φ ψ : (unary F).BoundedFormula Empty n) (h : EqFree φ) (h' : EqFree ψ) : EqFree (φ ⊓ ψ) :=
    ⟨⟨h, h', trivial⟩, trivial⟩
  refine ⟨⟨inf _ _ (iInf_closed _ ⟨trivial, trivial⟩ inf fun p => (p.2 (Subsingleton.elim _ _)).elim)
    (iInf_closed _ ⟨trivial, trivial⟩ inf fun p => ?_), trivial⟩, trivial⟩
  split
  · trivial
  · exact ⟨trivial, trivial⟩

variable [DecidableEq F] [Fintype X] [Fintype Y]

open Classical in
/-- How many constituents outside the tuple have pattern `T`. -/
noncomputable def rest (t : X → Finset F) {n : ℕ} (xs : Fin n → X) (T : Finset F) : ℕ :=
  (univ.filter fun x => t x = T ∧ ∀ i, xs i ≠ x).card

open Classical in
theorem rest_snoc (t : X → Finset F) {n : ℕ} (xs : Fin n → X) (x : X) (T : Finset F) :
    rest t (Fin.snoc xs x : Fin (n + 1) → X) T = rest t xs T - if t x = T ∧ ∀ i, xs i ≠ x then 1 else 0 := by
  have : (univ.filter fun z => t z = T ∧ ∀ i, (Fin.snoc xs x : Fin (n + 1) → X) i ≠ z) =
      (univ.filter fun z => t z = T ∧ ∀ i, xs i ≠ z).erase x := by
    ext z
    simp [Fin.forall_fin_succ', eq_comm (a := z)]
    tauto
  rw [rest, this, card_erase_eq_ite, rest]
  simp only [mem_filter, mem_univ, true_and]
  split <;> rfl

/-- What `k` quantifiers with equality see of two tuples: patterns, equalities and clipped counts of what is left. -/
def Alike (t : X → Finset F) (u : Y → Finset F) (k n : ℕ) (xs : Fin n → X) (ys : Fin n → Y) : Prop :=
  (∀ i, t (xs i) = u (ys i)) ∧ (∀ i j, xs i = xs j ↔ ys i = ys j) ∧ ∀ T, min (rest t xs T) k = min (rest u ys T) k

theorem Alike.forth {t : X → Finset F} {u : Y → Finset F} {k n : ℕ} {xs : Fin n → X} {ys : Fin n → Y}
    (h : Alike t u (k + 1) n xs ys) (x : X) : ∃ y, Alike t u k _ (Fin.snoc xs x) (Fin.snoc ys y) := by
  classical
  obtain ⟨y, hy, hxy⟩ : ∃ y, t x = u y ∧ ∀ i, xs i = x ↔ ys i = y := by
    by_cases hx : ∃ i, xs i = x
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨ys i, h.1 i, fun j => h.2.1 j i⟩
    · push Not at hx
      have : 0 < rest t xs (t x) := card_pos.2 ⟨x, by simpa using hx⟩
      have := h.2.2 (t x)
      obtain ⟨y, hy⟩ := card_pos.1 (show 0 < rest u ys (t x) by omega)
      simp only [mem_filter, mem_univ, true_and] at hy
      exact ⟨y, hy.1.symm, fun i => iff_of_false (hx i) (hy.2 i)⟩
  refine ⟨y, Fin.lastCases (by simpa using hy) (by simpa using h.1), ?_, fun T => ?_⟩
  · simp [Fin.forall_fin_succ', h.2.1, hxy, eq_comm (a := x), eq_comm (a := y)]
  · have := h.2.2 T
    simp only [rest_snoc, hy, Ne, hxy]
    split <;> omega

variable [Fintype F]

theorem sat_atLeast (t : X → Finset F) (T : Finset F) (j : ℕ) : Sat t (atLeast T j) ↔ j ≤ mult t T := by
  let := struct t
  have key (xs : Fin j → X) : (∀ i i', i ≠ i' → xs i ≠ xs i') ∧ (∀ i f, if f ∈ T then f ∈ t (xs i) else f ∉ t (xs i)) ↔
      xs.Injective ∧ ∀ i, t (xs i) = T := by
    refine and_congr (forall₂_congr fun i i' => not_imp_not) (forall_congr' fun i => ?_)
    rw [Finset.ext_iff]
    exact forall_congr' fun f => by split <;> simp [*]
  trans ∃ xs : Fin j → X, xs.Injective ∧ ∀ i, t (xs i) = T
  · rw [Sat, atLeast, Sentence.Realize, BoundedFormula.realize_exs]
    refine exists_congr fun xs => ?_
    rw [← key, BoundedFormula.realize_inf, BoundedFormula.realize_iInf, BoundedFormula.realize_iInf]
    refine and_congr (by simp) (Prod.forall.trans (forall₂_congr fun i f => ?_))
    dsimp only
    split <;> rfl
  · rw [mult, ← Fintype.card_coe]
    constructor
    · rintro ⟨xs, hi, h⟩
      simpa using Fintype.card_le_of_injective (fun i => (⟨xs i, by simp [h]⟩ : {x // x ∈ univ.filter (t · = T)}))
        fun i i' e => hi (congrArg Subtype.val e)
    · intro h
      obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin j).trans_le h)
      exact ⟨fun i => g i, Subtype.val_injective.comp g.injective, fun i => (mem_filter.1 (g i).2).2⟩

theorem rank_agree_iff (r : ℕ) (t : X → Finset F) (u : Y → Finset F) :
    (∀ φ : (unary F).Sentence, rank φ ≤ r → (Sat t φ ↔ Sat u φ)) ↔ ∀ T, min (mult t T) r = min (mult u T) r := by
  classical
  refine ⟨fun h T => (clip_iff _ _ _).1 fun j hj => ?_, fun h φ hφ => ?_⟩
  · simpa [sat_atLeast] using h (atLeast T j) ((rank_atLeast T j).trans_le hj)
  · have symm {X Y : Type} [Fintype X] [Fintype Y] {t : X → Finset F} {u : Y → Finset F} {k n xs ys}
        (h : Alike t u k n xs ys) : Alike u t k n ys xs :=
      ⟨fun i => (h.1 i).symm, fun i j => (h.2.1 i j).symm, fun T => (h.2.2 T).symm⟩
    exact realize_iff_of_backForth t u (e := True) (Alike t u) (·.1) (fun _ _ _ _ _ h => h.2.1) (·.forth)
      (fun h y => (symm h).forth y |>.imp fun _ => symm) φ (.inr trivial) hφ
      ⟨fun i => i.elim0, fun i => i.elim0, by simpa [rest, mult] using h⟩

theorem eqFree_agree_iff (t : X → Finset F) (u : Y → Finset F) :
    (∀ φ : (unary F).Sentence, EqFree φ → (Sat t φ ↔ Sat u φ)) ↔ supp t = supp u := by
  refine ⟨fun h => ?_, fun h φ hφ => ?_⟩
  · ext T
    have key {Z : Type} [Fintype Z] (v : Z → Finset F) : T ∈ supp v ↔ Sat v (atLeast T 1) := by
      rw [sat_atLeast, mem_supp, mult, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
      simp [Finset.Nonempty]
    rw [key, key, h _ (eqFree_atLeast_one T)]
  · have mem {Z : Type} [Fintype Z] (v : Z → Finset F) (z : Z) : v z ∈ supp v := mem_supp.2 ⟨z, rfl⟩
    refine realize_iff_of_backForth t u (e := False) (fun _ _ xs ys => ∀ i, t (xs i) = u (ys i)) (fun h => h)
      False.elim (fun h' x => ?_) (fun h' y => ?_) φ (.inl hφ) le_rfl fun i => i.elim0
    · obtain ⟨y, hy⟩ := mem_supp.1 (h ▸ mem t x)
      exact ⟨y, Fin.lastCases (by simpa using hy.symm) (by simpa using h')⟩
    · obtain ⟨x, hx⟩ := mem_supp.1 (h ▸ mem u y)
      exact ⟨x, Fin.lastCases (by simpa using hx) (by simpa using h')⟩

end Cascade.Language.PatternSummaries.FirstOrderAgreement
