import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement
import Mathlib.Data.Set.Finite.Powerset

/-!
# Positive modal formulas of bounded depth and directed rounds

States of two labelled transition systems carry literals from `Λ`.  In `k` directed rounds (`Rounds`) literals pass from
the first state to the second and every step on either side has a partner on the other.  Directed rounds carry the
formulas built from literals by `∧`, `∨`, `◇` and `□` whose modal depth is at most `k` (`Rounds.holds`).  For finitely
many literals and labels they are exactly what these formulas carry (`carries_iff_rounds`), there are finitely many such
formulas up to equivalence in all systems (`exists_finite_representatives`), and a set of states is defined by one of
them iff directed rounds do not leave it (`definable_iff`).  For any sets of literals and of labels, all formulas over
them are carried iff every number of rounds is possible over every finite part of the two sets (`carries_all_iff`).
If each state has finitely many steps with a given label, carrying the formulas of depth at most `k` over any literals
and labels, finitely many or not, gives `k` directed rounds (`rounds_of_carries`). Finitely many literals are needed
for a fixed number of rounds (`Limits.carried_without_round`).

Negation is a matter of the literals: with a complement for each literal, formulas are closed under negation
(`holds_dual`), and rounds go both ways (`Rounds.symm`).  Literals for truth and for falsity that need not be
complementary give partially defined valuations.

A relation that keeps literals and has partners for all steps gives every number of rounds (`IsDirected.rounds`).  If
the steps from each state with a given label are finitely many, the formulas are carried only by such relations
(`isDirected_carries`).  With a complement for each literal, two states of such a system satisfy the same formulas iff
they are bisimilar relative to having the same literals (`bisimilar_iff_holds_iff`).

Without literals `Cascade.Dynamics.Bisimulation.PositiveModal.bisimilar_iff_holds_iff` is the theorem of Hennessy and
Milner, *Algebraic laws for nondeterminism and concurrency* (1985), as reported by Kupke and Rot, *Expressive logics for
coinductive predicates* (SRC-0330, arXiv 2006.12465v4, p. 1).  They also give the form for coalgebras of a functor on
sets (Proposition 3.8, p. 17), where instead of finitely many steps the one-step semantics of the logic is assumed
injective.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Bisimulation.PositiveModal

universe u v w z

/-- Formulas over the literals `Λ` and the labels `A`: `dia a φ` holds where some `a`-step leads to `φ`, and `box a φ`
where every `a`-step does. -/
inductive Formula (Λ : Type*) (A : Type*)
  | lit (l : Λ)
  | tt
  | ff
  | and (φ ψ : Formula Λ A)
  | or (φ ψ : Formula Λ A)
  | dia (a : A) (φ : Formula Λ A)
  | box (a : A) (φ : Formula Λ A)

variable {Λ : Type w} {A : Type z} {S : Type u} {S' : Type v}

namespace Formula

/-- The depth of nested modalities. -/
def depth : Formula Λ A → ℕ
  | lit _ | tt | ff => 0
  | and φ ψ | or φ ψ => max φ.depth ψ.depth
  | dia _ φ | box _ φ => φ.depth + 1

/-- The literals of the formula lie in `F` and its labels in `B`. -/
def Over (F : Set Λ) (B : Set A) : Formula Λ A → Prop
  | lit l => l ∈ F
  | tt | ff => True
  | and φ ψ | or φ ψ => φ.Over F B ∧ ψ.Over F B
  | dia a φ | box a φ => a ∈ B ∧ φ.Over F B

/-- Truth at a state, where `v l` is the set of states with the literal `l`. -/
def Holds (T : LTS S A) (v : Λ → Set S) : Formula Λ A → S → Prop
  | lit l, s => s ∈ v l
  | tt, _ => True
  | ff, _ => False
  | and φ ψ, s => φ.Holds T v s ∧ ψ.Holds T v s
  | or φ ψ, s => φ.Holds T v s ∨ ψ.Holds T v s
  | dia a φ, s => ∃ t, T.step a s t ∧ φ.Holds T v t
  | box a φ, s => ∀ t, T.step a s t → φ.Holds T v t

/-- Exchange `∧` with `∨` and `◇` with `□`, and replace each literal by its complement. -/
def dual (c : Λ → Λ) : Formula Λ A → Formula Λ A
  | lit l => lit (c l)
  | tt => ff
  | ff => tt
  | and φ ψ => or (φ.dual c) (ψ.dual c)
  | or φ ψ => and (φ.dual c) (ψ.dual c)
  | dia a φ => box a (φ.dual c)
  | box a φ => dia a (φ.dual c)

theorem holds_dual {T : LTS S A} {v : Λ → Set S} {c : Λ → Λ} (hc : ∀ l, v (c l) = (v l)ᶜ) (φ : Formula Λ A) (s : S) :
    (φ.dual c).Holds T v s ↔ ¬ φ.Holds T v s := by
  induction φ generalizing s <;> simp_all [dual, Holds, imp_iff_not_or]

theorem depth_dual (c : Λ → Λ) (φ : Formula Λ A) : (φ.dual c).depth = φ.depth := by
  induction φ <;> simp_all [dual, depth]

theorem Over.mono {F F' : Set Λ} {B B' : Set A} (hF : F ⊆ F') (hB : B ⊆ B') {φ : Formula Λ A} (h : φ.Over F B) :
    φ.Over F' B' := by
  induction φ with
  | lit l => exact hF h
  | tt | ff => trivial
  | and φ ψ ih ih' | or φ ψ ih ih' => exact ⟨ih h.1, ih' h.2⟩
  | dia a φ ih | box a φ ih => exact ⟨hB h.1, ih h.2⟩

theorem over_univ (φ : Formula Λ A) : φ.Over Set.univ Set.univ := by
  induction φ <;> simp_all [Over]

theorem exists_finite_over {F₀ : Set Λ} {B₀ : Set A} {φ : Formula Λ A} (h : φ.Over F₀ B₀) :
    ∃ F ⊆ F₀, ∃ B ⊆ B₀, F.Finite ∧ B.Finite ∧ φ.Over F B := by
  induction φ with
  | lit l =>
    exact ⟨{l}, Set.singleton_subset_iff.2 h, ∅, Set.empty_subset _, Set.finite_singleton l, Set.finite_empty, rfl⟩
  | tt | ff =>
    exact ⟨∅, Set.empty_subset _, ∅, Set.empty_subset _, Set.finite_empty, Set.finite_empty, trivial⟩
  | and φ ψ ih ih' | or φ ψ ih ih' =>
    obtain ⟨F, hF₀, B, hB₀, hF, hB, h₁⟩ := ih h.1
    obtain ⟨F', hF₀', B', hB₀', hF', hB', h₂⟩ := ih' h.2
    exact ⟨F ∪ F', Set.union_subset hF₀ hF₀', B ∪ B', Set.union_subset hB₀ hB₀', hF.union hF', hB.union hB',
      h₁.mono Set.subset_union_left Set.subset_union_left, h₂.mono Set.subset_union_right Set.subset_union_right⟩
  | dia a φ ih | box a φ ih =>
    obtain ⟨F, hF₀, B, hB₀, hF, hB, h'⟩ := ih h.2
    exact ⟨F, hF₀, insert a B, Set.insert_subset h.1 hB₀, hF, hB.insert a, .inl rfl,
      h'.mono subset_rfl (Set.subset_insert a B)⟩

/-- The conjunction of the formulas `f x` for `x` in a finite type. -/
noncomputable def all {α : Type*} [Finite α] (f : α → Formula Λ A) : Formula Λ A :=
  ((@Finset.univ α (Fintype.ofFinite α)).toList.map f).foldr and tt

/-- The disjunction of the formulas `f x` for `x` in a finite type. -/
noncomputable def any {α : Type*} [Finite α] (f : α → Formula Λ A) : Formula Λ A :=
  ((@Finset.univ α (Fintype.ofFinite α)).toList.map f).foldr or ff

section Finite
variable {α : Type*} [Finite α] {f : α → Formula Λ A} {T : LTS S A} {v : Λ → Set S} {F : Set Λ} {B : Set A}

theorem holds_all {s : S} : (all f).Holds T v s ↔ ∀ x, (f x).Holds T v s := by
  have (l : List α) : ((l.map f).foldr and tt).Holds T v s ↔ ∀ x ∈ l, (f x).Holds T v s := by
    induction l <;> simp_all [Holds]
  simp [all, this]

theorem holds_any {s : S} : (any f).Holds T v s ↔ ∃ x, (f x).Holds T v s := by
  have (l : List α) : ((l.map f).foldr or ff).Holds T v s ↔ ∃ x ∈ l, (f x).Holds T v s := by
    induction l <;> simp_all [Holds]
  simp [any, this]

theorem over_all (h : ∀ x, (f x).Over F B) : (all f).Over F B := by
  have (l : List α) : ((l.map f).foldr and tt).Over F B := by induction l <;> simp_all [Over]
  exact this _

theorem over_any (h : ∀ x, (f x).Over F B) : (any f).Over F B := by
  have (l : List α) : ((l.map f).foldr or ff).Over F B := by induction l <;> simp_all [Over]
  exact this _

theorem depth_all {k : ℕ} (h : ∀ x, (f x).depth ≤ k) : (all f).depth ≤ k := by
  have (l : List α) : ((l.map f).foldr and tt).depth ≤ k := by induction l <;> simp_all [depth]
  exact this _

theorem depth_any {k : ℕ} (h : ∀ x, (f x).depth ≤ k) : (any f).depth ≤ k := by
  have (l : List α) : ((l.map f).foldr or ff).depth ≤ k := by induction l <;> simp_all [depth]
  exact this _

end Finite

end Formula

open Formula

section Rounds

variable (F : Set Λ) (B : Set A) (T : LTS S A) (v : Λ → Set S) (T' : LTS S' A) (v' : Λ → Set S')

/-- `k` directed rounds from a state of `T` to a state of `T'`: the literals in `F` pass forward, and if rounds remain,
each step with a label in `B`, on either side, has a partner from which the remaining rounds go on. -/
def Rounds : ℕ → S → S' → Prop
  | 0, s, s' => ∀ l ∈ F, s ∈ v l → s' ∈ v' l
  | k + 1, s, s' => (∀ l ∈ F, s ∈ v l → s' ∈ v' l) ∧ ∀ a ∈ B,
      (∀ t, T.step a s t → ∃ t', T'.step a s' t' ∧ Rounds k t t') ∧
      ∀ t', T'.step a s' t' → ∃ t, T.step a s t ∧ Rounds k t t'

/-- `Z` keeps all literals, and steps from related states have related partners on either side. -/
def IsDirected (Z : S → S' → Prop) : Prop :=
  ∀ s s', Z s s' → (∀ l, s ∈ v l → s' ∈ v' l) ∧ ∀ a,
    (∀ t, T.step a s t → ∃ t', T'.step a s' t' ∧ Z t t') ∧ ∀ t', T'.step a s' t' → ∃ t, T.step a s t ∧ Z t t'

end Rounds

variable {F : Set Λ} {B : Set A} {T : LTS S A} {v : Λ → Set S} {T' : LTS S' A} {v' : Λ → Set S'} {k : ℕ}
  {s : S} {s' : S'}

theorem Rounds.lits (h : Rounds F B T v T' v' k s s') : ∀ l ∈ F, s ∈ v l → s' ∈ v' l := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem Rounds.holds {φ : Formula Λ A} (hφ : φ.Over F B) (hk : φ.depth ≤ k) (h : Rounds F B T v T' v' k s s') :
    φ.Holds T v s → φ.Holds T' v' s' := by
  induction φ generalizing k s s' with
  | lit l => exact h.lits l hφ
  | tt | ff => exact id
  | and φ ψ ih ih' => exact And.imp (ih hφ.1 (le_of_max_le_left hk) h) (ih' hφ.2 (le_of_max_le_right hk) h)
  | or φ ψ ih ih' => exact Or.imp (ih hφ.1 (le_of_max_le_left hk) h) (ih' hφ.2 (le_of_max_le_right hk) h)
  | dia a φ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hk)
    rintro ⟨t, ht, hs⟩
    obtain ⟨t', ht', h'⟩ := (h.2 a hφ.1).1 t ht
    exact ⟨t', ht', ih hφ.2 (Nat.le_of_succ_le_succ hk) h' hs⟩
  | box a φ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hk)
    intro hs t' ht'
    obtain ⟨t, ht, h'⟩ := (h.2 a hφ.1).2 t' ht'
    exact ih hφ.2 (Nat.le_of_succ_le_succ hk) h' (hs t ht)

theorem Rounds.symm {c : Λ → Λ} (hc : ∀ l, v (c l) = (v l)ᶜ) (hc' : ∀ l, v' (c l) = (v' l)ᶜ) (hF : ∀ l ∈ F, c l ∈ F)
    (h : Rounds F B T v T' v' k s s') : Rounds F B T' v' T v k s' s := by
  have lits {s s'} (h : ∀ l ∈ F, s ∈ v l → s' ∈ v' l) : ∀ l ∈ F, s' ∈ v' l → s ∈ v l := fun l hl hs =>
    by_contra fun hn => (hc' l ▸ h _ (hF l hl) (hc l ▸ hn) : s' ∈ (v' l)ᶜ) hs
  induction k generalizing s s' with
  | zero => exact lits h
  | succ k ih =>
    exact ⟨lits h.1, fun a ha => ⟨fun t' ht' => ((h.2 a ha).2 t' ht').imp fun _ => And.imp_right ih,
      fun t ht => ((h.2 a ha).1 t ht).imp fun _ => And.imp_right ih⟩⟩

theorem IsDirected.rounds {Z : S → S' → Prop} (hZ : IsDirected T v T' v' Z) (h : Z s s') (k : ℕ) :
    Rounds F B T v T' v' k s s' := by
  induction k generalizing s s' with
  | zero => exact fun l _ => (hZ s s' h).1 l
  | succ k ih =>
    exact ⟨fun l _ => (hZ s s' h).1 l, fun a _ =>
      ⟨fun t ht => (((hZ s s' h).2 a).1 t ht).imp fun _ => And.imp_right ih,
        fun t' ht' => (((hZ s s' h).2 a).2 t' ht').imp fun _ => And.imp_right ih⟩⟩

theorem isDirected_carries (hT : ImageFinite T) (hT' : ImageFinite T') :
    IsDirected T v T' v' fun s s' => ∀ φ : Formula Λ A, φ.Holds T v s → φ.Holds T' v' s' := by
  intro s s' h
  refine ⟨fun l => h (lit l), fun a => ⟨fun t ht => ?_, fun t' ht' => ?_⟩⟩
  · by_contra! hn
    have := (hT' a s').to_subtype
    choose φ h1 h2 using fun x : {x | T'.step a s' x} => hn x x.2
    obtain ⟨t', ht', hs⟩ := h (dia a (all φ)) ⟨t, ht, holds_all.2 h1⟩
    exact h2 ⟨t', ht'⟩ (holds_all.1 hs ⟨t', ht'⟩)
  · by_contra! hn
    have := (hT a s).to_subtype
    choose φ h1 h2 using fun x : {x | T.step a s x} => hn x x.2
    obtain ⟨x, hx⟩ := holds_any.1 (h (box a (any φ)) (fun t ht => holds_any.2 ⟨⟨t, ht⟩, h1 ⟨t, ht⟩⟩) t' ht')
    exact h2 x hx

theorem bisimilar_iff_holds_iff (hT : ImageFinite T) {c : Λ → Λ} (hc : ∀ l, v (c l) = (v l)ᶜ) {x y : S} :
    Bisimilar T (Setoid.ker fun s => {l | s ∈ v l}) x y ↔ ∀ φ : Formula Λ A, φ.Holds T v x ↔ φ.Holds T v y := by
  have iff_of_imp {s s'} (h : ∀ φ : Formula Λ A, φ.Holds T v s → φ.Holds T v s') (φ : Formula Λ A) :
      φ.Holds T v s ↔ φ.Holds T v s' :=
    ⟨h φ, fun h' => by_contra fun hn => (holds_dual hc φ s').1 (h _ ((holds_dual hc φ s).2 hn)) h'⟩
  constructor
  · rintro ⟨R, ⟨hR, hp⟩, h⟩
    have hd : IsDirected T v T v R := fun s s' hs => ⟨fun l => (Set.ext_iff.1 (hp s s' hs) l).1, hR s s' hs⟩
    exact iff_of_imp fun φ => (hd.rounds h φ.depth).holds (over_univ φ) le_rfl
  · intro h
    have hd := isDirected_carries (v := v) (v' := v) hT hT
    exact ⟨_, ⟨fun s s' hs => (hd s s' hs).2, fun s s' hs => Set.ext fun l => iff_of_imp hs (lit l)⟩, fun φ => (h φ).1⟩

/-! ## Types of bounded depth -/

/-- What `k` rounds read of a state: its literals in `F` and, if rounds remain, for each label in `B` what the remaining
rounds read of the states one step away. -/
def Ty (F : Set Λ) (B : Set A) : ℕ → Type (max w z)
  | 0 => Set F × (B → PUnit.{z + 1})
  | k + 1 => Set F × (B → Set (Ty F B k))

instance [Finite F] [Finite B] (k : ℕ) : Finite (Ty F B k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite (Set F × (B → PUnit)))
  | succ k ih => exact inferInstanceAs (Finite (Set F × (B → Set (Ty F B k))))

variable (F B T v) in
/-- The type of a state. -/
def ty : ∀ k, S → Ty F B k
  | 0, s => ({l : F | s ∈ v l}, fun _ => ⟨⟩)
  | k + 1, s => ({l : F | s ∈ v l}, fun a : B => {τ | ∃ t, T.step a s t ∧ ty k t = τ})

/-- The formula that holds exactly where `k` rounds lead from states of the given type. -/
noncomputable def char [Finite F] [Finite B] : ∀ k, Ty F B k → Formula Λ A
  | 0, τ => all fun l : τ.1 => lit l.1.1
  | k + 1, τ => and (all fun l : τ.1 => lit l.1.1) (all fun a : B =>
      and (all fun σ : τ.2 a => dia a (char k σ.1)) (box a (any fun σ : τ.2 a => char k σ.1)))

section Finite
variable [Finite F] [Finite B]

theorem over_char : ∀ (k : ℕ) (τ : Ty F B k), (char k τ).Over F B
  | 0, _ => over_all fun l => l.1.2
  | k + 1, _ => ⟨over_all fun l => l.1.2, over_all fun a =>
      ⟨over_all fun σ => ⟨a.2, over_char k σ.1⟩, a.2, over_any fun σ => over_char k σ.1⟩⟩

theorem depth_char : ∀ (k : ℕ) (τ : Ty F B k), (char k τ).depth ≤ k
  | 0, _ => depth_all fun _ => le_rfl
  | k + 1, _ => max_le (depth_all fun _ => Nat.zero_le _) (depth_all fun _ =>
      max_le (depth_all fun σ => Nat.succ_le_succ (depth_char k σ.1))
        (Nat.succ_le_succ (depth_any fun σ => depth_char k σ.1)))

theorem holds_char_iff : (char k (ty F B T v k s)).Holds T' v' s' ↔ Rounds F B T v T' v' k s s' := by
  induction k generalizing s s' with
  | zero =>
    simp only [char, holds_all, Rounds, Holds]
    exact ⟨fun h l hl hs => h ⟨⟨l, hl⟩, hs⟩, fun h l => h _ l.1.2 l.2⟩
  | succ k ih =>
    simp only [char, holds_all, holds_any, Rounds, Holds]
    refine and_congr ⟨fun h l hl hs => h ⟨⟨l, hl⟩, hs⟩, fun h l => h _ l.1.2 l.2⟩ (Subtype.forall.trans ?_)
    refine forall₂_congr fun a ha => and_congr ⟨fun h t ht => ?_, ?_⟩ (forall₂_congr fun t' ht' => ⟨?_, ?_⟩)
    · exact (h ⟨_, t, ht, rfl⟩).imp fun _ => And.imp_right ih.1
    · rintro h ⟨_, t, ht, rfl⟩
      exact (h t ht).imp fun _ => And.imp_right ih.2
    · rintro ⟨⟨_, t, ht, rfl⟩, h⟩
      exact ⟨t, ht, ih.1 h⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨⟨_, t, ht, rfl⟩, ih.2 h⟩

omit [Finite F] [Finite B] in
theorem Rounds.refl (k : ℕ) (s : S) : Rounds F B T v T v k s s :=
  IsDirected.rounds (Z := Eq) (by rintro s _ rfl; simp) rfl k

theorem carries_iff_rounds :
    (∀ φ : Formula Λ A, φ.Over F B → φ.depth ≤ k → φ.Holds T v s → φ.Holds T' v' s') ↔ Rounds F B T v T' v' k s s' :=
  ⟨fun h => holds_char_iff.1 (h _ (over_char k _) (depth_char k _) (holds_char_iff.2 (.refl k s))),
    fun h _ hφ hk => h.holds hφ hk⟩

theorem exists_finite_representatives (F : Set Λ) (B : Set A) [Finite F] [Finite B] (k : ℕ) :
    ∃ C : Set (Formula Λ A), C.Finite ∧ (∀ ψ ∈ C, ψ.Over F B ∧ ψ.depth ≤ k) ∧
      ∀ φ : Formula Λ A, φ.Over F B → φ.depth ≤ k → ∃ ψ ∈ C, ∀ (S : Type u) (T : LTS S A) (v : Λ → Set S) (s : S),
        φ.Holds T v s ↔ ψ.Holds T v s := by
  refine ⟨Set.range fun X : Set (Ty F B k) => any fun τ : X => char k τ.1, Set.finite_range _, ?_, fun φ hφ hk =>
    ⟨_, ⟨{τ | ∃ (S : Type u) (T : LTS S A) (v : Λ → Set S) (s : S), ty F B T v k s = τ ∧ φ.Holds T v s}, rfl⟩, ?_⟩⟩
  · rintro _ ⟨X, rfl⟩
    exact ⟨over_any fun τ => over_char k τ.1, depth_any fun τ => depth_char k τ.1⟩
  · intro S T v s
    rw [holds_any]
    refine ⟨fun h => ⟨⟨_, S, T, v, s, rfl, h⟩, holds_char_iff.2 (.refl k s)⟩, ?_⟩
    rintro ⟨⟨_, S₀, T₀, v₀, s₀, rfl, h₀⟩, h⟩
    exact (holds_char_iff.1 h).holds hφ hk h₀

theorem definable_iff {D X : Set S} :
    (∃ φ : Formula Λ A, φ.Over F B ∧ φ.depth ≤ k ∧ ∀ s ∈ D, φ.Holds T v s ↔ s ∈ X) ↔
      ∀ s ∈ D, s ∈ X → ∀ t ∈ D, Rounds F B T v T v k s t → t ∈ X := by
  constructor
  · rintro ⟨φ, hφ, hk, h⟩ s hs hX t ht hr
    exact (h t ht).1 (hr.holds hφ hk ((h s hs).2 hX))
  · intro h
    refine ⟨any fun τ : ty F B T v k '' (D ∩ X) => char k τ.1, over_any fun τ => over_char k τ.1,
      depth_any fun τ => depth_char k τ.1, fun t ht => holds_any.trans ⟨?_, fun hX => ?_⟩⟩
    · rintro ⟨⟨_, s, ⟨hs, hX⟩, rfl⟩, h'⟩
      exact h s hs hX t ht (holds_char_iff.1 h')
    · exact ⟨⟨_, t, ⟨ht, hX⟩, rfl⟩, holds_char_iff.2 (.refl k t)⟩

end Finite

theorem carries_all_iff {F₀ : Set Λ} {B₀ : Set A} :
    (∀ φ : Formula Λ A, φ.Over F₀ B₀ → φ.Holds T v s → φ.Holds T' v' s') ↔
      ∀ F ⊆ F₀, ∀ B ⊆ B₀, F.Finite → B.Finite → ∀ k, Rounds F B T v T' v' k s s' := by
  refine ⟨fun h F hF₀ B hB₀ hF hB k => ?_, fun h φ hφ => ?_⟩
  · have := hF.to_subtype
    have := hB.to_subtype
    exact carries_iff_rounds.1 fun φ hφ _ => h φ (hφ.mono hF₀ hB₀)
  · obtain ⟨F, hF₀, B, hB₀, hF, hB, hφ⟩ := exists_finite_over hφ
    exact (h F hF₀ B hB₀ hF hB _).holds hφ le_rfl

theorem rounds_of_carries (hT : ImageFinite T) (hT' : ImageFinite T') : ∀ (k : ℕ) (s : S) (s' : S'),
    (∀ φ : Formula Λ A, φ.Over F B → φ.depth ≤ k → φ.Holds T v s → φ.Holds T' v' s') →
    Rounds F B T v T' v' k s s'
  | 0, s, s', h => fun l hl hs => h (.lit l) hl le_rfl hs
  | k+1, s, s', h => by
    refine ⟨fun l hl hs => h (.lit l) hl (Nat.zero_le _) hs, fun a ha => ⟨fun t ht => ?_, fun t' ht' => ?_⟩⟩
    · by_contra hn
      push Not at hn
      have := (hT' a s').to_subtype
      have sep : ∀ x : {x | T'.step a s' x}, ∃ φ : Formula Λ A,
          φ.Over F B ∧ φ.depth ≤ k ∧ φ.Holds T v t ∧ ¬ φ.Holds T' v' x := fun x => by
        by_contra hc
        push Not at hc
        exact hn x x.2 (rounds_of_carries hT hT' k t x hc)
      choose φ h1 h2 h3 h4 using sep
      obtain ⟨t', ht', hs⟩ := h (.dia a (.all φ)) ⟨ha, Formula.over_all h1⟩
        (Nat.succ_le_succ (Formula.depth_all h2)) ⟨t, ht, Formula.holds_all.2 h3⟩
      exact h4 ⟨t', ht'⟩ (Formula.holds_all.1 hs ⟨t', ht'⟩)
    · by_contra hn
      push Not at hn
      have := (hT a s).to_subtype
      have sep : ∀ x : {x | T.step a s x}, ∃ φ : Formula Λ A,
          φ.Over F B ∧ φ.depth ≤ k ∧ φ.Holds T v x ∧ ¬ φ.Holds T' v' t' := fun x => by
        by_contra hc
        push Not at hc
        exact hn x x.2 (rounds_of_carries hT hT' k x t' hc)
      choose φ h1 h2 h3 h4 using sep
      have := h (.box a (.any φ)) ⟨ha, Formula.over_any h1⟩
        (Nat.succ_le_succ (Formula.depth_any h2))
        (fun t ht => Formula.holds_any.2 ⟨⟨t, ht⟩, h3 ⟨t, ht⟩⟩) t' ht'
      obtain ⟨x, hx⟩ := Formula.holds_any.1 this
      exact h4 x hx

end Cascade.Dynamics.Bisimulation.PositiveModal
