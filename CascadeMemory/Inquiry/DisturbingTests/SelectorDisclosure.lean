import CascadeMemory.Inquiry.DisturbingTests.PerformedTests
import CascadeMemory.Inquiry.DisturbingTests.FirstTests

/-!
# A selector that is disclosed after the first move

A question is asked of states of which a feature `σ` is unknown, narrowed by a report to the values in `S`, and
disclosed only after a first move, which has to be taken from a class `C` of strategies. The question can then be
settled for certain iff one move in `C` leaves it settleable for each value in `S` (`exists_continuation_iff`).
To perform no test leaves settleable whatever any move does (`stop_mem_winning`), so if `C` contains it, this holds iff
there is a move in `C` for each value. If no test alters a
reading, any move serves each value that some strategy serves (`mem_winning_of_read_effect`), and the two agree for
every nonempty `C`. Tests that destroy can keep them apart (`Triple.mem_winning_iff`). A test that itself reads the
selector settles the bit iff what it spends leaves an option for each value (`Spending.adaptive_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y A : Type}

/-- The pairs of `D` whose states both have the value `a` of the selector `σ`. -/
def cell (D : Pairs X) (σ : X → A) (a : A) : Pairs X := fun x x' => D x x' ∧ σ x = a ∧ σ x' = a

namespace Model
variable (M : Model X E Y)

/-- The state in which the strategy `t` leaves `x`. -/
def leaves (t : Tree E Y) (x : X) : X := M.final (M.asks t x) x

/-- What is still to be told apart after the move `m` with readings `s`. -/
def afterMove (D : Pairs X) (m : Tree E Y) (s : List Y) : Pairs X := fun u v =>
  ∃ x x', D x x' ∧ M.run m x = s ∧ M.run m x' = s ∧ M.leaves m x = u ∧ M.leaves m x' = v

/-- The moves after which, whatever they read, some strategy settles `D` among the states with selector value `a`. -/
def winning (D : Pairs X) (σ : X → A) (a : A) : Set (Tree E Y) :=
  {m | ∀ s, M.adaptive (M.afterMove (cell D σ a) m s)}

theorem exists_continuation_iff {D : Pairs X} {σ : X → A} {S : Set A} {C : Set (Tree E Y)} :
    (∃ m ∈ C, ∃ k : A → List Y → Tree E Y, separates (fun x x' => D x x' ∧ σ x ∈ S ∧ σ x' ∈ S)
      fun x => (σ x, M.run m x, M.run (k (σ x) (M.run m x)) (M.leaves m x))) ↔
      (C ∩ ⋂ a ∈ S, M.winning D σ a).Nonempty := by
  refine exists_congr fun m => and_congr_right fun _ => ?_
  classical
  simp only [Set.mem_iInter, winning, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩ a ha s
    refine ⟨k a s, ?_⟩
    rintro _ _ ⟨x, x', ⟨hd, rfl, hσ⟩, rfl, hs, rfl, rfl⟩ he
    exact hk x x' ⟨hd, ha, hσ ▸ ha⟩ (by simp only [hσ, hs, he])
  · intro h
    have : Nonempty (Tree E Y) := ⟨.done ()⟩
    choose! k hk using h
    refine ⟨k, fun x x' ⟨hd, ha, _⟩ he => ?_⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨h₁, h₂, h₃⟩ := he
    rw [← h₁, ← h₂] at h₃
    exact hk _ ha _ _ _ ⟨x, x', ⟨hd, rfl, h₁.symm⟩, rfl, h₂.symm, rfl, rfl⟩ h₃

theorem adaptive_of_afterMove {D : Pairs X} {m : Tree E Y} (h : ∀ s, M.adaptive (M.afterMove D m s)) :
    M.adaptive D := by
  induction m generalizing D with
  | done =>
    obtain ⟨t, ht⟩ := h []
    exact ⟨t, fun x x' hd => ht x x' ⟨x, x', hd, rfl, rfl, rfl, rfl⟩⟩
  | ask e k ih =>
    have : ∀ y, M.adaptive (M.branch D e y) := fun y => ih y fun s => by
      obtain ⟨t, ht⟩ := h (y :: s)
      refine ⟨t, ?_⟩
      rintro _ _ ⟨_, _, ⟨x, x', hd, rfl, h₂, rfl, rfl⟩, h₃, h₄, rfl, rfl⟩
      exact ht _ _ ⟨x, x', hd, by simp [run, h₃], by simp [run, h₂, h₄], by simp [leaves, asks, final],
        by simp [leaves, asks, final, h₂]⟩
    choose t ht using this
    exact ⟨.ask e t, (M.ask_iff _ _ _).2 ht⟩

theorem stop_mem_winning {D : Pairs X} {σ : X → A} {a : A} {m : Tree E Y} (h : m ∈ M.winning D σ a) :
    .done () ∈ M.winning D σ a := by
  obtain ⟨t, ht⟩ := M.adaptive_of_afterMove h
  refine fun s => ⟨t, ?_⟩
  rintro _ _ ⟨x, x', hd, -, -, rfl, rfl⟩
  exact ht x x' hd

theorem mem_winning_of_read_effect (h : ∀ e e' x, M.read e' (M.effect e x) = M.read e' x) {D : Pairs X} {σ : X → A}
    {a : A} (ha : M.adaptive (cell D σ a)) (m : Tree E Y) : m ∈ M.winning D σ a := by
  have h₁ : ∀ (t : Tree E Y) e x, M.run t (M.effect e x) = M.run t x := by
    intro t
    induction t with
    | done => exact fun _ _ => rfl
    | ask e' k ih => intro e x; simp only [run, h, ih]
  have h₂ : ∀ (t : Tree E Y) p x, M.run t (M.final p x) = M.run t x := by
    intro t p
    induction p with
    | nil => exact fun _ => rfl
    | cons e p ih => exact fun x => (ih _).trans (h₁ t e x)
  obtain ⟨t, ht⟩ := ha
  refine fun s => ⟨t, ?_⟩
  rintro _ _ ⟨x, x', hd, -, -, rfl, rfl⟩ he
  exact ht x x' hd (by rwa [leaves, leaves, h₂, h₂] at he)

end Model

/-! ## Committed to a destructive test

On the triple of destructive tests, with the question `w` (`b` if `a`, else `c`) and the selector `a`, the winning
moves that begin with a destructive test are those beginning with `B` if `a`, and those beginning with `C` if not. So,
committed to a destructive test, or to `k ≥ 1` tests of which the first is destructive, there is a move for each value
and none for both. -/

theorem Triple.mem_winning_iff {e : DestructiveSettling.Test} (he : e ≠ .A)
    (k : Bool → Tree DestructiveSettling.Test Bool) (a : Bool) :
    .ask e k ∈ Triple.model.winning (disagreements (fun _ => True) DestructiveSettling.w) (·.1) a ↔
      e = if a then .B else .C := by
  constructor
  · intro h
    by_contra hn
    have key : ∀ x x' : DestructiveSettling.X, x.1 = a → x'.1 = a →
        DestructiveSettling.w x ≠ DestructiveSettling.w x' →
        Triple.model.read e x = Triple.model.read e x' →
        Triple.model.effect e x = Triple.model.effect e x' → False := by
      intro x x' h₁ h₂ hw hr hf
      obtain ⟨t, ht⟩ := h (Triple.model.run (.ask e k) x)
      have hl : Triple.model.leaves (.ask e k) x = Triple.model.leaves (.ask e k) x' := by
        simp only [Model.leaves, Model.asks, Model.final_cons, hr, hf]
      exact ht _ _ ⟨x, x', ⟨⟨trivial, trivial, hw⟩, h₁, h₂⟩, rfl, (Triple.model.run_ask_eq_of_twins hr hf k).symm, rfl,
        rfl⟩ (by rw [hl])
    cases e <;> cases a <;> simp at he hn
    · exact key (false, false, false) (false, false, true) rfl rfl (by decide) rfl rfl
    · exact key (true, false, false) (true, true, false) rfl rfl (by decide) rfl rfl
  · rintro rfl s
    refine ⟨.done (), ?_⟩
    rintro _ _ ⟨⟨a₁, b, c⟩, ⟨a₂, b', c'⟩, ⟨⟨-, -, hw⟩, h₁, h₂⟩, h₃, h₄, -, -⟩ -
    obtain rfl : a₁ = a := h₁
    obtain rfl : a₂ = a₁ := h₂
    have hr := (List.cons.inj (h₃.trans h₄.symm)).1
    cases a₂ <;> exact hw hr

/-! ## Selecting readings that spend some options

A state is (mode, bit, whole). `none` reads the mode, after which only the assays in `S` still work. The assay
`some j` reads the bit unless the mode is `j`, and clears it. The bit can be settled iff for each mode `S` contains the
assay of another mode. -/

namespace Spending

/-- The reading `none` spends the assays outside `S`. -/
def model {I : Type} [DecidableEq I] (S : Set I) [DecidablePred (· ∈ S)] :
    Model (I × Bool × Bool) (Option I) (I ⊕ Bool) where
  read
    | none, x => .inl x.1
    | some j, x => .inr (x.1 != j && x.2.1 && (x.2.2 || decide (j ∈ S)))
  effect
    | none, x => (x.1, x.2.1, false)
    | some _, x => (x.1, false, x.2.2)

theorem adaptive_iff {I : Type} [DecidableEq I] (S : Set I) [DecidablePred (· ∈ S)] :
    (model S).adaptive (disagreements (·.2.2 = true) (·.2.1)) ↔ ∀ i, ∃ j ∈ S, j ≠ i := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨i, hi⟩ := hn
    refine ((model S).no_adaptive_iff _).2 ⟨fun D => (∀ i, D (i, true, true) (i, false, true)) ∨
      D (i, true, false) (i, false, false) ∨ ∃ x, D x x, ?_, .inl fun i => ⟨rfl, rfl, by simp⟩⟩ h
    rintro D (hD | hD | ⟨x, hx⟩)
    · refine ⟨⟨_, _, hD i⟩, fun e => ?_⟩
      cases e with
      | none => exact ⟨.inl i, .inr (.inl ⟨_, _, hD i, rfl, rfl, rfl, rfl⟩)⟩
      | some j => exact ⟨.inr false, .inr (.inr ⟨_, _, _, hD j, by simp [model], by simp [model], rfl, rfl⟩)⟩
    · refine ⟨⟨_, _, hD⟩, fun e => ?_⟩
      cases e with
      | none => exact ⟨.inl i, .inr (.inl ⟨_, _, hD, rfl, rfl, rfl, rfl⟩)⟩
      | some j =>
        refine ⟨.inr false, .inr (.inr ⟨_, _, _, hD, ?_, by simp [model], rfl, rfl⟩)⟩
        by_cases hj : j ∈ S <;> simp [model, hj]
        exact (hi j hj).symm
    · exact ⟨⟨x, x, hx⟩, fun e => ⟨_, .inr (.inr ⟨_, x, x, hx, rfl, rfl, rfl, rfl⟩)⟩⟩
  · intro h
    choose j hj using h
    refine ⟨.ask none (Sum.elim (fun i => preset [some (j i)]) fun _ => .done ()), ?_⟩
    rintro ⟨i, b, w⟩ ⟨i', b', w'⟩ ⟨rfl, rfl, hb⟩ he
    obtain ⟨h₁, h₂⟩ := List.cons.inj he
    obtain rfl : i = i' := Sum.inl_injective h₁
    have hi : (i != j i) = true := by simpa using (hj i).2.symm
    exact hb (by simpa [model, Model.run, preset, hj i, hi] using h₂)

end Spending
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
