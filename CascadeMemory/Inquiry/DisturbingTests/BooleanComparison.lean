import CascadeMemory.Inquiry.DisturbingTests.FirstTests

/-!
# Comparing first tests by two-valued targets

`e` dominates `f` iff every target settled after `f` is settled after `e` (`dominates_iff_settledAfter`). Two-valued
targets do not suffice for this comparison: every two-valued target can be settled after a first test and yet not every
target that is settled after another (`DestructiveSettling.FirstTestOrder.every_boolean_target_after_E`,
`not_discrete_after_E`).

They decide the comparison of `e` with every rival, on any instrument, iff each target of which every two-valued
coarsening is settled after `e` is itself settled after `e` (`boolean_decides_iff`). This holds if one
strategy beginning with `e` tells apart whatever any of them does (`settledAfter_of_finest`, `dominates_of_finest`).
Two-valued targets also decide if each strategy beginning with the rival tells apart only two parts
(`dominates_of_boolean`).

For rivals in the same instrument the condition of `boolean_decides_iff` suffices but is not necessary. A harmless first
test dominates every test of its instrument, so there the two comparisons coincide, though every two-valued target
may be settled after it and not every target (`Harmless.condition_not_necessary`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

variable {X E Y Z : Type} (M : Model X E Y) (F : X → Prop) (e : E)

/-- Some strategy beginning with `e` settles the target `g` on the family `F`. -/
def SettledAfter (g : X → Z) : Prop := ∃ k, separates (disagreements F g) (M.run (.ask e k))

theorem dominates_iff_settledAfter (f : E) :
    M.Dominates F e f ↔ ∀ (Z : Type) (g : X → Z), M.SettledAfter F f g → M.SettledAfter F e g := by
  constructor
  · rintro h Z g ⟨k, hk⟩
    obtain ⟨k', h'⟩ := h k
    exact ⟨k', fun x x' hd he => hk x x' hd (h' x x' hd.1 hd.2.1 he)⟩
  · intro h k
    obtain ⟨k', h'⟩ := h _ (M.run (.ask f k)) ⟨k, fun _ _ hd => hd.2.2⟩
    exact ⟨k', fun x x' hx hx' he => by_contra fun hn => h' x x' ⟨hx, hx', hn⟩ he⟩

theorem settledAfter_iff (g : X → Z) :
    M.SettledAfter F e g ↔ ∀ y, M.adaptive (M.branch (disagreements F g) e y) := by
  simp only [SettledAfter, M.ask_iff, adaptive]
  exact ⟨fun ⟨k, h⟩ y => ⟨k y, h y⟩, fun h => ⟨fun y => (h y).choose, fun y => (h y).choose_spec⟩⟩

variable {M F e}

theorem boolean_decides_iff :
    (∀ (E' Y' : Type) (M' : Model X E' Y') (f : E'),
      (∀ g : X → Bool, M'.SettledAfter F f g → M.SettledAfter F e g) →
        ∀ (Z : Type) (g : X → Z), M'.SettledAfter F f g → M.SettledAfter F e g) ↔
      ∀ (Z : Type) (g : X → Z), (∀ b : Z → Bool, M.SettledAfter F e (b ∘ g)) → M.SettledAfter F e g := by
  classical
  constructor
  · intro h Z g hb
    refine h Unit Z ⟨fun _ => g, fun _ => id⟩ () (fun g' ⟨k, hk⟩ => ?_) Z g
      ⟨fun _ => .done (), fun x x' hd he => hd.2.2 (List.cons.inj he).1⟩
    obtain ⟨k', hk'⟩ := hb fun z => decide (∃ x, F x ∧ g x = z ∧ g' x = true)
    refine ⟨k', fun x x' ⟨hx, hx', hn⟩ => hk' x x' ⟨hx, hx', fun he => hn ?_⟩⟩
    have key : ∀ u v, F u → F v → g u = g v → g' u = g' v := fun u v hu hv huv => by
      have (t : Tree Unit Z) : run ⟨fun _ => g, fun _ => id⟩ t u = run ⟨fun _ => g, fun _ => id⟩ t v := by
        induction t with
        | done => rfl
        | ask _ _ ih => simp [run, huv, ih]
      exact by_contra fun hne => hk u v ⟨hu, hv, hne⟩ (this _)
    have : ∀ u, F u → ((∃ x, F x ∧ g x = g u ∧ g' x = true) ↔ g' u = true) := fun u hu =>
      ⟨fun ⟨v, hv, h₁, h₂⟩ => key v u hv hu h₁ ▸ h₂, fun h => ⟨u, hu, rfl, h⟩⟩
    simpa [this x hx, this x' hx', ← Bool.eq_iff_iff] using he
  · rintro h E' Y' M' f hb Z g ⟨k, hk⟩
    refine h Z g fun b => ?_
    obtain ⟨k', hk'⟩ := hb (b ∘ g) ⟨k, fun x x' hd => hk x x' ⟨hd.1, hd.2.1, fun he => hd.2.2 (congrArg b he)⟩⟩
    exact ⟨k', hk'⟩

theorem settledAfter_of_finest {k₀ : Y → Tree E Y} (hk : ∀ k, M.Refines F (.ask e k₀) (.ask e k))
    {g : X → Z} (h : ∀ b : Z → Bool, M.SettledAfter F e (b ∘ g)) : M.SettledAfter F e g := by
  classical
  refine ⟨k₀, fun x x' ⟨hx, hx', hn⟩ he => ?_⟩
  obtain ⟨k, hs⟩ := h fun z => decide (z = g x)
  exact hs x x' ⟨hx, hx', by simpa using Ne.symm hn⟩ (hk k x x' hx hx' he)

theorem dominates_of_finest {k₀ : Y → Tree E Y} (hk : ∀ k, M.Refines F (.ask e k₀) (.ask e k))
    {f : E} (h : ∀ g : X → Bool, M.SettledAfter F f g → M.SettledAfter F e g) : M.Dominates F e f :=
  (M.dominates_iff_settledAfter F e f).2 <|
    boolean_decides_iff.2 (fun _ _ => settledAfter_of_finest hk) E Y M f h

theorem dominates_of_boolean {f : E} (h : ∀ g : X → Bool, M.SettledAfter F f g → M.SettledAfter F e g)
    (h₂ : ∀ k, ∃ g : X → Bool, ∀ x x', F x → F x' → (M.run (.ask f k) x = M.run (.ask f k) x' ↔ g x = g x')) :
    M.Dominates F e f := by
  intro k
  obtain ⟨g, hg⟩ := h₂ k
  obtain ⟨k', hk'⟩ := h g ⟨k, fun x x' hd he => hd.2.2 ((hg x x' hd.1 hd.2.1).1 he)⟩
  exact ⟨k', fun x x' hx hx' he => (hg x x' hx hx').2 (by_contra fun hn => hk' x x' ⟨hx, hx', hn⟩ he)⟩

namespace Harmless

/-- `none` does nothing and reads nothing; `some m` reads whether the state is `some m` and sends every state to
`none`. -/
def model : Model (Option (Fin 3)) (Option (Fin 3)) Bool where
  read
    | none, _ => false
    | some m, x => x == some m
  effect
    | none, x => x
    | some _, _ => none

theorem condition_not_necessary : (∀ f, model.Dominates (· ≠ none) none f) ∧
    (∀ g : Option (Fin 3) → Bool, model.SettledAfter (· ≠ none) none g) ∧
    ¬ model.SettledAfter (· ≠ none) none id := by
  refine ⟨model.dominates_of_effect_id fun _ _ => rfl, fun g => ?_, ?_⟩
  · have h : ∀ c : Fin 3 → Bool, ∃ m : Fin 3, ∀ i j : Fin 3, (i = m ↔ j = m) → c i = c j := by decide
    obtain ⟨m, hm⟩ := h fun i => g (some i)
    refine ⟨fun _ => preset [some m], ?_⟩
    rintro (_ | i) (_ | j) ⟨h₁, h₂, h₃⟩ he
    · exact h₁ rfl
    · exact h₁ rfl
    · exact h₂ rfl
    · exact h₃ (hm i j (by simpa [run, preset, model] using he))
  · rintro ⟨k, hk⟩
    have twins : ∀ t, ∃ i j : Fin 3, i ≠ j ∧ model.run t (some i) = model.run t (some j) := by
      intro t
      induction t with
      | done => exact ⟨0, 1, by decide, rfl⟩
      | ask e t ih =>
        rcases e with _ | m
        · obtain ⟨i, j, h, he⟩ := ih false
          exact ⟨i, j, h, congrArg (false :: ·) he⟩
        · have : ∀ m : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ (some i == some m) = (some j == some m) := by decide
          obtain ⟨i, j, h, he⟩ := this m
          exact ⟨i, j, h, model.run_ask_eq_of_twins (e := some m) he rfl t⟩
    obtain ⟨i, j, h, he⟩ := twins (k false)
    exact hk (some i) (some j) ⟨by simp, by simp, by simpa using h⟩ (congrArg (false :: ·) he)

end Harmless
end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
