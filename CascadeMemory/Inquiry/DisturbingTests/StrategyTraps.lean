import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions

/-!
# When no strategy succeeds

Let success of a strategy at a position obey one clause for asking: a strategy that first asks `i` succeeds at `s` iff
`i` may be asked there and every outcome leaves a position at which the rest succeeds. Then no strategy succeeds at
`s` iff `s` lies in a trap: a set of positions at which stopping does not succeed and in which every test that may be
asked has an outcome that stays in the set (`forall_not_wins_iff`). Some strategy succeeds at `s` iff stopping there
does, or some test may be asked after each of whose outcomes some strategy succeeds (`exists_wins_iff`). A bound on the
number of tests may be part of the position.

A strategy that succeeds at a position succeeds at every position that simulates it: one at which stopping succeeds
when it does at the first, at which every test that may be asked at the first may be asked, and whose successors
simulate those of the first (`wins_of_simulation`).

For questions about the state at the end, under tests that change it, the positions are the sets of states that are
still possible. A reading keeps the states that give it and moves them by the effect of the test
(`Model.settlesPresent_ask_iff`). So no strategy settles an issue about the present state iff the set of possible
states lies in a family of nonempty sets, none of which resolves the issue, such that from each of them every test has
a reading that leads to another set of the family (`Model.forall_not_settlesPresent_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests

open BoundedDisturbance (Tree)

theorem StrategyTraps.forall_not_wins_iff {S ι O A : Type*} {wins : Tree ι O A → S → Prop} {ok : S → ι → Prop}
    {next : S → ι → O → S} (ha : ∀ i k s, wins (.ask i k) s ↔ ok s i ∧ ∀ o, wins (k o) (next s i o)) {s : S} :
    (∀ t, ¬ wins t s) ↔
      ∃ C : Set S, s ∈ C ∧ ∀ s ∈ C, (∀ a, ¬ wins (.done a) s) ∧ ∀ i, ok s i → ∃ o, next s i o ∈ C := by
  constructor
  · refine fun h => ⟨{s | ∀ t, ¬ wins t s}, h, fun s h => ⟨fun a => h _, fun i hi => ?_⟩⟩
    by_contra! hn
    have hn : ∀ o, ∃ t, wins t (next s i o) := fun o => by simpa using hn o
    choose k hk using hn
    exact h _ ((ha i k s).2 ⟨hi, hk⟩)
  · rintro ⟨C, hs, hC⟩ t
    induction t generalizing s with
    | done a => exact (hC s hs).1 a
    | ask i k ih => exact fun h => ((hC s hs).2 i ((ha i k s).1 h).1).elim fun o ho => ih o ho (((ha i k s).1 h).2 o)

theorem StrategyTraps.exists_wins_iff {S ι O A : Type*} {wins : Tree ι O A → S → Prop} {ok : S → ι → Prop}
    {next : S → ι → O → S} (ha : ∀ i k s, wins (.ask i k) s ↔ ok s i ∧ ∀ o, wins (k o) (next s i o)) {s : S} :
    (∃ t, wins t s) ↔ (∃ a, wins (.done a) s) ∨ ∃ i, ok s i ∧ ∀ o, ∃ t, wins t (next s i o) := by
  constructor
  · rintro ⟨a | ⟨i, k⟩, h⟩
    · exact .inl ⟨a, h⟩
    · exact .inr ⟨i, ((ha i k s).1 h).1, fun o => ⟨k o, ((ha i k s).1 h).2 o⟩⟩
  · rintro (⟨a, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨_, h⟩
    · choose k hk using h
      exact ⟨.ask i k, (ha i k s).2 ⟨hi, hk⟩⟩

theorem StrategyTraps.wins_of_simulation {S S' ι O A : Type*} {wins : Tree ι O A → S → Prop}
    {wins' : Tree ι O A → S' → Prop} {ok : S → ι → Prop} {ok' : S' → ι → Prop} {next : S → ι → O → S}
    {next' : S' → ι → O → S'} (ha : ∀ i k s, wins (.ask i k) s ↔ ok s i ∧ ∀ o, wins (k o) (next s i o))
    (ha' : ∀ i k s, wins' (.ask i k) s ↔ ok' s i ∧ ∀ o, wins' (k o) (next' s i o)) {r : S → S' → Prop}
    (hd : ∀ s s', r s s' → ∀ a, wins (.done a) s → wins' (.done a) s')
    (hr : ∀ s s', r s s' → ∀ i, ok s i → ok' s' i ∧ ∀ o, r (next s i o) (next' s' i o))
    {s : S} {s' : S'} (h : r s s') (t : Tree ι O A) (hw : wins t s) : wins' t s' := by
  induction t generalizing s s' with
  | done a => exact hd s s' h a hw
  | ask i k ih =>
    obtain ⟨hi, hk⟩ := (ha i k s).1 hw
    exact (ha' i k s').2 ⟨(hr s s' h i hi).1, fun o => ih o ((hr s s' h i hi).2 o) (hk o)⟩

namespace AdaptivePlans.Model

open _root_.Inquiry.Resolution (Issue)

variable {X E Y : Type} {M : Model X E Y} {F : Set X} {I : Issue X}

theorem settlesPresent_done_iff {u : Unit} : M.SettlesPresent F I (.done u) ↔ (F.Nonempty → F ∈ I) := by
  have cell (x : X) : M.presentCell F (.done u) x = F := by ext; simp [presentCell, run, asks, final_nil]
  exact ⟨fun h ⟨x, hx⟩ => cell x ▸ h x hx, fun h x hx => (cell x).symm ▸ h ⟨x, hx⟩⟩

theorem settlesPresent_ask_iff {e : E} {k : Y → AdaptivePlans.Tree E Y} : M.SettlesPresent F I (.ask e k) ↔
    ∀ y, M.SettlesPresent (M.effect e '' {x ∈ F | M.read e x = y}) I (k y) := by
  have cell (x : X) : M.presentCell F (.ask e k) x =
      M.presentCell (M.effect e '' {x' ∈ F | M.read e x' = M.read e x}) (k (M.read e x)) (M.effect e x) := by
    ext z; constructor
    · rintro ⟨x', ⟨h, hr⟩, rfl⟩
      obtain ⟨h1, h2⟩ := List.cons.inj hr
      exact ⟨_, ⟨⟨x', ⟨h, h1⟩, rfl⟩, by rw [← h1] at h2 ⊢; exact h2⟩, by simp [asks, h1, final_cons]⟩
    · rintro ⟨_, ⟨⟨x', ⟨h, h1⟩, rfl⟩, h2⟩, rfl⟩
      exact ⟨x', ⟨h, by simp only [run, h1, h2]⟩, by simp [asks, h1, final_cons]⟩
  constructor
  · rintro h _ _ ⟨x, ⟨hx, rfl⟩, rfl⟩; exact cell x ▸ h x hx
  · exact fun h x hx => cell x ▸ h _ _ ⟨x, ⟨hx, rfl⟩, rfl⟩

theorem forall_not_settlesPresent_iff : (∀ t, ¬ M.SettlesPresent F I t) ↔
    ∃ C : Set (Set X), F ∈ C ∧ ∀ S ∈ C, (S.Nonempty ∧ S ∉ I) ∧
      ∀ e, ∃ y, M.effect e '' {x ∈ S | M.read e x = y} ∈ C := by
  rw [StrategyTraps.forall_not_wins_iff (wins := fun t S => M.SettlesPresent S I t) (ok := fun _ _ => True)
    (next := fun S e y => M.effect e '' {x ∈ S | M.read e x = y}) fun e k S => by simp [settlesPresent_ask_iff]]
  simp [settlesPresent_done_iff]

end AdaptivePlans.Model

end Cascade.Inquiry.DisturbingTests
