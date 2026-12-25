import CascadeMemory.Inquiry.DisturbingTests.CorrectedCells
import CascadeMemory.Inquiry.DisturbingTests.OutsideEvents

/-!
# Events known only by their possible transitions

After each test the state changes by an outside event of which only the relation `N` of possible transitions is known,
every state having at least one. The transcripts that can then occur are those of the model with events, over all
courses that `N` allows (`possible_iff_exists_course`). So the targets
that some strategy settles whatever transitions occur are those it settles there (`exists_settles_iff`).

An event says nothing about the originals (`dom_comp_of_total`) and commutes with grounds about them
(`GroundStep.adm_comp`). It can still destroy what a further test could have settled (`event_loses`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

open scoped SetRel

variable {F X E Y Z : Type}

namespace Model
variable (M : Model X E Y) (N : SetRel X X)

/-- The strategy can return these readings from the state `x`, if after each test the state moves along `N`. -/
def Possible : Tree E Y → X → List Y → Prop
  | .done _, _, ys => ys = []
  | .ask e k, x, ys => ∃ x' zs, (M.effect e x, x') ∈ N ∧ Possible (k (M.read e x)) x' zs ∧ ys = M.read e x :: zs

/-- The model with events over all courses allowed by `N`. -/
abbrev withUnknownEvents : Model (X × {c : ℕ → X → X // ∀ n x, (x, c n x) ∈ N} × ℕ) E Y :=
  M.withEvents fun c => c.1

variable {N}

theorem possible_iff_exists_course (hN : ∀ x, ∃ x', (x, x') ∈ N) (t : Tree E Y) (x : X) (ys : List Y) :
    M.Possible N t x ys ↔ ∃ c, (M.withUnknownEvents N).run t (x, c, 0) = ys := by
  classical
  have shift (t : Tree E Y) (c c' : {c : ℕ → X → X // ∀ n x, (x, c n x) ∈ N}) (h : ∀ n, c.1 (n + 1) = c'.1 n) :
      ∀ n x, (M.withUnknownEvents N).run t (x, c, n + 1) = (M.withUnknownEvents N).run t (x, c', n) := by
    induction t with
    | done => exact fun _ _ => rfl
    | ask e k ih => intro n x; simp only [run, withEvents, h]; exact congrArg _ (ih _ _ _)
  choose s hs using hN
  induction t generalizing x ys with
  | done => exact ⟨fun h => ⟨⟨fun _ => s, fun _ => hs⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | ask e k ih =>
    constructor
    · rintro ⟨x', zs, hx, hz, rfl⟩
      obtain ⟨c, rfl⟩ := (ih _ _ _).1 hz
      refine ⟨⟨fun n => n.casesOn (Function.update s (M.effect e x) x') c.1, ?_⟩, ?_⟩
      · rintro (_ | n) z
        · by_cases h : z = M.effect e x
          · subst h; simpa using hx
          · simpa [h] using hs z
        · exact c.2 n z
      · refine congrArg (M.read e x :: ·) ((shift _ _ c (fun _ => rfl) 0 _).trans ?_)
        exact congrArg (fun z => (M.withUnknownEvents N).run _ (z, c, 0)) (Function.update_self ..)
    · rintro ⟨c, rfl⟩
      exact ⟨_, _, c.2 0 _, (ih _ _ _).2 ⟨⟨fun n => c.1 (n + 1), fun n => c.2 _⟩,
        (shift _ c _ (fun _ => rfl) 0 _).symm⟩, rfl⟩

theorem exists_settles_iff (hN : ∀ x, ∃ x', (x, x') ∈ N) (H : SetRel F X) (g : F → Z) :
    (∃ t, ∀ p ∈ H, ∀ q ∈ H, ∀ ys, M.Possible N t p.2 ys → M.Possible N t q.2 ys → g p.1 = g q.1) ↔
      (M.withUnknownEvents N).adaptive (unsettled {p | (p.1, p.2.1) ∈ H ∧ p.2.2.2 = 0} g) := by
  simp only [adaptive_unsettled_iff, M.possible_iff_exists_course hN]
  refine exists_congr fun t => ⟨?_, ?_⟩
  · rintro h ⟨f, x, c, _⟩ ⟨hp, rfl⟩ ⟨f', x', c', _⟩ ⟨hq, rfl⟩ he
    exact h _ hp _ hq _ ⟨c, he⟩ ⟨c', rfl⟩
  · rintro h ⟨f, x⟩ hp ⟨f', x'⟩ hq _ ⟨c, rfl⟩ ⟨c', he⟩
    exact h (f, x, c, 0) ⟨hp, rfl⟩ (f', x', c', 0) ⟨hq, rfl⟩ he.symm

end Model

theorem dom_comp_of_total {N : SetRel X X} (hN : ∀ x, ∃ x', (x, x') ∈ N) (H : SetRel F X) :
    (H ○ N).dom = H.dom :=
  Set.ext fun _ => ⟨fun ⟨_, x, h, _⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => (hN x).imp fun _ h' => ⟨x, h, h'⟩⟩

theorem event_loses :
    (⟨fun _ x => x, fun _ x => x⟩ : Model Bool Unit Bool).adaptive (unsettled DisturbingSteps.diag id) ∧
      ∀ M : Model Bool E Y, ¬ M.adaptive (unsettled (DisturbingSteps.diag ○ (.univ : SetRel Bool Bool)) id) := by
  refine ⟨⟨.ask () fun _ => .done (), ?_⟩, fun M h => Bool.false_ne_true (Model.eq_of_adaptive_unsettled h (x := true)
    ⟨false, rfl, trivial⟩ ⟨true, rfl, trivial⟩)⟩
  rintro x x' ⟨f, f', hx, hx', h⟩ he
  exact h (hx.symm.trans ((List.cons.inj he).1.trans hx'))

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
