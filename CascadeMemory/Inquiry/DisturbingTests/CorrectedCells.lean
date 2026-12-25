import CascadeMemory.Inquiry.DisturbingTests.DatedGrounds

/-!
# What can still be settled about the originals

After some tests a relation `H` of originals and current states is left, and `unsettled H g` holds the pairs of current
states that a further strategy must tell apart to settle a target `g` of the original (`Model.adaptive_unsettled_iff`).
Originals need not be states of the subject, and `g` may be any function of the original.

Two originals with different values and the same current state exclude `g` (`Model.eq_of_adaptive_unsettled`). That is
the only obstacle if some strategy tells the current states apart (`Model.adaptive_unsettled_iff_no_twins`), but not in
general: see `Triple.pairs_not_enough`, and `DestructiveSettling.FirstTestOrder.not_discrete_after_E` for a target lost
by one step that keeps all states distinct.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {F X E Y Z : Type}

/-- The pairs of current states that belong to originals with different values of `g`. -/
def unsettled (H : Set (F × X)) (g : F → Z) : Pairs X :=
  fun x x' => ∃ f f', (f, x) ∈ H ∧ (f', x') ∈ H ∧ g f ≠ g f'

namespace Model
variable (M : Model X E Y) (H : Set (F × X)) (g : F → Z)

theorem adaptive_unsettled_iff : M.adaptive (unsettled H g) ↔
    ∃ t, ∀ p ∈ H, ∀ q ∈ H, M.run t p.2 = M.run t q.2 → g p.1 = g q.1 :=
  exists_congr fun _ => ⟨fun h _ hp _ hq he => by_contra fun hn => h _ _ ⟨_, _, hp, hq, hn⟩ he,
    fun h _ _ ⟨_, _, hf, hf', hn⟩ he => hn (h _ hf _ hf' he)⟩

theorem branch_unsettled (e : E) (y : Y) :
    M.branch (unsettled H g) e y = unsettled (GroundStep.step (M.read e) (M.effect e) y H) g := by
  ext u v
  constructor
  · rintro ⟨x, x', ⟨f, f', hf, hf', hn⟩, hx, hx', rfl, rfl⟩
    exact ⟨f, f', ⟨_, hf, hx, rfl⟩, ⟨_, hf', hx', rfl⟩, hn⟩
  · rintro ⟨_, _, ⟨p, hp, hx, ⟨⟩⟩, ⟨q, hq, hx', ⟨⟩⟩, hn⟩
    exact ⟨p.2, q.2, ⟨_, _, hp, hq, hn⟩, hx, hx', rfl, rfl⟩

variable {M H g}

theorem eq_of_adaptive_unsettled (h : M.adaptive (unsettled H g)) {f f' : F} {x : X} (hf : (f, x) ∈ H)
    (hf' : (f', x) ∈ H) : g f = g f' :=
  let ⟨_, ht⟩ := (M.adaptive_unsettled_iff H g).1 h
  ht _ hf _ hf' rfl

theorem adaptive_unsettled_iff_no_twins (hs : M.adaptive (disagreements (fun x => ∃ f, (f, x) ∈ H) id)) :
    M.adaptive (unsettled H g) ↔ ∀ f f' x, (f, x) ∈ H → (f', x) ∈ H → g f = g f' := by
  refine ⟨fun h f f' x => eq_of_adaptive_unsettled h, fun h => ?_⟩
  obtain ⟨t, ht⟩ := hs
  refine ⟨t, fun x x' ⟨f, f', hf, hf', hn⟩ => ht x x' ⟨⟨f, hf⟩, ⟨f', hf'⟩, ?_⟩⟩
  rintro (rfl : x = x')
  exact hn (h f f' x hf hf')

end Model
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
