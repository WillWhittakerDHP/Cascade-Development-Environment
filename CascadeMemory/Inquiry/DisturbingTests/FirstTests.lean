import CascadeMemory.Inquiry.DisturbingTests.DestructiveSettling
import CascadeMemory.Inquiry.DisturbingTests.CorrectedCells

/-!
# Comparing first tests by what they leave possible

`e` dominates `f` on a family if whatever a strategy beginning with `f` tells apart, some strategy beginning with `e`
tells apart. In terms of positions, `e` leaves winnable every position that `f` leaves winnable (`dominates_iff`). No
criterion that looks at boundedly many states of the family at a time decides the order (`not_dominates_of_small`).
A test with the same reading and the same effect on two states leaves them together whatever follows
(`run_ask_eq_of_twins`). On the triple of destructive tests the harmless test is strictly above the other two, which
are incomparable (`Triple.order`); on the states where `c` is already spent they are comparable
(`Triple.dominates_of_spent`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y : Type}

namespace Model
variable (M : Model X E Y) {F : X → Prop} {e f : E}

/-- Every strategy beginning with `f` has one beginning with `e` that tells apart all it does on the family `F`. -/
def Dominates (F : X → Prop) (e f : E) : Prop :=
  ∀ k : Y → Tree E Y, ∃ k' : Y → Tree E Y, M.Refines F (.ask e k') (.ask f k)

theorem dominates_iff : M.Dominates F e f ↔ ∀ D : Pairs X, (∀ x x', D x x' → F x ∧ F x') →
    (∀ y, M.adaptive (M.branch D f y)) → ∀ y, M.adaptive (M.branch D e y) := by
  constructor
  · intro h D hD hf
    choose k hk using hf
    obtain ⟨k', hk'⟩ := h k
    refine fun y => ⟨k' y, (M.ask_iff D e k').1 (fun x x' hd he => ?_) y⟩
    exact (M.ask_iff D f k).2 hk x x' hd (hk' x x' (hD _ _ hd).1 (hD _ _ hd).2 he)
  · intro h k
    choose k' hk' using h (fun x x' => (F x ∧ F x') ∧ M.run (.ask f k) x ≠ M.run (.ask f k) x') (fun _ _ h => h.1)
      fun y => ⟨k y, (M.ask_iff _ f k).1 (fun _ _ h => h.2) y⟩
    refine ⟨k', fun x x' hx hx' he => ?_⟩
    by_contra hn
    exact (M.ask_iff _ e k').2 hk' x x' ⟨⟨hx, hx'⟩, hn⟩ he

theorem dominates_of_effect_id (h : ∀ x, F x → M.effect e x = x) (f : E) : M.Dominates F e f :=
  fun k => ⟨fun _ => .ask f k, fun x x' hx hx' he => by
    have := (List.cons.inj he).2
    rwa [h x hx, h x' hx'] at this⟩

theorem run_ask_eq_of_twins {x x' : X} (hr : M.read e x = M.read e x') (he : M.effect e x = M.effect e x')
    (k : Y → Tree E Y) : M.run (.ask e k) x = M.run (.ask e k) x' := by
  simp only [run, hr, he]

end Model

namespace Triple
open DestructiveSettling

/-- The three tests of `DestructiveSettling`, as a model. -/
def model : Model DestructiveSettling.X Test Bool := ⟨Test.read, Test.eff⟩

/-- The position of a knowledge cell: the current states of two of its pairs whose originals differ in the target. -/
abbrev position (H : Cell) (f : DestructiveSettling.X → Bool) : Pairs DestructiveSettling.X := unsettled {p | p ∈ H} f

theorem position_H0 (f : DestructiveSettling.X → Bool) : position H0 f = disagreements (fun _ => True) f := by
  funext u v
  simp [position, unsettled, disagreements, mem_H0_iff]

theorem branch_position (H : Cell) (f : DestructiveSettling.X → Bool) (e : Test) (y : Bool) :
    model.branch (position H f) e y = position (step e y H) f :=
  (Model.branch_unsettled ..).trans (congrArg (unsettled · f) (Set.ext fun _ => mem_step_iff.symm))

theorem separates_nil_iff (H : Cell) (f : DestructiveSettling.X → Bool) :
    separates (position H f) (model.run (.done ())) ↔ settles H f = true := by
  rw [settles_iff]
  exact ⟨fun h p hp q hq => by_contra fun hn => h _ _ ⟨p.1, q.1, hp, hq, hn⟩ rfl,
    fun h _ _ ⟨_, _, hp, hq, hn⟩ => (hn (h _ hp _ hq)).elim⟩

theorem settles_iff_separates (t : AdaptivePlans.Tree Test Bool) (H : Cell) (f : DestructiveSettling.X → Bool) :
    DestructiveSettling.Tree.Settles t H f ↔ separates (position H f) (model.run t) := by
  induction t generalizing H with
  | done => exact (separates_nil_iff H f).symm
  | ask e k ih => simp only [DestructiveSettling.Tree.Settles, model.ask_iff, branch_position, ih]

theorem adSettleFrom_iff (H : Cell) (f : DestructiveSettling.X → Bool) :
    AdSettleFrom H f ↔ model.adaptive (position H f) := exists_congr fun t => settles_iff_separates t H f

theorem planSettles_iff (p : List Test) (H : Cell) (f : DestructiveSettling.X → Bool) :
    PlanSettles p H f ↔ separates (position H f) (model.run (preset p)) := by
  rw [← preset_settles_iff, settles_iff_separates]

theorem adSettle_iff (f : DestructiveSettling.X → Bool) :
    AdSettle f ↔ model.adaptive (disagreements (fun _ => True) f) := position_H0 f ▸ adSettleFrom_iff H0 f

theorem fixSettle_iff (f : DestructiveSettling.X → Bool) :
    FixSettle f ↔ model.fixed (disagreements (fun _ => True) f) :=
  position_H0 f ▸ exists_congr fun p => planSettles_iff p H0 f

/-- Read `a`; then read `b` if it is `true`, and `c` if not. -/
def guided : Bool → Tree Test Bool := fun a => preset [if a then .B else .C]

theorem order : (∀ f, model.Dominates (fun _ => True) .A f) ∧
    (∀ e ≠ .A, ∀ k, ∃ x x', model.run (.ask e k) x = model.run (.ask e k) x' ∧
      model.run (.ask .A guided) x ≠ model.run (.ask .A guided) x') ∧
    ¬ model.Dominates (fun _ => True) .B .C ∧ ¬ model.Dominates (fun _ => True) .C .B := by
  refine ⟨model.dominates_of_effect_id fun _ _ => rfl, fun e he k => ?_, fun h => ?_, fun h => ?_⟩
  · cases e with
    | A => exact (he rfl).elim
    | B => exact ⟨(false, false, false), (false, false, true), model.run_ask_eq_of_twins rfl rfl k, by decide⟩
    | C => exact ⟨(true, false, false), (true, true, false), model.run_ask_eq_of_twins rfl rfl k, by decide⟩
  · obtain ⟨k, hk⟩ := h fun _ => .done ()
    exact absurd (hk (false, false, false) (false, false, true) trivial trivial (model.run_ask_eq_of_twins rfl rfl k))
      (by decide)
  · obtain ⟨k, hk⟩ := h fun _ => .done ()
    exact absurd (hk (false, false, false) (false, true, false) trivial trivial (model.run_ask_eq_of_twins rfl rfl k))
      (by decide)

theorem dominates_of_spent : model.Dominates (fun x => x.2.2 = false) .B .C ∧
    ¬ model.Dominates (fun x => x.2.2 = false) .C .B := by
  refine ⟨model.dominates_of_effect_id (by rintro ⟨a, b, c⟩ rfl; rfl) _, fun h => ?_⟩
  obtain ⟨k, hk⟩ := h fun _ => .done ()
  exact absurd (hk (false, false, false) (false, true, false) rfl rfl (model.run_ask_eq_of_twins rfl rfl k)) (by decide)

end Triple

namespace SmallFamilies

/-- `none` reads the number while the flag is down, `some none` only raises the flag, and `some (some h)` reads `h` of
the number and spoils it. -/
def model (n : ℕ) : Model (Bool × Fin (n + 2)) (Option (Option (Fin (n + 2) → Fin (n + 1)))) ℕ where
  read
    | none, x => if x.1 then 0 else x.2
    | some none, _ => 0
    | some (some h), x => h x.2
  effect
    | none, x => x
    | some none, x => (true, x.2)
    | some (some _), _ => (true, 0)

theorem not_dominates_of_small (n : ℕ) : (∀ F : Finset (Fin (n + 2)), F.card ≤ n + 1 →
      (model n).Dominates (fun x => x.1 = false ∧ x.2 ∈ F) (some none) none) ∧
    ¬ (model n).Dominates (fun x => x.1 = false) (some none) none := by
  constructor
  · intro F hF k
    obtain ⟨g⟩ : Nonempty (F ↪ Fin (n + 1)) := Function.Embedding.nonempty_of_card_le (by simpa using hF)
    refine ⟨fun _ => preset [some (some fun x => if hx : x ∈ F then g ⟨x, hx⟩ else 0)], ?_⟩
    rintro ⟨_, x⟩ ⟨_, x'⟩ ⟨rfl, hx⟩ ⟨rfl, hx'⟩ he
    have hx : x ∈ F := hx
    have hx' : x' ∈ F := hx'
    obtain rfl : x = x' := by simpa [Model.run, preset, model, hx, hx', Fin.val_inj] using he
    rfl
  · intro h
    obtain ⟨k, hk⟩ := h fun _ => .done ()
    have key : ∀ t, ∃ x x', x ≠ x' ∧ (model n).run t (true, x) = (model n).run t (true, x') := by
      intro t
      induction t with
      | done => exact ⟨0, 1, by simp, rfl⟩
      | ask e t ih =>
        rcases e with _ | _ | h
        · exact (ih 0).imp fun x => .imp fun x' h => ⟨h.1, congrArg (0 :: ·) h.2⟩
        · exact (ih 0).imp fun x => .imp fun x' h => ⟨h.1, congrArg (0 :: ·) h.2⟩
        · obtain ⟨x, x', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt h (by simp)
          exact ⟨x, x', hne, (model n).run_ask_eq_of_twins (e := some (some h)) (x := (true, x)) (x' := (true, x'))
            (congrArg Fin.val he) rfl t⟩
    obtain ⟨x, x', hne, he⟩ := key (k 0)
    have := hk (false, x) (false, x') rfl rfl (congrArg (0 :: ·) he)
    exact hne (by simpa [Model.run, model, Fin.ext_iff] using this)

end SmallFamilies
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
