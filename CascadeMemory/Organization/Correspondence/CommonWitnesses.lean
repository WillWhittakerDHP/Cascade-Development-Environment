import Mathlib.Data.List.Chain

/-!
# When one fixed coarse path has one fine witness in every account

Account `i` has its own steps `R i` on the fine vertices and its own map `f i` to the coarse ones.  Fix a coarse path,
the same for all accounts, each of whose steps is the image, in every account, of one fine step.  For one fine path to
serve all accounts, each of its vertices must have the same image under every `f i`, and its steps must be common to
all accounts.  Every such coarse path has a common fine witness from every common preimage of its first vertex exactly
when any two common preimages of a coarse vertex have common steps to the same coarse vertices.  With one account, or
one map for all, this is `Cascade.Relational.Back`, and with one map the images agree of themselves.
`path_quantifiers_differ` in `CommonMiddles.lean` shows a coarse path with no common witness.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Wholes

variable {I V C : Type*} {f : I → V → C} {R : I → V → V → Prop}

/-- A coarse step that is, in every account, the image of one and the same fine step. -/
def CommonStep (f : I → V → C) (R : I → V → V → Prop) (x y : C) : Prop :=
  ∃ a b, ∀ i, f i a = x ∧ f i b = y ∧ R i a b

theorem common_paths_lift_iff :
    (∀ a x l, (∀ i, f i a = x) → List.IsChain (CommonStep f R) (x :: l) →
        ∃ m : List V, ∀ i, m.map (f i) = l ∧ List.IsChain (R i) (a :: m)) ↔
      ∀ a x y, (∀ i, f i a = x) → CommonStep f R x y → ∃ b, ∀ i, f i b = y ∧ R i a b := by
  constructor
  · intro h a x y ha hxy
    obtain ⟨m, hm⟩ := h a x [y] ha (by simpa using hxy)
    match m with
    | [] =>
      obtain ⟨b, c, hbc⟩ := hxy
      exact ⟨c, fun i => absurd (hm i).1 (by simp)⟩
    | b :: m => exact ⟨b, fun i => by have := hm i; simp_all⟩
  · intro h a x l ha hl
    induction l generalizing a x with
    | nil => exact ⟨[], fun i => ⟨rfl, .singleton a⟩⟩
    | cons y l ih =>
      obtain ⟨hxy, hl⟩ := List.isChain_cons_cons.1 hl
      obtain ⟨b, hb⟩ := h a x y ha hxy
      obtain ⟨m, hm⟩ := ih b y (fun i => (hb i).1) hl
      exact ⟨b :: m, fun i => ⟨by simp [(hb i).1, (hm i).1], List.isChain_cons_cons.2 ⟨(hb i).2, (hm i).2⟩⟩⟩

end Cascade.Organization.Correspondence.Wholes
