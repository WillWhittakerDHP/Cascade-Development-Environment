import CascadeMemory.Organization.Redescription.LeafSplit
import CascadeMemory.Organization.Redescription.PointSplit

/-!
# Limits of agreement of answer fields and of restricted tests

Two completions related by a split of a portion can answer a question differently, although the two presentations have
equal answer fields (`LeafSplit.related_pair_not_invariant`): a portion with two features can be split into portions
with one each.  Agreement on a restricted family of feature tests does not give exactness of a landing label
(`PointSplit.restricted_tests_not_exact`), which `PointSplit.projected_landing_iff` derives from all tests.
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription
open _root_.Form _root_.Form.Pres
open _root_.Cascade.Form.LeafClaim.PortionFormulas (QF LVal)

theorem LeafSplit.related_pair_not_invariant : ∃ (G H : Comp) (p : Nat → Nat) (w v : LVal) (t : QF),
    P0.Completes G ∧ P1.Completes H ∧ (∀ a, a ∈ G.leaves ↔ ∃ b ∈ H.leaves, p b = a) ∧
    (∀ b ∈ H.leaves, (H.owner b).map k10 = G.owner (p b)) ∧ G.E = H.E.map (fun e => (p e.1, p e.2)) ∧
    (∀ f, ∀ a ∈ G.leaves, w f a = true ↔ ∃ b ∈ H.leaves, p b = a ∧ v f b = true) ∧
    (∀ x ∈ t.names, x ∈ V0) ∧ t.holds P0 G w ∧ ¬ t.holds P1 H v := by
  refine ⟨⟨[1, 3], some, [(1, 3)]⟩, ⟨[1, 4, 5], some, [(1, 4)]⟩, k10, fun f a => a == 3 && (f == 30 || f == 31),
    fun f b => (b == 4 && f == 30) || (b == 5 && f == 31), .exs 3 (.and (.feat 30) (.feat 31)),
    (P0.completesB_iff _).1 (by decide), (P1.completesB_iff _).1 (by decide), ?_, by decide, by decide, ?_, by decide,
    ⟨3, by decide, (P0.denB_iff).1 (by decide), rfl, rfl⟩, ?_⟩
  · simp [k10, eq_comm]
  · simp [k10]
  · rintro ⟨b, hb, -, h1, h2⟩
    exact absurd ⟨h1, h2⟩ ((by decide : ∀ b ∈ [1, 4, 5], ¬ (((b == 4 && 30 == 30) || (b == 5 && 30 == 31)) = true ∧
      ((b == 4 && 31 == 30) || (b == 5 && 31 == 31)) = true)) b hb)

open Organization.Grain in
theorem PointSplit.restricted_tests_not_exact : ∃ (p : Bool → Unit) (L : Bool → Prop),
    (∀ P ∈ ({fun _ => False, fun _ => True} : Set (Bool → Prop)),
      coarseTest (fun f c => p f = c) (coarsen (fun f c => p f = c) L) P ↔ fineTest L P) ∧
    ¬ ∀ f g, p f = p g → L g → L f := by
  refine ⟨fun _ => (), (· = false), ?_, fun h => Bool.noConfusion (h true false rfl rfl)⟩
  rintro P (rfl | rfl) <;> simp [coarseTest, fineTest, coarsen]

end Cascade.Organization.Redescription
