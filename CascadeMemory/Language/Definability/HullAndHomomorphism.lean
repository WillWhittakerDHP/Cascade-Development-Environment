import Cascade.Family.Hull
import Cascade.Language.Canonical

/-!
# The hull and extremal decision are independent

Over the interpretations with extents `{0}` and `{1}` of one unary relation, the first decides every positive
existential sentence, both "everywhere" and "somewhere", though neither the union nor the intersection of the two
extents is one of them; and "`0` is in the set" is monotone along inclusion but is no positive existential sentence
(`hull_extremal_independent`).
-/

set_option autoImplicit false

namespace Cascade.Language.Definability
open Family

/-- The numbers, unnamed, with one unary relation of extent `X`. -/
def unary (X : Set ℕ) : Interp Ghost.sig ℕ := ⟨fun _ => Set.univ, fun _ => none, fun _ es => ∃ n ∈ X, es = [n]⟩

theorem unary_homLE (X : Set ℕ) {Y : Set ℕ} {n : ℕ} (hn : n ∈ Y) : HomLE (unary X) (unary Y) :=
  ⟨⟨fun _ => n, fun _ _ _ => trivial, nofun, fun _ _ ⟨_, _, h⟩ => ⟨n, hn, h ▸ rfl⟩⟩⟩

theorem hull_extremal_independent :
    (∀ φ : Formula Ghost.sig, φ.PosEx →
      ((∀ X ∈ ({{0}, {1}} : Set (Set ℕ)), sat (unary X) Assign.empty φ) ↔ sat (unary {0}) Assign.empty φ) ∧
      ((∃ X ∈ ({{0}, {1}} : Set (Set ℕ)), sat (unary X) Assign.empty φ) ↔ sat (unary {0}) Assign.empty φ)) ∧
    (⋂₀ {{0}, {1}} ∉ ({{0}, {1}} : Set (Set ℕ)) ∧ ⋃₀ {{0}, {1}} ∉ ({{0}, {1}} : Set (Set ℕ))) ∧
    MonoQ (fun X : Set ℕ => 0 ∈ X) ∧
    ¬ ∃ φ : Formula Ghost.sig, φ.PosEx ∧ ∀ X, sat (unary X) Assign.empty φ ↔ 0 ∈ X := by
  refine ⟨fun φ hφ => ?_, ?_, fun X Y h hX => h hX, fun ⟨φ, hφ, h⟩ => ?_⟩
  · have h : sat (unary {1}) Assign.empty φ ↔ sat (unary {0}) Assign.empty φ :=
      ⟨posEx_mono hφ _ _ (unary_homLE _ rfl), posEx_mono hφ _ _ (unary_homLE _ rfl)⟩
    simp [h]
  · simp [Set.ext_iff]
  · exact absurd ((h {1}).1 (posEx_mono hφ _ _ (unary_homLE {0} rfl) ((h {0}).2 rfl))) (by simp)

end Cascade.Language.Definability
