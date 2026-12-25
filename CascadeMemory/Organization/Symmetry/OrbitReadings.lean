import CascadeMemory.Organization.Symmetry.LabelFreeReadings
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.TFAE

/-!
# What label-free readings can tell apart

Two pairs of candidates are treated alike by every label-free reading of a table exactly when an automorphism of the
table carries one to the other (`labelFree_agree_iff`).  So some label-free reading satisfies the row `a ~ b`, `b ~ c`,
`¬ a ~ c` exactly when no automorphism carries `(a, c)` to `(a, b)` and none carries it to `(b, c)`
(`exists_row_tfae`).  `no_row_of_auto` uses the first obstruction; the second can hold without it
(`exists_only_second_obstruction`).

A reading may also be asked to be preserved by every relabelling of one table into another (`IsoInvariant`), which
implies that it is label-free.  This allows the same rows (`exists_row_tfae`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Symmetry

variable {K M G : Type}

/-- A relabelling of candidates and groups that carries the table `X` to the table `Y`, kinds held fixed. -/
structure Iso (X Y : MultiOrg K M G) where
  e : Equiv.Perm M
  f : Equiv.Perm G
  kind_pres : ∀ g, Y.kind (f g) = X.kind g
  mem_pres : ∀ a g, Y.mem (e a) (f g) = X.mem a g

namespace Iso

variable {X Y Z : MultiOrg K M G}

/-- The identity relabelling. -/
def refl (X : MultiOrg K M G) : Iso X X := ⟨.refl _, .refl _, fun _ => rfl, fun _ _ => rfl⟩

/-- One relabelling after another. -/
def trans (φ : Iso X Y) (ψ : Iso Y Z) : Iso X Z :=
  ⟨φ.e.trans ψ.e, φ.f.trans ψ.f, fun g => by simp [ψ.kind_pres, φ.kind_pres],
    fun a g => by simp [ψ.mem_pres, φ.mem_pres]⟩

/-- The inverse relabelling. -/
def symm (φ : Iso X Y) : Iso Y X :=
  ⟨φ.e.symm, φ.f.symm, fun g => by simpa using (φ.kind_pres (φ.f.symm g)).symm,
    fun a g => by simpa using (φ.mem_pres (φ.e.symm a) (φ.f.symm g)).symm⟩

/-- An isomorphism of a table with itself is an automorphism. -/
def toAuto (φ : Iso X X) : Auto X := ⟨φ.e, φ.f, φ.kind_pres, φ.mem_pres⟩

end Iso

/-- A reading is preserved by every relabelling of one table into another. -/
def IsoInvariant (R : MultiOrg K M G → M → M → Prop) : Prop :=
  ∀ (X Y : MultiOrg K M G) (φ : Iso X Y) (a b : M), R Y (φ.e a) (φ.e b) ↔ R X a b

theorem IsoInvariant.labelFree {R : MultiOrg K M G → M → M → Prop} (hR : IsoInvariant R) : LabelFree R :=
  fun X φ => hR X X ⟨φ.e, φ.f, φ.kind_pres, φ.mem_pres⟩

theorem isoInvariant_orbit (X : MultiOrg K M G) (a b : M) :
    IsoInvariant fun Y x y => ∃ φ : Iso X Y, φ.e a = x ∧ φ.e b = y := by
  intro Y Z φ x y
  constructor
  · rintro ⟨ψ, p, q⟩
    exact ⟨ψ.trans φ.symm, by simp [Iso.trans, Iso.symm, p], by simp [Iso.trans, Iso.symm, q]⟩
  · rintro ⟨ψ, p, q⟩
    exact ⟨ψ.trans φ, by simp [Iso.trans, p], by simp [Iso.trans, q]⟩

theorem labelFree_agree_iff (X : MultiOrg K M G) (a b a' b' : M) :
    (∀ R, LabelFree R → (R X a b ↔ R X a' b')) ↔ ∃ φ : Auto X, φ.e a = a' ∧ φ.e b = b' := by
  constructor
  · intro h
    obtain ⟨φ, h⟩ := (h _ (isoInvariant_orbit X a b).labelFree).1 ⟨.refl X, rfl, rfl⟩
    exact ⟨φ.toAuto, h⟩
  · rintro ⟨φ, h1, h2⟩ R hR
    exact hR.iff_of_auto φ h1 h2

theorem exists_row_tfae (X : MultiOrg K M G) (a b c : M) : List.TFAE [
    ∃ R, LabelFree R ∧ Row (R X) a b c,
    ∃ R, IsoInvariant R ∧ Row (R X) a b c,
    (¬ ∃ φ : Auto X, φ.e a = a ∧ φ.e c = b) ∧ ¬ ∃ φ : Auto X, φ.e a = b ∧ φ.e c = c] := by
  tfae_have 2 → 1 := fun ⟨R, hR, h⟩ => ⟨R, hR.labelFree, h⟩
  tfae_have 1 → 3 := fun ⟨R, hR, h1, h2, h3⟩ =>
    ⟨fun ⟨φ, p, q⟩ => h3 ((hR.iff_of_auto φ p q).2 h1), fun ⟨φ, p, q⟩ => h3 ((hR.iff_of_auto φ p q).2 h2)⟩
  tfae_have 3 → 2 := fun ⟨h1, h2⟩ =>
    ⟨fun Y x y => ¬ ∃ φ : Iso X Y, φ.e a = x ∧ φ.e c = y,
      fun Y Z φ x y => not_congr (isoInvariant_orbit X a c Y Z φ x y),
      fun ⟨φ, h⟩ => h1 ⟨φ.toAuto, h⟩, fun ⟨φ, h⟩ => h2 ⟨φ.toAuto, h⟩, fun h => h ⟨.refl X, rfl, rfl⟩⟩
  tfae_finish

theorem exists_only_second_obstruction : ∃ X : MultiOrg Unit (Fin 3) Unit,
    (¬ ∃ φ : Auto X, φ.e 0 = 0 ∧ φ.e 1 = 2) ∧ ¬ ∃ R, LabelFree R ∧ Row (R X) 0 1 2 := by
  let X : MultiOrg Unit (Fin 3) Unit := ⟨id, fun a _ => decide (a = 2)⟩
  refine ⟨X, ?_, ?_⟩
  · rintro ⟨φ, -, h⟩
    have := φ.mem_pres 1 ()
    rw [h] at this
    simp [X] at this
  · have hX := (exists_row_tfae X 0 1 2).out 1 3
    have k : ∀ a : Fin 3, decide (Equiv.swap (0 : Fin 3) 1 a = 2) = decide (a = 2) := by decide
    exact fun h => (hX.1 h).2 ⟨⟨Equiv.swap 0 1, .refl _, fun _ => rfl, fun a _ => k a⟩, rfl, rfl⟩

end Cascade.Organization.Symmetry
