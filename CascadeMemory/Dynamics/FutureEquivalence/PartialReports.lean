import CascadeMemory.Dynamics.FutureEquivalence.LeastTranslation

/-!
# Reports whose designation can fail

A reading `read x : Option V` is `none` at the points where what the report is about does not exist.  The denial of a
value that also holds where nothing was read is the negative literal of `Lit`; the denial that requires a reading is
that literal only if the reading never fails (`denial_holds_iff`).

Which reports separate latent families is read off `separating_iff`.  `separating_values_iff` gives the condition for
the positive reports with the trivial one, `separating_outcomes_iff` for the positive reports with the report that the
reading failed, and `separating_literals_iff` for the positive reports with their negative literals.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.LeastTranslation

variable {X Y V : Type*}

theorem denial_holds_iff {L : Type*} (l : L) (read : X → Option V) (r : V) :
    {x | ∀ s, read x = some s → s ≠ r} = Lit.holds ⟨l, {x | read x = some r}, false⟩ ∧
      ({x | ∃ s, read x = some s ∧ s ≠ r} = Lit.holds ⟨l, {x | read x = some r}, false⟩ ↔
        ∀ x, read x ≠ none) := by
  simp only [Lit.holds, Set.ext_iff, Set.mem_setOf_eq, Bool.false_eq_true, if_false, Set.mem_compl_iff]
  constructor
  · intro x; cases read x <;> simp
  · refine forall_congr' fun x => ?_
    cases read x <;> simp

theorem separating_values_iff {B : Set X} {π : X → Y} (read : X → Option V) :
    Separating B (insert Set.univ {φ | ∃ r, φ = {x | read x = some r}}) π ↔
      ∀ x ∈ B, ∀ y ∈ B, π x = π y → x ≠ y → read x ≠ none ∧ read x ≠ read y := by
  rw [separating_iff]
  constructor
  · intro H x hx y hy hπ hne
    obtain ⟨φ, rfl | ⟨r, rfl⟩, hxφ, hu⟩ := H x hx
    · exact absurd (hu y hy trivial hπ.symm).symm hne
    · have hxr : read x = some r := hxφ
      exact ⟨by simp [hxr], fun h => hne (hu y hy (h.symm.trans hxr) hπ.symm).symm⟩
  · intro H x hx
    cases hr : read x with
    | none => exact ⟨_, .inl rfl, trivial, fun y hy _ hπ => by_contra fun hne =>
        (H x hx y hy hπ.symm (Ne.symm hne)).1 hr⟩
    | some r => exact ⟨_, .inr ⟨r, rfl⟩, hr, fun y hy hyr hπ => by_contra fun hne =>
        (H x hx y hy hπ.symm (Ne.symm hne)).2 (hr.trans (Eq.symm hyr))⟩

theorem separating_outcomes_iff {B : Set X} {π : X → Y} (read : X → Option V) :
    Separating B {φ | ∃ r, φ = {x | read x = r}} π ↔ ∀ x ∈ B, ∀ y ∈ B, π x = π y → x ≠ y → read x ≠ read y := by
  rw [separating_iff]
  constructor
  · intro H x hx y hy hπ hne e
    obtain ⟨_, ⟨r, rfl⟩, hxr, hu⟩ := H x hx
    exact hne (hu y hy (e.symm.trans hxr) hπ.symm).symm
  · exact fun H x hx => ⟨_, ⟨read x, rfl⟩, rfl, fun y hy hyr hπ => by_contra fun hne =>
      H y hy x hx hπ hne hyr⟩

theorem separating_literals_iff {B : Set X} {π : X → Y} (read : X → Option V) :
    Separating B {φ | ∃ r, φ = {x | read x = some r} ∨ φ = {x | read x = some r}ᶜ} π ↔
      ∀ x ∈ B, ∃ r, ∀ y ∈ B, π y = π x → y ≠ x → ¬(read y = some r ↔ read x = some r) := by
  rw [separating_iff]
  refine forall₂_congr fun x _ => ⟨?_, fun ⟨r, h⟩ => ?_⟩
  · rintro ⟨_, ⟨r, rfl | rfl⟩, hx, hu⟩
    · exact ⟨r, fun y hy hπ hne e => hne (hu y hy (e.2 hx) hπ)⟩
    · exact ⟨r, fun y hy hπ hne e => hne (hu y hy (fun h => hx (e.1 h)) hπ)⟩
  · by_cases hx : read x = some r
    · exact ⟨_, ⟨r, .inl rfl⟩, hx, fun y hy hyr hπ => by_contra fun hne =>
        h y hy hπ hne (iff_of_true hyr hx)⟩
    · exact ⟨_, ⟨r, .inr rfl⟩, hx, fun y hy hyr hπ => by_contra fun hne =>
        h y hy hπ hne (iff_of_false hyr hx)⟩

end Cascade.Dynamics.FutureEquivalence.LeastTranslation
