import Mathlib
import CascadeMemory.RankedRuns.Field.Basic
import CascadeMemory.RankedRuns.PenalizedField.LeastRecord
import CascadeMemory.Answer.Field.Persistence.Levels

/-!
# Answers under added costs as a penalized field

Take answers `Q = α`, values `B = H` and the fibre table
`fibreTable π f q h = f h` if `π h = q`, else `⊤`. Then

* `ans_eq_field`: `ans π f` is the answer field `RankedRuns.Field.field` of `π` for the ranking `f`, read in `ℕ∞`;
* `field_fibreTable`: `field (fibreTable π f) (↑g) = ans π (f + g)` for every finite penalty `g`;
* `m_fibreTable`, `S_fibreTable`: the least cost at `h` is `f h` and its argmin set is `{π h}`;
* `sameRecord_fibreTable_iff`: for nonempty `H` and under `Sep π`, `SameRecord` of the two fibre tables is exactly
  "`f - f'` is constant";
* `finite_iff_enat`: for nonempty `H` and under `Sep π`, agreement of the fields under all finite penalties, agreement
  under all `ℕ∞` penalties and a constant difference of the costs are equivalent.
-/

namespace Cascade.Answer.Field.Persistence.PenalizedFieldBridge

open Set RankedRuns.PenalizedField Persistence

variable {H : Type*} {α : Type*}

theorem ans_eq_field (π : H → α) (f : H → ℕ) :
    ans π f = RankedRuns.Field.field (fun h => (f h : ℕ∞)) π := by
  simp [ans, best, RankedRuns.Field.field, RankedRuns.Field.Best, RankedRuns.Field.Feasible]

open Classical in
/-- The fibre table of a cost and a projection. -/
noncomputable def fibreTable (π : H → α) (f : H → ℕ) : α → H → ℕ∞ :=
  fun q h => if π h = q then (f h : ℕ∞) else ⊤

lemma fibreTable_self (π : H → α) (f : H → ℕ) (h : H) : fibreTable π f (π h) h = f h := by
  simp [fibreTable]

lemma fibreTable_ne (π : H → α) (f : H → ℕ) {h : H} {q : α} (hq : π h ≠ q) :
    fibreTable π f q h = ⊤ := by
  simp [fibreTable, hq]

theorem field_fibreTable (π : H → α) (f g : H → ℕ) :
    field (fibreTable π f) (fun h => (g h : ℕ∞)) = ans π (f + g) := by
  ext q
  constructor
  · rintro ⟨b, hlt, hmin⟩
    have hq : π b = q := by
      by_contra hne
      rw [fibreTable_ne π f hne] at hlt; simp at hlt
    subst hq
    refine ⟨b, fun k => ?_, rfl⟩
    have := hmin (π k) k
    rw [fibreTable_self, fibreTable_self] at this
    have h2 : ((f b : ℕ∞) + (g b : ℕ∞)) ≤ (f k : ℕ∞) + (g k : ℕ∞) := this
    show f b + g b ≤ f k + g k
    exact_mod_cast h2
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b, ?_, fun q' b' => ?_⟩
    · rw [fibreTable_self]; exact ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, ENat.natCast_lt_top _⟩
    · rw [fibreTable_self]
      by_cases hq : π b' = q'
      · subst hq; rw [fibreTable_self]
        have h2 : f b + g b ≤ f b' + g b' := hb b'
        show (f b : ℕ∞) + (g b : ℕ∞) ≤ (f b' : ℕ∞) + (g b' : ℕ∞)
        exact_mod_cast h2
      · rw [fibreTable_ne π f hq]; simp

lemma feas_fibreTable (π : H → α) (f : H → ℕ) (h : H) : Feas (fibreTable π f) h :=
  ⟨π h, by rw [fibreTable_self]; exact ENat.natCast_lt_top _⟩

lemma m_fibreTable (π : H → α) (f : H → ℕ) (h : H) : m (fibreTable π f) h = f h := by
  apply le_antisymm
  · rw [← fibreTable_self π f h]; exact m_le _ _ _
  · refine le_iInf fun q => ?_
    by_cases hq : π h = q
    · subst hq; rw [fibreTable_self]
    · rw [fibreTable_ne π f hq]; exact le_top

lemma S_fibreTable (π : H → α) (f : H → ℕ) (h : H) : S (fibreTable π f) h = {π h} := by
  ext q
  show fibreTable π f q h = m (fibreTable π f) h ↔ q = π h
  rw [m_fibreTable]
  constructor
  · intro he
    by_contra hne
    rw [fibreTable_ne π f (Ne.symm hne)] at he
    exact ENat.top_ne_natCast _ he
  · rintro rfl; rw [fibreTable_self]

theorem sameRecord_fibreTable_iff [Nonempty H] (π : H → α) (hs : Sep π) (f f' : H → ℕ) :
    SameRecord (fibreTable π f) (fibreTable π f') ↔ ShiftEq f f' := by
  have hd : ∃ b₁ b₂, Feas (fibreTable π f) b₁ ∧ Feas (fibreTable π f) b₂ ∧
      S (fibreTable π f) b₁ ≠ S (fibreTable π f) b₂ := by
    obtain ⟨h0⟩ := ‹Nonempty H›
    obtain ⟨k, hk⟩ := hs h0
    refine ⟨h0, k, feas_fibreTable _ _ _, feas_fibreTable _ _ _, ?_⟩
    rw [S_fibreTable, S_fibreTable]
    intro he; exact hk (Set.singleton_eq_singleton_iff.1 he).symm
  constructor
  · rintro ⟨-, -, hk⟩
    obtain ⟨k, hk⟩ := hk hd
    refine ⟨k, fun h => ?_⟩
    have := hk h (feas_fibreTable _ _ _)
    simpa [m_fibreTable] using this
  · rintro ⟨k, hk⟩
    refine ⟨fun b => ⟨fun _ => feas_fibreTable _ _ _, fun _ => feas_fibreTable _ _ _⟩,
      fun b _ => by rw [S_fibreTable, S_fibreTable], fun _ => ⟨k, fun b _ => ?_⟩⟩
    simpa [m_fibreTable] using hk b

theorem finite_iff_enat [Nonempty H] (π : H → α) (hs : Sep π) (f f' : H → ℕ) :
    ((∀ g : H → ℕ, ans π (f + g) = ans π (f' + g)) ↔
        ∀ ρ : H → ℕ∞, field (fibreTable π f) ρ = field (fibreTable π f') ρ) ∧
      ((∀ ρ : H → ℕ∞, field (fibreTable π f) ρ = field (fibreTable π f') ρ) ↔ ShiftEq f f') := by
  have e2 : (∀ ρ : H → ℕ∞, field (fibreTable π f) ρ = field (fibreTable π f') ρ) ↔
      ShiftEq f f' := (field_eq_iff_sameRecord _ _).trans (sameRecord_fibreTable_iff π hs f f')
  exact ⟨(ans_persist_iff π hs f f').trans e2.symm, e2⟩

end Cascade.Answer.Field.Persistence.PenalizedFieldBridge
