import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Organization.Supplier.ChangingConstitution

/-!
# The laws of organizations, one bearer at a time

Let one bit be given for each whole: whether it is partitioned into components. Given the bits, the laws of
`Organizational` speak of one whole and one bearer at a time (`ChangingConstitution.organizational_iff_shaped`). So
rows that share the bits can be chosen freely (`ChangingConstitution.Shaped.organizational`), and lawful tables
satisfy the join dependency for the windows that consist of a bit and one row, any finite number of them
(`glue_rows`). Without the bit rows cannot be joined: two sets of readings about different bearers can each fit an
organization and fit none together (`not_joinable`).

* Readings fit an organization together when any three of them do (`fits_iff_three`), and two are not enough
  (`two_not_enough`).
* They fit when, for each whole, those about any two bearers do (`fits_iff_two_bearers`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.OneBearerLaws

open Reference Realization Splicing Readings ChangingConstitution Form.Glue.Windows.JoinDependency

/-- Places: a bit for each whole, and a row for each whole and bearer. -/
abbrev Place := ℕ ⊕ ℕ × ℕ
abbrev Val : Place → Type | .inl _ => Bool | .inr _ => Cell
def window (c : ℕ × ℕ) : Set Place := {.inl c.1, .inr c}
/-- The lawful tables, with their bits. -/
def Lawful : Set (∀ p, Val p) := {g | ∀ X b, (g (.inr (X, b)) : Cell).Lawful (g (.inl X) = true)}

theorem glue_rows {n : ℕ} (c : Fin n → ℕ × ℕ) (hc : c.Injective) : Glue Lawful fun i => window (c i) := by
  classical
  refine glue_of_jd (fun k hk => ?_) fun g hg => ?_
  · -- a later window meets the earlier ones at most in its bit
    by_cases h : ∃ j < k, (c j).1 = (c k).1
    · obtain ⟨j, hj, e⟩ := h
      refine ⟨j, hj, fun p hp hq => ?_⟩
      rcases hp with rfl | rfl
      · exact .inl (by rw [e])
      · obtain ⟨i, hi, h | h⟩ := hq
        · cases h
        · exact absurd (hc (Sum.inr.inj h)) (ne_of_gt hi)
    · refine ⟨⟨0, by omega⟩, hk, fun p hp ⟨i, hi, hq⟩ => ?_⟩
      rcases hp with rfl | rfl <;> rcases hq with h' | h'
      · exact absurd ⟨i, hi, (Sum.inl.inj h').symm⟩ h
      · cases h'
      · cases h'
      · exact absurd (hc (Sum.inr.inj h')) (ne_of_gt hi)
  · -- each law lies in one window
    let blank : Cell := ⟨False, False, fun _ => False, fun _ => False⟩
    refine ⟨fun | .inl X => g (.inl X) | .inr d => if ∃ i, c i = d then g (.inr d) else blank, fun X b => ?_, ?_⟩
    · by_cases h : ∃ i, c i = (X, b)
      · obtain ⟨i, hi⟩ := h
        obtain ⟨s, hs, e⟩ := hg i
        have e1 := congrFun e ⟨.inl X, .inl (by rw [hi])⟩
        have e2 := congrFun e ⟨.inr (X, b), .inr (by rw [hi]; rfl)⟩
        have := hs X b
        simp only [res] at e1 e2
        have h' : ∃ i, c i = (X, b) := ⟨i, hi⟩
        simp only [h', ite_true]
        rwa [e1, e2] at this
      · simp only [h, ite_false]
        exact ⟨Iff.rfl, fun _ h => h, False.elim, fun _ => by simp [blank], fun _ _ h => h, fun _ _ _ h => h.elim⟩
    · rintro (X | d) ⟨i, h⟩
      · rfl
      · rcases h with h | h
        · cases h
        · have : ∃ i, c i = d := ⟨i, (Sum.inr.inj h).symm⟩
          simp only [this, ite_true]

theorem not_joinable : ∃ r₁ r₂ : List ((Key × ℕ) × Bool), (∀ e ∈ r₁, ∀ e' ∈ r₂, e.1 ≠ e'.1 ∧ e.1.2 ≠ e'.1.2) ∧
    (∃ O : Org, O.wellFormed = true ∧ Fits O.atoms r₁) ∧ (∃ O : Org, O.wellFormed = true ∧ Fits O.atoms r₂) ∧
    ¬ ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms (r₁ ++ r₂) := by
  have ok (r) (h : ¬ Conflict r) : ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms r :=
    ((exists_fits_iff_not_conflict r 0).2 h).imp fun _ h => ⟨h.1, h.2.2⟩
  exact ⟨[((.member 0, 0), true)], [((.inComponent 0 0, 1), true)], by simp, ok _ (by decide), ok _ (by decide),
    fun ⟨O, hO, h⟩ => not_conflict_of_fits (organizational_atoms hO) h (by decide)⟩

private theorem fits_iff_not_conflict (r : List ((Key × ℕ) × Bool)) : (∃ O : Org, O.wellFormed = true ∧ Fits O.atoms r) ↔
    ¬ Conflict r :=
  (exists_congr fun _ => and_congr_right fun _ =>
    (and_iff_right (Nat.zero_le _)).symm).trans (exists_fits_iff_not_conflict r 0)

theorem fits_iff_three (r : List ((Key × ℕ) × Bool)) : (∃ O : Org, O.wellFormed = true ∧ Fits O.atoms r) ↔
    ∀ e₁ ∈ r, ∀ e₂ ∈ r, ∀ e₃ ∈ r, ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms [e₁, e₂, e₃] := by
  refine ⟨fun ⟨O, hO, h⟩ e₁ h₁ e₂ h₂ e₃ h₃ => ⟨O, hO, by simp only [Fits, List.forall_mem_cons]; exact ⟨h _ h₁,
    h _ h₂, h _ h₃, by simp⟩⟩, fun h => ?_⟩
  rw [fits_iff_not_conflict]
  rintro (⟨e, he, e', he', hc⟩ | ⟨e, he, e', he', hc⟩ | ⟨e, he, e', he', e'', he'', hc⟩)
  · exact (fits_iff_not_conflict _).1 (h e he e' he' e' he') (.inl ⟨e, .head _, e', .tail _ (.head _), hc⟩)
  · exact (fits_iff_not_conflict _).1 (h e he e' he' e' he') (.inr (.inl ⟨e, .head _, e', .tail _ (.head _), hc⟩))
  · exact (fits_iff_not_conflict _).1 (h e he e' he' e'' he'') (.inr (.inr ⟨e, .head _, e', .tail _ (.head _), e'',
      .tail _ (.tail _ (.head _)), hc⟩))

theorem two_not_enough : ∃ r : List ((Key × ℕ) × Bool), (∀ e₁ ∈ r, ∀ e₂ ∈ r, ∃ O : Org, O.wellFormed = true ∧
    Fits O.atoms [e₁, e₂]) ∧
    ¬ ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms r :=
  ⟨[((.inComponent 0 0, 0), true), ((.inComponent 0 1, 0), true), ((.inComponent 0 2, 0), true)],
    by simp only [fits_iff_not_conflict]; decide, by rw [fits_iff_not_conflict]; decide⟩

theorem fits_iff_two_bearers (r : List ((Key × ℕ) × Bool)) : (∃ O : Org, O.wellFormed = true ∧ Fits O.atoms r) ↔
    ∀ X b b', ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms (r.filter fun e => e.1.1.whole = X ∧ (e.1.2 = b ∨
      e.1.2 = b')) := by
  refine ⟨fun ⟨O, hO, h⟩ X b b' => ⟨O, hO, fun e he => h e (List.mem_of_mem_filter he)⟩, fun h => ?_⟩
  refine ((exists_fits_iff r 0).2 ⟨fun X b => (h X b b).imp fun O h => ⟨h.1, fun e he => h.2 e (by simpa using he)⟩,
    ?_⟩).imp fun _ h => ⟨h.1, h.2.2⟩
  · rintro ⟨X, c, b, b', hm, hc⟩
    obtain ⟨O, hO, h⟩ := h X b b'
    exact ((organizational_atoms hO).components X ⟨c, b', (h _ (List.mem_filter.2 ⟨hc,
      by simp [Key.whole]⟩)).2 rfl⟩ b).1
      ((h _ (List.mem_filter.2 ⟨hm, by simp [Key.whole]⟩)).2 rfl)

end Cascade.Organization.Supplier.OneBearerLaws
