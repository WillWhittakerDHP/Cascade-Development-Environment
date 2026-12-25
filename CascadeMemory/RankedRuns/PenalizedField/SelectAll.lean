import CascadeMemory.RankedRuns.PenalizedField.LeastRecord

/-!
# The least record when an emptied field counts as every answer

`field` gives no answer when the penalty leaves nothing of finite cost; `fieldAll` gives every answer then, if there is
a value at all.  Its least record is `SameRecord`, except that tables in which every value has every answer are not
distinguished at all, not even by which values are feasible (`fieldAll_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.PenalizedField

open Set

variable {Q B : Type*}

/-- The answers of the least-cost explanations, those of infinite cost included: when nothing has finite cost, every
answer. -/
def fieldAll (c : Q → B → ℕ∞) (ρ : B → ℕ∞) : Set Q := {q | ∃ b, ∀ q' b', c q b + ρ b ≤ c q' b' + ρ b'}

private lemma fieldAll_of_exists {c : Q → B → ℕ∞} {ρ : B → ℕ∞} (h : ∃ b, Feas c b ∧ ρ b < ⊤) :
    fieldAll c ρ = field c ρ := by
  obtain ⟨b₀, ⟨q₀, h₀⟩, hρ⟩ := h
  exact Set.ext fun q => ⟨fun ⟨b, hb⟩ => ⟨b, (hb q₀ b₀).trans_lt (ENat.add_lt_top.2 ⟨h₀, hρ⟩), hb⟩,
    fun ⟨b, hb⟩ => ⟨b, hb.2⟩⟩

private lemma fieldAll_of_not_exists [Nonempty B] {c : Q → B → ℕ∞} {ρ : B → ℕ∞} (h : ¬ ∃ b, Feas c b ∧ ρ b < ⊤) :
    fieldAll c ρ = univ :=
  eq_univ_of_forall fun q => ⟨Classical.arbitrary B, fun q' b' => by
    rw [not_lt_top_iff.1 fun h' => h ⟨b', ⟨q', (ENat.add_lt_top.1 h').1⟩, (ENat.add_lt_top.1 h').2⟩]
    exact le_top⟩

theorem fieldAll_pt (c : Q → B → ℕ∞) (b : B) : fieldAll c (pt b) = S c b := by
  have := Nonempty.intro b
  by_cases hb : Feas c b
  · rw [fieldAll_of_exists ⟨b, hb, by simp [pt]⟩]
    ext q; simp [mem_field_pt, hb]
  · rw [S_of_not_feas hb, fieldAll_of_not_exists]
    rintro ⟨b', h, h'⟩
    by_cases e : b' = b
    · exact hb (e ▸ h)
    · simp [pt, e] at h'

theorem fieldAll_eq_iff (c c' : Q → B → ℕ∞) :
    (∀ ρ : B → ℕ∞, fieldAll c ρ = fieldAll c' ρ) ↔ (∀ b, S c b = univ ∧ S c' b = univ) ∨ SameRecord c c' := by
  constructor
  · intro H
    have hS (b) : S c b = S c' b := by rw [← fieldAll_pt, ← fieldAll_pt, H]
    by_cases h : ∀ b, S c b = univ
    · exact .inl fun b => ⟨h b, hS b ▸ h b⟩
    push Not at h
    obtain ⟨b₀, h₀⟩ := h
    have key (d d' : Q → B → ℕ∞) (H : ∀ ρ, fieldAll d ρ = fieldAll d' ρ) (hS : ∀ b, S d b = S d' b)
        (h₀ : S d b₀ ≠ univ) (b) (hb : Feas d b) : Feas d' b := by
      by_contra hb'
      obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 h₀
      have f₀ : Feas d b₀ := by_contra fun h => h₀ (S_of_not_feas h)
      have f₀' : Feas d' b₀ := by_contra fun h => h₀ (hS b₀ ▸ S_of_not_feas h)
      have hne : b ≠ b₀ := fun h => hb' (h ▸ f₀')
      have hr : pr b b₀ 0 (m d b).toNat b₀ < ⊤ := by simp [pr, hne.symm]
      have h := H (pr b b₀ 0 (m d b).toNat)
      rw [fieldAll_of_exists ⟨b₀, f₀, hr⟩, fieldAll_of_exists ⟨b₀, f₀', hr⟩] at h
      have e {d : Q → B → ℕ∞} {b} (h : Feas d b) : m d b = (m d b).toNat := (ENat.natCast_toNat (feas_iff.1 h).ne).symm
      have hm : q ∈ field d' (pr b b₀ 0 (m d b).toNat) := h ▸ (mem_field_pr hne (e hb) (e f₀) _ _).2
        (.inl ⟨by rw [hS, S_of_not_feas hb']; trivial, by omega⟩)
      obtain ⟨p, hp, hpS⟩ := mem_field_iff.1 hm
      obtain ⟨h1, h2⟩ := ENat.add_lt_top.1 (show m d' p + _ < ⊤ from hp.1)
      by_cases e₁ : p = b
      · exact hb' (feas_iff.2 (e₁ ▸ h1))
      by_cases e₂ : p = b₀
      · exact hq (hS b₀ ▸ e₂ ▸ hpS)
      · simp [pr, e₁, e₂] at h2
    have hF (b) : Feas c b ↔ Feas c' b :=
      ⟨key c c' H hS h₀ b, key c' c (fun ρ => (H ρ).symm) (fun b => (hS b).symm) (hS b₀ ▸ h₀) b⟩
    refine .inr ((field_eq_iff_sameRecord c c').1 fun ρ => ?_)
    by_cases h : ∃ b, Feas c b ∧ ρ b < ⊤
    · rw [← fieldAll_of_exists h, H, fieldAll_of_exists (by simpa only [← hF] using h)]
    · have none (d : Q → B → ℕ∞) (h : ¬ ∃ b, Feas d b ∧ ρ b < ⊤) : field d ρ = ∅ :=
        eq_empty_of_forall_notMem fun q ⟨b, hb, _⟩ =>
          h ⟨b, ⟨q, (ENat.add_lt_top.1 hb).1⟩, (ENat.add_lt_top.1 hb).2⟩
      rw [none c h, none c' (by simpa only [← hF] using h)]
  · intro H ρ
    rcases isEmpty_or_nonempty B with _ | _
    · ext q; simp [fieldAll]
    rcases H with H | H
    · have all (d : Q → B → ℕ∞) (hd : ∀ b, S d b = univ) : fieldAll d ρ = univ := by
        by_cases h : ∃ b, Feas d b ∧ ρ b < ⊤
        · obtain ⟨b, hb, hρ⟩ := h
          obtain ⟨r, hr⟩ := (RankedRuns.Field.best_nonempty_iff (m d + ρ)).2
            ⟨b, ENat.add_lt_top.2 ⟨feas_iff.1 hb, hρ⟩⟩
          rw [fieldAll_of_exists ⟨b, hb, hρ⟩]
          exact eq_univ_of_forall fun q => mem_field_iff.2 ⟨r, hr, hd r ▸ trivial⟩
        · exact fieldAll_of_not_exists h
      rw [all c fun b => (H b).1, all c' fun b => (H b).2]
    · by_cases h : ∃ b, Feas c b ∧ ρ b < ⊤
      · rw [fieldAll_of_exists h, fieldAll_of_exists (by simpa only [← H.1] using h), field_eq_of_sameRecord H]
      · rw [fieldAll_of_not_exists h, fieldAll_of_not_exists (by simpa only [← H.1] using h)]

end Cascade.RankedRuns.PenalizedField
