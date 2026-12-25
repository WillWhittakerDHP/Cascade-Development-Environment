import CascadeMemory.RankedRuns.Field.Basic

/-!
# Two reports of a valve: when the present is settled and when the cause is

Valve runs `(h₀, h₁) : Bool × Bool` (`true` = open). Earlier report ψ = 'open at 0' (rejection
cost `eψ`), later report φ = 'shut at 1' (rejection cost `eφ`), staying free, change cost `d`.
An explanation is a run; the falsified reports are forced (the strict
reading, `RankedRuns.Consistent`).
Two questions: the present `h₁`, and the cause (which of four readings).

The present is settled 'shut' iff `min d eψ < eφ` and 'open' iff `eφ < min d eψ` (`settled_shut_iff`,
`settled_open_iff`). The present is a function of the cause (`present_eq_comp`), so a settled cause settles it; it can
be settled and the cause not (`witness_a`), and the past can be settled when neither is (`witness_b`).
-/

namespace Cascade.RankedRuns.Field

namespace TwoReport

open Set

/-- Cost of a run: change cost plus rejection costs of the reports it falsifies. -/
def cost (d eψ eφ : ℕ∞) (h : Bool × Bool) : ℕ∞ :=
  (if h.1 = h.2 then 0 else d) + (if h.1 = true then 0 else eψ) + (if h.2 = false then 0 else eφ)

/-- The four readings of the conflict. -/
inductive Cause | changed | earlierWrong | laterWrong | bothWrong
  deriving DecidableEq

instance : Fintype Cause :=
  ⟨{.changed, .earlierWrong, .laterWrong, .bothWrong}, by intro c; cases c <;> simp⟩

variable (d eψ eφ : ℕ∞)

@[simp] lemma cost_changed : TwoReport.cost d eψ eφ (true, false) = d := by simp [TwoReport.cost]
@[simp] lemma cost_earlierWrong : TwoReport.cost d eψ eφ (false, false) = eψ := by simp [TwoReport.cost]
@[simp] lemma cost_laterWrong : TwoReport.cost d eψ eφ (true, true) = eφ := by simp [TwoReport.cost]
@[simp] lemma cost_bothWrong : TwoReport.cost d eψ eφ (false, true) = d + eψ + eφ := by simp [TwoReport.cost]

/-- The present state. -/
def present (h : Bool × Bool) : Bool := h.2
/-- The past state (equivalently: whether the earlier report is upheld). -/
def past (h : Bool × Bool) : Bool := h.1


/-- The cause question: which reconciliation a run embodies. A bijection `Bool × Bool ≃ Cause`. -/
def cause : Bool × Bool → Cause
  | (true, false) => .changed
  | (false, false) => .earlierWrong
  | (true, true) => .laterWrong
  | (false, true) => .bothWrong

/-- The present as a function of the cause. -/
def presentOf : Cause → Bool
  | .changed => false | .earlierWrong => false | .laterWrong => true | .bothWrong => true

lemma present_eq_comp : present = presentOf ∘ cause := by
  funext h; rcases h with ⟨_ | _, _ | _⟩ <;> rfl

theorem projCost_present_shut : projCost (TwoReport.cost d eψ eφ) present false = min d eψ := by
  apply projCost_eq_of
  · rcases min_choice d eψ with h | h
    · exact ⟨(true, false), rfl, by simp [h]⟩
    · exact ⟨(false, false), rfl, by simp [h]⟩
  · rintro ⟨_ | _, _ | _⟩ hp <;> simp_all [present]

theorem projCost_present_open : projCost (TwoReport.cost d eψ eφ) present true = eφ := by
  apply projCost_eq_of
  · exact ⟨(true, true), rfl, by simp⟩
  · rintro ⟨_ | _, _ | _⟩ hp <;> simp_all [present]

lemma mem_field_bool {E : Type*} {κ : E → ℕ∞} {q : E → Bool} {a : Bool} :
    a ∈ field κ q ↔ projCost κ q a < ⊤ ∧ projCost κ q a ≤ projCost κ q (!a) := by
  rw [mem_field_iff]
  refine and_congr_right fun _ => ⟨fun h => h _, fun h b => ?_⟩
  cases a <;> cases b <;> simp_all

theorem settled_shut_iff : Settled (TwoReport.cost d eψ eφ) present false ↔ min d eψ < eφ := by
  rw [settled_iff, projCost_present_shut]
  constructor
  · rintro ⟨-, h⟩; simpa [projCost_present_open] using h true (by decide)
  · intro h
    refine ⟨h.trans_le le_top, fun b hb => ?_⟩
    cases b
    · exact absurd rfl hb
    · rwa [projCost_present_open]

theorem settled_open_iff : Settled (TwoReport.cost d eψ eφ) present true ↔ eφ < min d eψ := by
  rw [settled_iff, projCost_present_open]
  constructor
  · rintro ⟨-, h⟩; simpa [projCost_present_shut] using h false (by decide)
  · intro h
    refine ⟨h.trans_le le_top, fun b hb => ?_⟩
    cases b
    · rwa [projCost_present_shut]
    · exact absurd rfl hb

theorem field_present_eq_univ_iff :
    field (TwoReport.cost d eψ eφ) present = univ ↔ min d eψ = eφ ∧ eφ < ⊤ := by
  rw [eq_univ_iff_forall]
  constructor
  · intro h
    have h0 := mem_field_bool.1 (h false)
    have h1 := mem_field_bool.1 (h true)
    simp only [Bool.not_false, Bool.not_true, projCost_present_shut,
      projCost_present_open] at h0 h1
    exact ⟨le_antisymm h0.2 h1.2, h1.1⟩
  · rintro ⟨he, hf⟩ b
    rw [mem_field_bool]
    cases b <;> simp [projCost_present_shut, projCost_present_open, he, hf]

theorem projCost_cause (c : Cause) :
    projCost (TwoReport.cost d eψ eφ) cause c =
      match c with
      | .changed => d | .earlierWrong => eψ | .laterWrong => eφ | .bothWrong => d + eψ + eφ := by
  cases c
  · exact projCost_eq_of ⟨(true, false), rfl, by simp⟩
      (by rintro ⟨_ | _, _ | _⟩ h <;> simp_all [cause])
  · exact projCost_eq_of ⟨(false, false), rfl, by simp⟩
      (by rintro ⟨_ | _, _ | _⟩ h <;> simp_all [cause])
  · exact projCost_eq_of ⟨(true, true), rfl, by simp⟩
      (by rintro ⟨_ | _, _ | _⟩ h <;> simp_all [cause])
  · exact projCost_eq_of ⟨(false, true), rfl, by simp⟩
      (by rintro ⟨_ | _, _ | _⟩ h <;> simp_all [cause])

theorem changed_mem_cause_iff :
    Cause.changed ∈ field (TwoReport.cost d eψ eφ) cause ↔ d < ⊤ ∧ d ≤ eψ ∧ d ≤ eφ := by
  rw [mem_field_iff]
  simp only [projCost_cause]
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, h .earlierWrong, h .laterWrong⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun c => ?_⟩
    cases c
    · exact le_rfl
    · exact h1
    · exact h2
    · exact le_add_right (le_add_right le_rfl)

theorem earlierWrong_mem_cause_iff :
    Cause.earlierWrong ∈ field (TwoReport.cost d eψ eφ) cause ↔ eψ < ⊤ ∧ eψ ≤ d ∧ eψ ≤ eφ := by
  rw [mem_field_iff]
  simp only [projCost_cause]
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, h .changed, h .laterWrong⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun c => ?_⟩
    cases c
    · exact h1
    · exact le_rfl
    · exact h2
    · exact le_add_right (le_add_left le_rfl)

theorem cause_given_shut (h : Settled (TwoReport.cost d eψ eφ) present false) :
    (Cause.changed ∈ field (TwoReport.cost d eψ eφ) cause ↔ d ≤ eψ) ∧
    (Cause.earlierWrong ∈ field (TwoReport.cost d eψ eφ) cause ↔ eψ ≤ d) := by
  rw [settled_shut_iff] at h
  rw [changed_mem_cause_iff, earlierWrong_mem_cause_iff]
  constructor
  · refine ⟨fun h' => h'.2.1, fun hd => ?_⟩
    have : d < eφ := by rwa [min_eq_left hd] at h
    exact ⟨this.trans_le le_top, hd, this.le⟩
  · refine ⟨fun h' => h'.2.1, fun hd => ?_⟩
    have : eψ < eφ := by rwa [min_eq_right hd] at h
    exact ⟨this.trans_le le_top, hd, this.le⟩

theorem witness_a :
    Settled (TwoReport.cost 1 1 2) present false ∧
      field (TwoReport.cost 1 1 2) cause = {Cause.changed, Cause.earlierWrong} := by
  constructor
  · unfold Settled; ext b; rw [mem_field_iff_exists]; simp only [mem_singleton_iff]
    revert b; decide
  · ext c; rw [mem_field_iff_exists]; simp only [mem_insert_iff, mem_singleton_iff]
    revert c; decide

theorem witness_b :
    field (TwoReport.cost 1 2 1) present = univ ∧
      field (TwoReport.cost 1 2 1) cause = {Cause.changed, Cause.laterWrong} ∧
      Settled (TwoReport.cost 1 2 1) past «true» := by
  refine ⟨?_, ?_, ?_⟩
  · ext b; rw [mem_field_iff_exists]; simp only [mem_univ, iff_true]
    revert b; decide
  · ext c; rw [mem_field_iff_exists]; simp only [mem_insert_iff, mem_singleton_iff]
    revert c; decide
  · unfold Settled; ext b; rw [mem_field_iff_exists]; simp only [mem_singleton_iff]
    revert b; decide

end TwoReport

end Cascade.RankedRuns.Field
