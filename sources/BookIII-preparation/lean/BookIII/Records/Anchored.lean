import BookIII.Records.Regressions

/-!
# BookIII.Records.Anchored — clauses anchored at occurrences

The four additional forms constrain the interval between two occurrences, the state after a named
occurrence, coverage between two occurrences, and the absence of a kind of occurrence in a window.
`asat_base_iff` recovers satisfaction of the original eight forms. The switch model separates an
interval constraint from absolute dates and tests the three remaining forms. These results leave
episode aggregates, evidentiary standing and a clock known only up to a shift open. The locality
theorem for the original clauses has not been established here for the extension.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Record.Anchored

open ASIMath ASIMath.Inquiry Cascade.Answer Cascade.Family Cascade.History Cascade.Record

/-- **The extended clauses.**  `base` carries the eight forms unchanged. -/
inductive AClause (N O V : Type) where
  | base (cl : Clause N O V)
  /-- The time from `n` to `m` lies in `I`. -/
  | gap (n m : N) (I : Set ℝ)
  /-- The present just after occurrence `n` satisfies `P`. -/
  | stateAfter (n : N) (P : V → Prop)
  /-- Every occurrence strictly between `n` and `m` is named in `L`. -/
  | onlyBetween (n m : N) (L : List N)
  /-- No occurrence of a kind in `K` has valid time in `S`. -/
  | noneOfKind (K : Set O) (S : Set ℝ)

section Semantics
variable {N O V : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {a c : ℝ}

/-- The meaning of an extended clause. -/
def AClause.Holds (h : HistCase D Ev a c) (w : N → ℕ) : AClause N O V → Prop
  | .base cl => cl.Holds h w
  | .gap n m I => ∃ e e', h.ops[w n]? = some e ∧ h.ops[w m]? = some e' ∧ e'.1 - e.1 ∈ I
  | .stateAfter n P => ∃ s, h.hist.stepList[w n]? = some s ∧ P s.post
  | .onlyBetween n m L => ∀ i : ℕ, w n < i → i < w m → ∃ l ∈ L, w l = i
  | .noneOfKind K S => ∀ e ∈ h.ops, e.1 ∈ S → e.2 ∉ K

/-- Satisfaction of an extended report: one assignment for all clauses. -/
def ASat (R : List (AClause N O V)) (h : HistCase D Ev a c) : Prop := ∃ w : N → ℕ, ∀ cl ∈ R, cl.Holds h w

/-- **The extension is conservative.** -/
theorem asat_base_iff (R : Report N O V) (h : HistCase D Ev a c) : ASat (R.map AClause.base) h ↔ Sat R h := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun cl hcl => hw (AClause.base cl) (List.mem_map_of_mem hcl)⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun acl hacl => ?_⟩
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hacl
    exact hw cl hcl

end Semantics

namespace Switch

open Cascade.Record.Switch

/-- "An onset, and a loss exactly `δ` later" — no date. -/
def lossAfter (δ : ℝ) : List (AClause ℕ SOp Bool) :=
  [AClause.base (Clause.occ 0 {e | e.2 = SOp.on}), AClause.base (Clause.occ 1 {e | e.2 = SOp.off}),
    AClause.gap 0 1 {δ}]

/-- **A duration without a date**: the report admits the pulse of length `δ` starting at every `s`. -/
theorem gap_admits_every_date {s δ : ℝ} (h0 : 0 ≤ s) (hδ : 0 ≤ δ) (h6 : s + δ ≤ 6) :
    ASat (lossAfter δ) (pulse s (s + δ) h0 (by linarith) h6) := by
  refine ⟨fun n => n, fun cl hcl => ?_⟩
  simp only [lossAfter, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact ⟨(s, SOp.on), rfl, rfl⟩
  · exact ⟨(s + δ, SOp.off), rfl, rfl⟩
  · exact ⟨(s, SOp.on), (s + δ, SOp.off), rfl, rfl, by show s + δ - s = δ; ring⟩

/-- **Any dated encoding excludes what the record allows.**  The exact stamped report "onset at 0, loss at 1"
is satisfied by the pulse starting at 0 and not by the pulse of the same length starting at 1. -/
theorem dated_encoding_excludes_shift :
    Sat (exactReport [((0 : ℝ), SOp.on), (1, SOp.off)] : Report ℕ SOp Bool)
        (pulse 0 1 (le_refl _) (by norm_num) (by norm_num)) ∧
      ¬ Sat (exactReport [((0 : ℝ), SOp.on), (1, SOp.off)] : Report ℕ SOp Bool)
        (pulse 1 2 (by norm_num) (by norm_num) (by norm_num)) := by
  constructor
  · exact (sat_exactReport_iff _ _).2 rfl
  · intro hs
    have e : [((0 : ℝ), SOp.on), (1, SOp.off)] = [((1 : ℝ), SOp.on), (2, SOp.off)] := (sat_exactReport_iff _ _).1 hs
    have h01 : (0 : ℝ) = 1 := (Prod.mk.inj (List.cons.inj e).1).1
    norm_num at h01

/-- "Two onsets, at 1 and at 5, with only the occurrences named in `L` between them." -/
def betweenOnsets (L : List ℕ) : List (AClause ℕ SOp Bool) :=
  [AClause.base (Clause.occ 0 {((1 : ℝ), SOp.on)}), AClause.base (Clause.occ 1 {((5 : ℝ), SOp.on)}),
    AClause.base (Clause.occ 2 {e | e.2 = SOp.off}), AClause.onlyBetween 0 1 L]

theorem pos_of_stamp {i : ℕ} {t : ℝ} {o : SOp} (h : twoOn.ops[i]? = some (t, o)) :
    (i = 0 ∧ t = 1) ∨ (i = 1 ∧ t = 2) ∨ (i = 2 ∧ t = 5) := by
  rw [show twoOn.ops = _ from twoOn_ops] at h
  match i, h with
  | 0, h => exact Or.inl ⟨rfl, ((Prod.mk.inj (Option.some.inj h)).1).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, ((Prod.mk.inj (Option.some.inj h)).1).symm⟩)
  | 2, h => exact Or.inr (Or.inr ⟨rfl, ((Prod.mk.inj (Option.some.inj h)).1).symm⟩)
  | n + 3, h => exact absurd h (by simp)

/-- **Coverage between two named occurrences.**  On the history with onsets at 1 and 5 and a loss at 2:
"nothing between the onsets" fails, "nothing but the named loss" holds. -/
theorem only_between_separates : ¬ ASat (betweenOnsets []) twoOn ∧ ASat (betweenOnsets [2]) twoOn := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨e0, h0, he0⟩ := hw (AClause.base (Clause.occ 0 {((1 : ℝ), SOp.on)})) (by simp [betweenOnsets])
    obtain ⟨e1, h1, he1⟩ := hw (AClause.base (Clause.occ 1 {((5 : ℝ), SOp.on)})) (by simp [betweenOnsets])
    have hb := hw (AClause.onlyBetween 0 1 []) (by simp [betweenOnsets])
    have he0' : e0 = ((1 : ℝ), SOp.on) := he0
    have he1' : e1 = ((5 : ℝ), SOp.on) := he1
    subst he0' he1'
    have w0 : w 0 = 0 := by
      rcases pos_of_stamp h0 with ⟨hi, -⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · exact hi
      · norm_num at ht
      · norm_num at ht
    have w1 : w 1 = 2 := by
      rcases pos_of_stamp h1 with ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨hi, -⟩
      · norm_num at ht
      · norm_num at ht
      · exact hi
    obtain ⟨l, hl, -⟩ := hb 1 (by omega) (by omega)
    exact absurd hl List.not_mem_nil
  · refine ⟨fun n => if n = 0 then 0 else if n = 1 then 2 else 1, fun cl hcl => ?_⟩
    simp only [betweenOnsets, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl
    · exact ⟨(1, SOp.on), rfl, rfl⟩
    · exact ⟨(5, SOp.on), rfl, rfl⟩
    · exact ⟨(2, SOp.off), rfl, rfl⟩
    · intro i h1 h2
      have h1' : 0 < i := h1
      have h2' : i < 2 := h2
      exact ⟨2, by simp, by show (1 : ℕ) = i; omega⟩

/-- **A reading attached to an occurrence**: just after the onset the channel is on, at whatever time the
onset was. -/
theorem state_after_onset (τ : ℝ) (h0 : 0 ≤ τ) (h6 : τ ≤ 6) :
    ASat ([AClause.base (Clause.occ 0 {e | e.2 = SOp.on}), AClause.stateAfter 0 On] : List (AClause ℕ SOp Bool))
      (onAt τ h0 h6) := by
  refine ⟨fun _ => 0, fun cl hcl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact ⟨(τ, SOp.on), rfl, rfl⟩
  · exact ⟨⟨τ, SOp.on, false, true⟩, rfl, rfl⟩

/-- **Absence of a kind of occurrence in a window**: "no loss during `[0, 6]`" is satisfied by a single onset
and not by a pulse. -/
theorem none_of_kind_separates :
    ASat ([AClause.noneOfKind {SOp.off} (Set.Icc 0 6)] : List (AClause ℕ SOp Bool))
        (onAt 3 (by norm_num) (by norm_num)) ∧
      ¬ ASat ([AClause.noneOfKind {SOp.off} (Set.Icc 0 6)] : List (AClause ℕ SOp Bool))
        (pulse 3 4 (by norm_num) (by norm_num) (by norm_num)) := by
  constructor
  · refine ⟨fun _ => 0, fun cl hcl => ?_⟩
    rw [List.mem_singleton.1 hcl]
    intro e he _ hk
    have he' : e = ((3 : ℝ), SOp.on) := by simpa [onAt_ops] using he
    rw [he'] at hk
    exact absurd (hk : SOp.on = SOp.off) (by decide)
  · rintro ⟨w, hw⟩
    have := hw (AClause.noneOfKind {SOp.off} (Set.Icc 0 6)) (by simp) ((4 : ℝ), SOp.off)
      (by show ((4 : ℝ), SOp.off) ∈ [((3 : ℝ), SOp.on), (4, SOp.off)]; simp)
      ⟨by show (0 : ℝ) ≤ 4; norm_num, by show (4 : ℝ) ≤ 6; norm_num⟩
    exact this rfl

end Switch

end Cascade.Record.Anchored
