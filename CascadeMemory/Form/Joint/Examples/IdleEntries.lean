import CascadeMemory.Form.Joint.TypingEntries
import Form.JointPotentialDemo

/-!
# Needed and idle typing entries

Over one input whose type `T` has attribute 0 of one role as sufficient content and of another as necessary content
(`twoRoles`), a question that asks for membership in `T` needs an entry (`membership_question_needs_entry`), and one
without role bindings needs completing: the completion decides the answer (`membership_question_needs_completion`).
With an idle mention of the membership among the constraints (`idleMention`), a question that does not ask for it needs
none, although the constraints as written name one, and supplying it would leave no admissible situation
(`unneeded_entry_changes_verdict`).

A constraint that conditions on a role of the missing entry is equivalent to a plain falsehood as long as the entry is
missing, yet it needs the entry and the falsehood needs nothing (`consEquiv_not_supplyNeeded`).
-/

set_option autoImplicit false

namespace Cascade.Form.Joint.Examples
open _root_.Form.Joint _root_.Form.Joint.JInput _root_.Form.JointSlotsDemo Cascade

/-- Attribute 0 holds of referent 1 and fails of referent 0; it is sufficient for `T` at role 1 and necessary at role
2. -/
def twoRoles : JInput :=
  { pres := Prv, nDesc := 2, cands := [[some 0], [some 1]],
    interp := ⟨[{ name := "T", slots := [1, 2], criteria := [], reqs := [] }], [], []⟩,
    tdefs := [⟨"T", .atom (.attr 0 (.role 2)), .atom (.attr 0 (.role 1))⟩],
    constraints := [.attrIs 0 1 true, .attrIs 0 0 false] }

/-- The same constraints with an idle mention of a membership. -/
def idleMention : JInput :=
  { twoRoles with constraints := .or (.member 0 "T") (.not (.member 0 "T")) :: twoRoles.constraints }

theorem exists_potential {J : JInput} {q : JQ} {v : Verdict} (h : J.slotAdequacy q = .adequate v)
    (hv : v ≠ .noAdmissible) : ∃ s, J.Potential s ∧ J.ConsUnder s (J.slotSem s) := by
  by_contra hno
  push Not at hno
  have := (J.slotAdequacy_sound h).2.2.2
  rw [jVerdict_eq, Cascade.Answer.Readings.Space.verdict_noAdmissible_iff.2 (by
    ext s; simp only [Set.mem_empty_iff_false, iff_false]; exact fun ⟨a, b⟩ => hno s a b)] at this
  exact hv this

theorem membership_question_matters {l : List (ℕ × String × List (ℕ × ℕ))} (hl : l = [] ∨ l = [(0, "T", [])]) :
    MembershipMatters { twoRoles with typing := l } ⟨.tt, .member 0 "T"⟩ 0 "T" := by
  classical
  have h0 : twoRoles.slotAdequacy qTT = .adequate (.determined .yes) := by decide
  obtain ⟨⟨ρ, G, v⟩, hp, hc⟩ := exists_potential h0 (by simp)
  have hf := twoRoles.potential_frame hp
  have hn : ({ twoRoles with typing := l } : JInput).necLf (0, "T", []) = none := rfl
  have hs : ({ twoRoles with typing := l } : JInput).suffLf (0, "T", []) = none := rfl
  have adm (w : ℕ → String → Bool) :
      ({ twoRoles with typing := l } : JInput).AdmUnder ⟨ρ, G, { v with mem := w }⟩ (fun _ _ => False) :=
    ⟨hf.dom, hf.exist, hf.comp, by simp [twoRoles], by
      simpa [ConsUnder, twoRoles, jholdsS] using hc, by
      rcases hl with rfl | rfl
      · simp [typingOK]
      · simp [typingOK, hn, hs]⟩
  have h : ρ 0 = some 0 := by simpa [twoRoles, candOf] using hf.dom 0
  refine ⟨fun _ _ => False,
    ⟨ρ, G, { v with mem := fun b t => decide ((b, t) = (0, "T")) }⟩, ⟨ρ, G, { v with mem := fun _ _ => false }⟩,
    rfl, rfl, rfl, rfl, rfl, fun b t hbt => (decide_eq_false hbt).symm, ?_⟩
  simp only [contribution, adm, if_true]
  simp [jAnsS, jholdsS, h]

theorem membership_question_needs_entry :
    SupplyNeeded twoRoles ⟨.tt, .member 0 "T"⟩ (.typeContent 0 "T") :=
  ⟨0, "T", .inl ⟨by decide, .inl (membership_question_matters (.inl rfl)), by decide⟩⟩

theorem membership_question_needs_completion :
    let J (β : List (ℕ × ℕ)) : JInput := { twoRoles with typing := [(0, "T", β)] }
    let q : JQ := ⟨.tt, .member 0 "T"⟩
    SupplyNeeded (J []) q (.binding 0 "T") ∧ (J [(1, 1), (2, 1)]).slotAdequacy q = .adequate (.determined .yes) ∧
      (J [(1, 0), (2, 0)]).slotAdequacy q = .adequate (.determined .no) :=
  ⟨⟨0, "T", .inr ⟨by decide, .inr ⟨membership_question_matters (.inr rfl), _, List.mem_singleton_self _, rfl, rfl,
    .inl rfl⟩, rfl⟩⟩, by decide, by decide⟩

theorem unneeded_entry_changes_verdict :
    twoRoles.nonSlotNeeds qTT = [] ∧ idleMention.wf = true ∧ idleMention.nonSlotNeeds qTT = [.typeContent 0 "T"] ∧
    (∀ n, ¬ SupplyNeeded idleMention qTT n) ∧ idleMention.jVerdict qTT = .determined .yes ∧
    ∃ e, ({ idleMention with typing := [(0, "T", e)] } : JInput).slotAdequacy qTT = .adequate .noAdmissible := by
  have hc (l) : ({ twoRoles with typing := l } : JInput).ConsEquiv idleMention.constraints := fun s _ σ => by
    simp only [idleMention, List.forall_mem_cons, jholdsS, em, true_and]
  refine ⟨by decide, by decide, by decide, fun n h => ?_, ?_, [(1, 1), (2, 0)], by decide⟩
  · have := ((supplyNeeded_repackage hc n).1 h).mem
    rw [show twoRoles.nonSlotNeeds qTT = [] by decide] at this
    cases this
  · exact (jVerdict_repackage _ (hc []) qTT).trans
      (twoRoles.slotAdequacy_sound (v := .determined .yes) (by decide)).2.2.2.symm

theorem consEquiv_not_supplyNeeded :
    let J : JInput := { twoRoles with constraints := [.role 0 "T" .tt] }
    J.wf = true ∧ J.ConsEquiv [.ff] ∧ SupplyNeeded J qTT (.typeContent 0 "T") ∧
      ∀ n, ¬ SupplyNeeded { J with constraints := [.ff] } qTT n := by
  classical
  intro J
  refine ⟨by decide, fun s _ σ => by simp [J, twoRoles, jholdsS, roleLf, bindingOf], ?_, fun n h => ?_⟩
  · let l : List (ℕ × String × List (ℕ × ℕ)) := [(0, "T", [(1, 1), (2, 1)])]
    let K : JInput := { J with typing := l }
    have h0 : K.slotAdequacy qTT = .adequate (.determined .yes) := by decide
    obtain ⟨s, hp, hc⟩ := exists_potential h0 (by simp)
    have hf := K.potential_frame hp
    refine ⟨0, "T", .inl ⟨by decide, .inr ⟨l, fun b t h => ?_, fun β h => ?_, K.slotSem s, s,
      ⟨hf.dom, hf.exist, hf.comp, hf.rep, by simp [typingOK, J, twoRoles]⟩, hf, ?_⟩, by decide⟩⟩
    · have : ¬ (0 = b ∧ "T" = t) := fun ⟨x, y⟩ => h (by rw [x, y])
      simp only [bindingOf, l, J, twoRoles]
      simpa using this
    · simp [bindingOf, J, twoRoles] at h
    · have a1 : ¬ J.AdmUnder s (K.slotSem s) := fun h => by
        have := h.cons
        simp [J, twoRoles, jholdsS, roleLf, bindingOf] at this
      have a2 : K.AdmUnder s (K.slotSem s) := (K.admUnder_frame _ _).2 ⟨hf, hc⟩
      unfold contribution
      rw [if_neg a1]
      change none ≠ if K.AdmUnder s (K.slotSem s) then _ else _
      rw [if_pos a2]; simp
  · have := h.mem
    rw [show ({ J with constraints := [.ff] } : JInput).nonSlotNeeds qTT = [] by decide] at this
    cases this

end Cascade.Form.Joint.Examples
