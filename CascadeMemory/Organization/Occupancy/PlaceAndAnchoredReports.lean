import Cascade.Reorganization
import CascadeMemory.Organization.Occupancy.Attribution

/-!
# The furnace reports as attributions through occupancy

One report about the furnace's place, or about the old furnace, read in the organization that holds before or after the
replacement: the admissible assignments of the reported condition are exactly those that the attribution model admits,
through the history frozen at the time of the query for the report about the place (`place_report_iff`), and through the
replacement history itself for the report about the old furnace, if it is dated before the replacement
(`anchored_report_iff`).  With `ref_occupant` these give `Cascade.location_report_follows_place` and
`Cascade.anchored_report_stays`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Attribution

variable {T : Type*} [LinearOrder T]

/-- The furnace's organization at `t`, when the furnace `0` is replaced by `4` at `d`. -/
def furnaceAt (d t : T) : Org := if t < d then O1 else O3

theorem furnaceAt_place (d t : T) : (furnaceAt d t).wellFormed = true ∧
    ∃ h : 1 < (furnaceAt d t).n, (furnaceAt d t).constSet ⟨1, h⟩ = [repl 0 4 d t] := by
  by_cases h : t < d
  · rw [show furnaceAt d t = O1 from if_pos h, show repl 0 4 d t = 0 from if_pos h]
    exact ⟨furnace_checks.1, by decide, by decide⟩
  · rw [show furnaceAt d t = O3 from if_neg h, show repl 0 4 d t = 4 from if_neg h]
    exact ⟨furnace_checks.2.2.2, by decide, by decide⟩

theorem ref_occupant {d t : T} {desc : ℕ} {W : World} (h : Admissible (Ifur (furnaceAt d t) desc) W) :
    W.ref 0 = some (repl 0 4 d t) := by
  obtain ⟨hw, h1, e⟩ := furnaceAt_place d t
  obtain ⟨b, hb, hm⟩ := const1 _ hw h1 desc W h
  rw [e, List.mem_singleton] at hm
  exact hm ▸ hb

/-- The situation in which description `0` refers to the occupant at `t`, description `1` to the old furnace, and `c` is
the reported condition. -/
def furnaceWorld (d t : T) (c : ℕ → Bool) : World :=
  ⟨fun i => if i = 0 then some (repl 0 4 d t) else if i = 1 then some 0 else none, fun _ => true, fun _ => c⟩

theorem furnaceWorld_admissible {d t : T} {desc : ℕ} {c : ℕ → Bool}
    (hc : reportHolds (furnaceWorld d t c) ⟨0, desc, 0, true⟩ .strict) :
    Admissible (Ifur (furnaceAt d t) desc) (furnaceWorld d t c) := by
  obtain ⟨hw, h1, e⟩ := furnaceAt_place d t
  refine ⟨fun i => ?_, fun _ _ _ _ => rfl, fun φ hφ => ?_, fun r hr => ?_⟩
  · rcases i with _ | _ | i <;> simp [furnaceWorld, Input.candOf, Ifur, repl]
    exact lt_or_ge t d
  · obtain rfl := List.mem_singleton.1 hφ
    simp only [fsem, Tm.eval]
    exact ⟨_, rfl, h1, (Org.mem_constSet _ (Org.acyclic_of_wellFormed _ hw) _ _).1 (by simp [Ifur, e])⟩
  · obtain rfl := List.mem_singleton.1 hr
    exact hc

theorem place_report_iff (d t t₀ : T) (c : ℕ → Bool) :
    (∃ W, Admissible (Ifur (furnaceAt d t) 0) W ∧ W.val 0 = c) ↔
      AdmittedOcc (fun _ => repl 0 4 d t) [⟨t₀, true⟩] c := by
  constructor
  · rintro ⟨W, h, rfl⟩
    simpa [Ifur, Input.policyOf, reportHolds, ref_occupant h, AdmittedOcc, occBearer] using
      h.rep _ (List.mem_singleton_self _)
  · exact fun h => ⟨_, furnaceWorld_admissible (by
      simpa [furnaceWorld, reportHolds, AdmittedOcc, occBearer] using h), rfl⟩

theorem anchored_report_iff {d t₀ : T} (h₀ : t₀ < d) (t : T) (c : ℕ → Bool) :
    (∃ W, Admissible (Ifur (furnaceAt d t) 1) W ∧ W.val 0 = c) ↔ AdmittedOcc (repl 0 4 d) [⟨t₀, true⟩] c := by
  constructor
  · rintro ⟨W, h, rfl⟩
    have h1 := h.dom 1
    simp [Input.candOf, Ifur] at h1
    simpa [Ifur, Input.policyOf, reportHolds, h1, AdmittedOcc, occBearer, repl, h₀] using
      h.rep _ (List.mem_singleton_self _)
  · exact fun h => ⟨_, furnaceWorld_admissible (by
      simpa [furnaceWorld, reportHolds, AdmittedOcc, occBearer, repl, h₀] using h), rfl⟩

end Cascade.Organization.Occupancy.Attribution
