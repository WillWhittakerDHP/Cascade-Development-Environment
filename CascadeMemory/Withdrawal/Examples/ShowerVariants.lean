import CascadeMemory.Withdrawal.ConditionalReadings
import CascadeMemory.Withdrawal.Examples.ShowerStain

/-!
# Withdrawal · the shower and the stain: what stays open, and changes of the model

In the model of `ShowerStain` the three supports against an immediate leak are disjoint, so no single premise is
essential; the report that nothing was seen excludes no leak by itself (`report_excludes_nothing`); no premise set
excludes "no leak" or a leak only under load (`none_loadOnly_open`).  A premise set resolves the cross-off demand
exactly when it excludes an immediate leak (`resolving_crossOff_iff`), so the minimal resolving sets are the three
supports (`grounds_crossOff_iff`).  One of them, `{dryNextDay}`, is also the only support against a slow leak
(`supports_slow_iff`).

Changes of the model are instances of `ConditionalReadings`, with a test under load among the readings.  Dry readings:
only some are guaranteed to respond (`guaranteed_excludes_iff`); the meter responds only to a large quantity, so that
its support excludes a large immediate leak and not every immediate leak (`threshold_excludes_iff`); other sources may
wet the readings too, which leaves unchanged what excludes a leak of this shower (`otherSources_excludes_iff`).  A wet
loaded test (`loadedWet_excludes_iff`): with the other readings dry and their conditions met, it leaves only a leak
under load if nothing else wets the readings (`loadedWet_leaves_loadOnly`); if some other source can wet the loaded test
and no other reading, "no leak" stays open too (`loadedWet_otherSource`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Examples.ShowerStain
open Cascade.Support

theorem supports_immediate_disjoint {S T : Set Prem} (hS : Sup .immediate S) (hT : Sup .immediate T)
    (h : S ≠ T) : Disjoint S T := by
  rw [supports_immediate_iff] at hS hT
  rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl <;>
    first | exact absurd rfl h | simp [Set.disjoint_left]

theorem not_essential_immediate (p : Prem) :
    ¬ Essential {m | m ∈ all} (fun p m => prem p m = true) Sit.leak {a | isLeak .immediate a = true}
      {p | p ∈ catalogue} p := fun h => by
  have h₁ := h.mem_support support_meter
  have h₂ := h.mem_support support_nextDay
  cases p <;> simp at h₁ h₂

theorem report_excludes_nothing (l : Leak) : ¬ Ex l {Prem.report} := fun h =>
  h ⟨l, false, true, true⟩ ⟨by cases l <;> decide, by rintro _ rfl; cases l <;> rfl⟩ (by simp [isLeak])

theorem none_loadOnly_open {l : Leak} (hl : l = .none ∨ l = .loadOnly) :
    (∀ p, prem p ⟨l, true, true, true⟩ = true) ∧ ∀ S, ¬ Ex l S := by
  have h : ∀ p, prem p ⟨l, true, true, true⟩ = true := by
    rcases hl with rfl | rfl <;> intro p <;> cases p <;> rfl
  exact ⟨h, fun S hS => hS _ ⟨by cases l <;> decide, fun p _ => h p⟩ (by simp [isLeak])⟩

theorem resolving_crossOff_iff (S : Set Prem) :
    S ∈ Resolving crossOff {m | m ∈ all} (fun p m => prem p m = true) ↔ Ex .immediate S := by
  refine ⟨fun ⟨l, h⟩ => ?_, fun h => ⟨_, (crossOff_iff _ S).2 h⟩⟩
  rw [crossOff_iff] at h
  cases l
  · exact absurd h ((none_loadOnly_open (.inl rfl)).2 S)
  · exact h
  · exact absurd h ((none_loadOnly_open (.inr rfl)).2 S)
  · exact (excludes_immediate_iff S).2 (.inr (.inr (by simpa using (excludes_slow_iff S).1 h)))

theorem grounds_crossOff_iff (S : Set Prem) :
    S ∈ Grounds (Resolving crossOff {m | m ∈ all} (fun p m => prem p m = true)) {p | p ∈ catalogue} ↔
      Sup .immediate S := by
  simp only [Grounds, IsGround, Set.mem_ofPred_eq, resolving_crossOff_iff, IsSupport]

/-! ## Changing the model -/

/-- The readings: fresh moisture seen in the test, the meter, the next-day check, and moisture seen in a
test with weight on the base, which is taken to need no condition. -/
inductive Reading | seen | meter | nextDay | loaded

/-- What a dry reading may need: the area watched, moisture there visible, the meter sensitive. -/
inductive Condition | watched | visible | sensitive

/-- The conditions under which each reading responds. -/
def needs : Reading → Set Condition
  | .seen => {.watched, .visible}
  | .meter => {.sensitive}
  | _ => ∅

/-- The leaks that each reading detects. -/
def detects : Reading → Leak → Prop
  | .nextDay, l => l = .immediate ∨ l = .slow
  | .loaded, l => l = .immediate ∨ l = .loadOnly
  | _, l => l = .immediate

theorem guaranteed_excludes_iff (G : Set Reading) (l : Leak) (S : Set (Reading ⊕ Condition)) :
    DryExcludes needs (fun i (x : Leak × Set Reading) => detects i x.1 ∧ (i ∈ G ∨ i ∈ x.2)) {x | x.1 = l} S ↔
      ∃ i ∈ G, detects i l ∧ dryGround needs i ⊆ S := by
  rw [dry_excludes_iff (a := (l, ∅)) rfl (by rintro ⟨_, f⟩ rfl i ⟨h, h' | h'⟩; exacts [⟨h, .inl h'⟩, h'.elim])]
  simp [and_assoc, and_left_comm]

theorem threshold_excludes_iff (S : Set (Reading ⊕ Condition)) :
    let responds := fun i (x : Leak × Bool) => detects i x.1 ∧ (i = .meter → x.2 = true)
    (DryExcludes needs responds {x | x.1 = .immediate} S ↔
        ∃ i ≠ .meter, detects i .immediate ∧ dryGround needs i ⊆ S) ∧
      (DryExcludes needs responds {(.immediate, true)} S ↔
        ∃ i, detects i .immediate ∧ dryGround needs i ⊆ S) := by
  intro responds
  constructor
  · rw [dry_excludes_iff (a := (.immediate, false)) rfl
      (by rintro ⟨_, b⟩ rfl i ⟨h, h'⟩; exact ⟨h, fun e => absurd (h' e) (by decide)⟩)]
    simp [responds, and_assoc, and_left_comm]
  · rw [dry_excludes_iff (a := (.immediate, true)) rfl (by rintro _ rfl i h; exact h)]
    simp [responds]

theorem otherSources_excludes_iff {B : Type} (wets : Reading → B → Prop) {b₀ : B} (h₀ : ∀ i, ¬ wets i b₀)
    (l : Leak) (S : Set (Reading ⊕ Condition)) :
    DryExcludes needs (fun i (x : Leak × B) => detects i x.1 ∨ wets i x.2) {x | x.1 = l} S ↔
      DryExcludes needs detects {l} S := by
  rw [dry_excludes_iff (a := (l, b₀)) rfl (by rintro ⟨_, b⟩ rfl i h; exact .inl (h.resolve_right (h₀ i))),
    dry_excludes_iff (a := l) rfl (by rintro _ rfl i h; exact h)]
  simp [h₀]

theorem loadedWet_excludes_iff {B : Type} (wets : Reading → B → Prop) (l : Leak) (S : Set (Reading ⊕ Condition)) :
    let responds := fun i (x : Leak × B) => detects i x.1 ∨ wets i x.2
    Excludes (observed needs responds {.loaded} ∅) (dryPrem needs responds) Prod.fst {x | x.1 = l} S ↔
      ∀ b, detects .loaded l ∨ wets .loaded b → ∃ i, (detects i l ∨ wets i b) ∧ dryGround needs i ⊆ S := by
  intro responds
  rw [observed_excludes_iff (by simp) (by simp)]
  simp only [Set.biUnion_singleton, show needs .loaded = ∅ from rfl, Set.image_empty, Set.union_empty]
  exact ⟨fun h b hb => h (l, b) rfl (by rintro _ rfl; exact hb), by rintro h ⟨_, b⟩ rfl hb; exact h b (hb _ rfl)⟩

/-- Every reading but the loaded test is dry, and every condition holds. -/
def unloadedDry : Set (Reading ⊕ Condition) := {p | p ≠ .inl .loaded}

theorem dryGround_subset_unloadedDry (i : Reading) : dryGround needs i ⊆ unloadedDry ↔ i ≠ .loaded := by
  simp [dryGround, unloadedDry, Set.subset_def]

theorem loadedWet_leaves_loadOnly (l : Leak) :
    Excludes (observed needs detects {.loaded} ∅) (dryPrem needs detects) Prod.fst {l} unloadedDry ↔
      l ≠ .loadOnly := by
  rw [observed_excludes_iff (by simp) (by simp)]
  simp only [Set.biUnion_singleton, show needs .loaded = ∅ from rfl, Set.image_empty, Set.union_empty]
  simp only [Set.mem_singleton_iff, forall_eq, dryGround_subset_unloadedDry]
  cases l
  · simp [detects]
  · exact iff_of_true (fun _ => ⟨.meter, rfl, by simp⟩) (by simp)
  · refine iff_of_false (fun h => ?_) (by simp)
    obtain ⟨i, hi, hn⟩ := h (.inr rfl)
    cases i <;> simp [detects] at hi hn
  · simp [detects]

theorem loadedWet_otherSource {B : Type} {wets : Reading → B → Prop} {b : B} (hb : ∀ i, wets i b ↔ i = .loaded)
    (l : Leak) :
    let responds := fun i (x : Leak × B) => detects i x.1 ∨ wets i x.2
    Excludes (observed needs responds {.loaded} ∅) (dryPrem needs responds) Prod.fst {x | x.1 = l} unloadedDry ↔
      l = .immediate ∨ l = .slow := by
  intro responds
  refine (loadedWet_excludes_iff wets l unloadedDry).trans ?_
  simp only [dryGround_subset_unloadedDry]
  refine ⟨fun h => ?_, fun h _ _ => ⟨.nextDay, .inl h, by simp⟩⟩
  obtain ⟨i, hi | hi, hn⟩ := h b (.inr ((hb _).2 rfl))
  · cases i <;> simp_all [detects]
  · exact absurd ((hb i).1 hi) hn

end Cascade.Withdrawal.Examples.ShowerStain
