import Cascade.Support
import CascadeMemory.Withdrawal.Resolution

/-!
# Withdrawal · a finite example: a shower leak and six premises

A situation says how a shower leaks, if it does, and which of three conditions of observation hold.  Six premises are in
the catalogue.  An immediate leak is excluded, by exactly three supports (`supports_immediate_iff`); a slow leak by one
(`supports_slow_iff`); a leak only under load by none (`none_loadOnly_open` in `ShowerVariants`).  Crossing off a leak
is acceptable where the leak is another, and a premise set warrants it exactly when it excludes that leak
(`crossOff_iff`).

The laws of the model are stipulated: fresh moisture appears during the test exactly for an `immediate` leak; it is seen
exactly when it appears, the area was watched and moisture there is visible; a sensitive meter reads wet exactly when it
appears; the area is wet the next day exactly for an `immediate` or a `slow` leak.
-/

namespace Cascade.Withdrawal.Examples.ShowerStain
open Cascade.Support

/-- How the shower leaks, if it does; `loadOnly` is a leak only with weight on the base.  The four cases are stipulated
exhaustive and exclusive. -/
inductive Leak | none | immediate | loadOnly | slow
  deriving DecidableEq, Repr

/-- A situation: the leak, and the three conditions the observations depend on. -/
structure Sit where
  leak : Leak
  watched : Bool
  visible : Bool
  sensitive : Bool
  deriving DecidableEq, Repr

/-- Fresh moisture appears during the brief unloaded test. -/
def Sit.moist (m : Sit) : Bool := m.leak == .immediate
/-- Fresh moisture was seen. -/
def Sit.seen (m : Sit) : Bool := m.moist && m.watched && m.visible
/-- The meter read wet after the test. -/
def Sit.meterWet (m : Sit) : Bool := m.moist && m.sensitive
/-- The area was wet the next day. -/
def Sit.wetNextDay (m : Sit) : Bool := m.leak == .immediate || m.leak == .slow

/-- Every situation of the model. -/
def all : List Sit :=
  [Leak.none, .immediate, .loadOnly, .slow].flatMap fun l =>
    [true, false].flatMap fun w => [true, false].flatMap fun v => [true, false].map fun s => ⟨l, w, v, s⟩

/-- The premises.  `report` says that nothing was seen; that the area was watched and that moisture there is visible are
separate premises. -/
inductive Prem | report | watched | visible | meterDry | meterSensitive | dryNextDay
  deriving DecidableEq, Repr

def prem : Prem → Sit → Bool
  | .report, m => !m.seen
  | .watched, m => m.watched
  | .visible, m => m.visible
  | .meterDry, m => !m.meterWet
  | .meterSensitive, m => m.sensitive
  | .dryNextDay, m => !m.wetNextDay

/-- All six premises. -/
def catalogue : List Prem := [.report, .watched, .visible, .meterDry, .meterSensitive, .dryNextDay]

/-- "The leak is `l`." -/
def isLeak (l : Leak) : Leak → Bool := fun a => a == l

/-- The premises `S` exclude the explanation `l`. -/
abbrev Ex (l : Leak) (S : Set Prem) : Prop :=
  Excludes {m | m ∈ all} (fun p m => prem p m = true) Sit.leak {a | isLeak l a = true} S

/-- `S` is a support, within the catalogue, of the exclusion of `l`. -/
abbrev Sup (l : Leak) (S : Set Prem) : Prop :=
  IsSupport {m | m ∈ all} (fun p m => prem p m = true) Sit.leak {a | isLeak l a = true} {p | p ∈ catalogue} S

theorem catalogue_eq (C : List Prem) (h : ∀ p, p ∈ C) : {p | p ∈ C} = {p | p ∈ catalogue} := by
  ext p; simp only [Set.mem_ofPred_eq]; exact ⟨fun _ => by cases p <;> decide, fun _ => h p⟩

/-! ## The exclusion and its three independent supports -/

theorem immediate_excluded : Ex .immediate {p | p ∈ catalogue} :=
  (excludesB_iff ..).1 (by decide)

theorem support_seen : Sup .immediate {p | p ∈ [Prem.report, .watched, .visible]} := by
  have h := shrink_isSupport all prem Sit.leak (isLeak .immediate)
    (C := [.meterDry, .meterSensitive, .dryNextDay, .report, .watched, .visible]) (by decide)
  rw [catalogue_eq _ (by intro p; cases p <;> decide),
    show shrink _ [] _ = [Prem.report, .watched, .visible] from by decide] at h
  exact h

theorem support_meter : Sup .immediate {p | p ∈ [Prem.meterDry, .meterSensitive]} := by
  have h := shrink_isSupport all prem Sit.leak (isLeak .immediate)
    (C := [.report, .watched, .visible, .dryNextDay, .meterDry, .meterSensitive]) (by decide)
  rw [catalogue_eq _ (by intro p; cases p <;> decide),
    show shrink _ [] _ = [Prem.meterDry, .meterSensitive] from by decide] at h
  exact h

theorem support_nextDay : Sup .immediate {p | p ∈ [Prem.dryNextDay]} := by
  have h := shrink_isSupport all prem Sit.leak (isLeak .immediate) (C := catalogue) (by decide)
  rw [show shrink _ [] _ = [Prem.dryNextDay] from by decide] at h
  exact h

theorem excludes_immediate_iff (S : Set Prem) :
    Ex .immediate S ↔
      {p | p ∈ [Prem.report, .watched, .visible]} ⊆ S ∨ {p | p ∈ [Prem.meterDry, .meterSensitive]} ⊆ S ∨
        {p | p ∈ [Prem.dryNextDay]} ⊆ S := by
  constructor
  · intro h
    by_contra hn
    simp only [not_or] at hn
    obtain ⟨hs, hm, hd⟩ := hn
    have hd' : Prem.dryNextDay ∉ S := fun hp => hd fun p hp' => by
      rw [List.mem_singleton.1 hp']; exact hp
    have hr : Prem.report ∈ S → Prem.watched ∈ S → Prem.visible ∈ S → False := fun h1 h2 h3 =>
      hs fun p hp => by
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
    have hmd : Prem.meterDry ∈ S → Prem.meterSensitive ∈ S → False := fun h1 h2 =>
      hm fun p hp => by
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> assumption
    have key : ∀ w v s : Bool, (Prem.watched ∈ S → w = true) → (Prem.visible ∈ S → v = true) →
        (Prem.meterSensitive ∈ S → s = true) → (Prem.report ∈ S → (w && v) = false) →
        (Prem.meterDry ∈ S → s = false) → False := fun w v s h1 h2 h3 h4 h5 => by
      refine h ⟨.immediate, w, v, s⟩ ⟨by cases w <;> cases v <;> cases s <;> decide, fun p hp => ?_⟩ rfl
      cases w <;> cases v <;> cases s <;> cases p <;>
        first
          | rfl
          | exact absurd hp hd'
          | exact absurd (h1 hp) (by decide)
          | exact absurd (h2 hp) (by decide)
          | exact absurd (h3 hp) (by decide)
          | exact absurd (h4 hp) (by decide)
          | exact absurd (h5 hp) (by decide)
    open Classical in
    exact key (decide (Prem.watched ∈ S)) (decide (Prem.visible ∈ S)) (decide (Prem.meterSensitive ∈ S))
      (fun h => decide_eq_true h) (fun h => decide_eq_true h) (fun h => decide_eq_true h)
      (fun h => by
        by_cases h2 : Prem.watched ∈ S <;> by_cases h3 : Prem.visible ∈ S <;> simp [h2, h3]
        exact hr h h2 h3)
      (fun h => decide_eq_false fun h2 => hmd h h2)
  · rintro (h | h | h)
    · exact support_seen.2.1.mono h
    · exact support_meter.2.1.mono h
    · exact support_nextDay.2.1.mono h

theorem sup_eq_of_subset {l : Leak} {S T : Set Prem} (h : Sup l S) (hT : Ex l T) (hTS : T ⊆ S) : S = T :=
  Set.Subset.antisymm (by by_contra hn; exact h.2.2 T ⟨hTS, hn⟩ hT) hTS

theorem supports_immediate_iff (S : Set Prem) :
    Sup .immediate S ↔
      S = {p | p ∈ [Prem.report, .watched, .visible]} ∨ S = {p | p ∈ [Prem.meterDry, .meterSensitive]} ∨
        S = {p | p ∈ [Prem.dryNextDay]} := by
  constructor
  · intro h
    rcases (excludes_immediate_iff S).1 h.2.1 with hs | hs | hs
    · exact .inl (sup_eq_of_subset h support_seen.2.1 hs)
    · exact .inr (.inl (sup_eq_of_subset h support_meter.2.1 hs))
    · exact .inr (.inr (sup_eq_of_subset h support_nextDay.2.1 hs))
  · rintro (rfl | rfl | rfl)
    exacts [support_seen, support_meter, support_nextDay]

theorem excludes_slow_iff (S : Set Prem) : Ex .slow S ↔ Prem.dryNextDay ∈ S := by
  constructor
  · intro h
    by_contra hd
    refine h ⟨.slow, true, true, true⟩ ⟨by decide, fun p hp => ?_⟩ (by decide)
    cases p <;> first | rfl | exact absurd hp hd
  · intro hd
    exact ((excludesB_iff all prem Sit.leak (isLeak .slow) [.dryNextDay]).1 (by decide)).mono
      fun p hp => by rw [List.mem_singleton.1 hp]; exact hd

theorem supports_slow_iff (S : Set Prem) : Sup .slow S ↔ S = {p | p ∈ [Prem.dryNextDay]} := by
  have hx : Ex .slow {p | p ∈ [Prem.dryNextDay]} := (excludes_slow_iff _).2 (by simp)
  constructor
  · intro h
    exact sup_eq_of_subset h hx fun p hp => by
      rw [List.mem_singleton.1 hp]; exact (excludes_slow_iff S).1 h.2.1
  · rintro rfl
    refine ⟨fun p hp => by rw [List.mem_singleton.1 hp]; decide, hx, fun T hT hxT => hT.2 fun p hp => ?_⟩
    rw [List.mem_singleton.1 hp]; exact (excludes_slow_iff T).1 hxT

/-! ## The demand for one leak to cross off -/

/-- Crossing off `l` is acceptable where the leak is not `l`. -/
def crossOff : Sit → Leak → Prop := fun m l => m.leak ≠ l

theorem crossOff_iff (l : Leak) (S : Set Prem) :
    Warrants crossOff {m | m ∈ all} (fun p m => prem p m = true) l S ↔ Ex l S := by
  constructor
  · intro h m hm hX; exact h m hm (by simpa [isLeak] using hX)
  · intro h m hm hl; exact h m hm (by simp [isLeak, hl])

end Cascade.Withdrawal.Examples.ShowerStain
