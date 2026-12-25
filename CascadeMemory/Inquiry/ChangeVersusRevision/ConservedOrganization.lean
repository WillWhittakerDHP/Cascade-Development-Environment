import CascadeMemory.Inquiry.ChangeVersusRevision.PresentSufficiency
import CascadeMemory.State.Present.Routes

/-!
# Grounds about the past when the organization stays

* When the law keeps a map `org` and nothing else, the present determines the effect of a ground about the past exactly
  when the ground is not free beyond `org` (`present_sufficient_iff_not_freeOf`).  The map is arbitrary.
* For the modes of a fixed arrangement of links (`State.Present.routes_freeOf_iff`), the present determines the
  effect of "`a` was connected to `b`" iff the links do not join `a` to `b`, or `a = b` (`past_route_sufficient_iff`).
* A state that spreads along the links tells, by a dated change, which of two arrangements is in force
  (`Examples.Spread.identifies`).  It does not without the later record, nor when the state may change independently of
  the arrangement; and the two records, read as undated, contradict each other.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

open Relation (ReflTransGen)
open Cascade.Answer
open Reference.Kinds.DegreesOfFreedom (FreeOf freeOf_iff_not_resolves)
open State.Present (Present effective routes_freeOf_iff)

theorem present_sufficient_iff_not_freeOf {W Org : Type} (org : W → Org) (A₀ ψ : Set W) :
    (∀ H H' : Set (W × W), H ⊆ lawful (fun w w' => org w = org w') ∩ before A₀ →
        H' ⊆ lawful (fun w w' => org w = org w') ∩ before A₀ → present H = present H' →
        present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔ ¬ FreeOf A₀ (· ∈ ψ) org := by
  have key := present_sufficient_on_grounds_iff' (fun w w' => org w = org w') A₀ {ψ}
  simp only [Set.mem_singleton_iff, forall_eq] at key
  rw [key, freeOf_iff_not_resolves, not_not]
  exact ⟨fun h w hw v hv e => propext (h v w hw v hv e rfl),
    fun h w' w hw v hv a b => iff_of_eq (h w hw v hv (a.trans b.symm))⟩

theorem past_route_sufficient_iff {N : Type} (L : N → N → Prop) (a b : N) :
    (∀ H H' : Set (Present N × Present N), H ⊆ lawful (fun w w' => w.org = w'.org) ∩ before {p | p.org = ⟨L⟩} →
        H' ⊆ lawful (fun w w' => w.org = w'.org) ∩ before {p | p.org = ⟨L⟩} → present H = present H' →
        present (H ∩ before {p | ReflTransGen (effective p) a b}) =
          present (H' ∩ before {p | ReflTransGen (effective p) a b})) ↔
      (ReflTransGen L a b → a = b) := by
  have key := routes_freeOf_iff L {a} b
  simp only [Set.mem_singleton_iff, exists_eq_left] at key
  rw [present_sufficient_iff_not_freeOf (fun p : Present N => p.org)]
  refine (not_congr key).trans ?_
  rw [not_and, not_not]
  exact forall_congr' fun _ => eq_comm

/-! ## A change that tells the arrangement -/

namespace Examples.Spread

/-- Which link from place `0` is installed (`true`: to `1`, `false`: to `2`), and which places are filled. -/
abbrev Cfg := Bool × (Fin 3 → Bool)

/-- The place the installed link leads to. -/
def target (o : Bool) : Fin 3 := if o then 1 else 2

/-- The arrangement stays, and what is at `0` spreads along the installed link. -/
def spread (w w' : Cfg) : Prop := w' = (w.1, fun n => w.2 n || (w.2 0 && n == target w.1))

/-- The arrangement stays, and the state changes in any way. -/
def anyState (w w' : Cfg) : Prop := w'.1 = w.1

/-- Only place `0` is filled. -/
def onlyZero : Set Cfg := {w | w.2 = fun n => n == 0}

/-- Place `1` is filled. -/
def oneFilled : Set Cfg := {w | w.2 1 = true}

theorem identifies :
    Field.Determined (update spread onlyZero oneFilled) Prod.fst true ∧
      Field.Underdetermined (update spread onlyZero Set.univ) Prod.fst ∧
      Field.Underdetermined (update anyState onlyZero oneFilled) Prod.fst ∧ revise onlyZero oneFilled = ∅ := by
  refine ⟨⟨⟨_, ⟨(true, fun n => n == 0), rfl, rfl⟩, by simp [oneFilled, target]⟩, ?_⟩,
    ⟨_, ⟨⟨(true, fun n => n == 0), rfl, rfl⟩, trivial⟩, _, ⟨⟨(false, fun n => n == 0), rfl, rfl⟩, trivial⟩, by simp⟩,
    ⟨(true, fun _ => true), ⟨⟨(true, fun n => n == 0), rfl, rfl⟩, rfl⟩, (false, fun _ => true),
      ⟨⟨(false, fun n => n == 0), rfl, rfl⟩, rfl⟩, by simp⟩, ?_⟩
  · rintro _ ⟨⟨⟨o, s⟩, hs, rfl⟩, h⟩
    simp only [onlyZero, Set.mem_ofPred_eq] at hs
    subst hs
    cases o
    · simp [oneFilled, target] at h
    · rfl
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨o, s⟩ ⟨hs, h⟩
    simp only [onlyZero, oneFilled, Set.mem_ofPred_eq] at hs h
    subst hs
    simp at h

end Examples.Spread

end Cascade.Inquiry.ChangeVersusRevision
