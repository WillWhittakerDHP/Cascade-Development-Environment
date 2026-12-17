import Organization.Perspectives
import Cascade.Org

/-! Retrospective comparisons of November 27's joint organization with the
adopted class-cell semantics. The placement calculations below are self-contained.
The finite edge example uses the adopted organization reader. -/
namespace JointOrganizationRecovery
open Cascade Cascade.PriorArt.Harel Organization.Perspectives

variable {P B : Type} {C : P → Type}

/-- Exactly the class readouts realizable by one optional place per bearer and perspective. -/
theorem optional_places_iff
    (cls : (p : P) → B → C p → Prop) :
    (∃ loc : (p : P) → B → Option (C p), ∀ p b c,
      SetMeans (CellOrg cls) (cellModel cls) (.cls p c) (.atom b) ↔ loc p b = some c) ↔
    (∀ p b c d, cls p b c → cls p b d → c = d) := by
  classical
  constructor
  · rintro ⟨loc, h⟩ p b c d hc hd
    have h1 := (h p b c).mp ((cell_const_iff cls p c b).mpr hc)
    have h2 := (h p b d).mp ((cell_const_iff cls p d b).mpr hd)
    exact Option.some.inj (h1.symm.trans h2)
  · intro uniq
    let loc (p : P) (b : B) : Option (C p) :=
      if h : ∃ c, cls p b c then some h.choose else none
    refine ⟨loc, ?_⟩
    intro p b c
    rw [cell_const_iff]
    by_cases h : ∃ c, cls p b c
    · simp [loc, h]
      exact ⟨fun hc => uniq p b _ _ h.choose_spec hc, fun he => he ▸ h.choose_spec⟩
    · have noClass : ¬ cls p b c := fun hc => h ⟨c, hc⟩
      simp [loc, h, noClass]

/-- Two independent atomic blobs, with or without the edge from the occupied one to the other. -/
def sampleOrg (linked : Bool) : Org :=
  ⟨2, FinHigraph.mk' 2 [[], []] [] (if linked then [(0,1)] else []),
    fun x => if x.val = 0 then [7] else []⟩

theorem same_classification_different_reach :
    (sampleOrg false).wellFormed = true ∧ (sampleOrg true).wellFormed = true ∧
    (∀ x : Fin 2, (sampleOrg false).constSet x = (sampleOrg true).constSet x) ∧
    (7 ∉ (sampleOrg false).reachSet (1 : Fin 2) 1) ∧ 7 ∈ (sampleOrg true).reachSet (1 : Fin 2) 1 := by
  unfold sampleOrg
  decide

variable {L : Type}

/-- Erase positions for bearers outside the given existence mask. -/
def erase (alive : B → Bool) (p : B → Option L) (b : B) : Option L :=
  if alive b then p b else none

def compatible (alive : B → Bool) (p : B → Option L) : Prop :=
  ∀ b, alive b = false → p b = none

theorem effective_image_iff_erase_closed (A : Set (B → Option L)) (alive : B → Bool) :
    erase alive '' A = {p | p ∈ A ∧ compatible alive p} ↔
    ∀ p ∈ A, erase alive p ∈ A := by
  constructor
  · intro h p hp
    have hm : erase alive p ∈ erase alive '' A := ⟨p, hp, rfl⟩
    rw [h] at hm
    exact hm.1
  · intro closed
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨closed q hq, fun b hb => by simp [erase, hb]⟩
    · rintro ⟨hp, hc⟩
      refine ⟨p, hp, funext fun b => ?_⟩
      cases e : alive b with
      | false => simp [erase, e, hc b e]
      | true => simp [erase, e]

/-- Every bearer has an attainable absence from placement in some admitted row. -/
def exclusiveRows : Set (Bool → Option Unit) :=
  {p | ∃ k : Bool, p = fun b => if b = k then some () else none}

theorem attainable_absence_is_insufficient :
    (∀ b, ∃ p ∈ exclusiveRows, p b = none) ∧
    exclusiveRows.Nonempty ∧
    ¬ ∃ p ∈ exclusiveRows, compatible (fun _ => false) p := by
  constructor
  · intro b
    exact ⟨_, ⟨!b, rfl⟩, by cases b <;> decide⟩
  · constructor
    · exact ⟨_, ⟨true, rfl⟩⟩
    · rintro ⟨p, ⟨k, rfl⟩, hp⟩
      have := hp k rfl
      simp at this

end JointOrganizationRecovery
