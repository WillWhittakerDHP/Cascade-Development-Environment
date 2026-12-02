import Cascade.Assembly
import Mathlib.Tactic.FinCases

/-!
# Organization.Indispensable — when two perspectives, and when shared witnesses, are needed

## 1. Two perspectives that are both needed

The landing case of `Organization.Integrated` uses two perspectives, but the second is eliminable:
one fact about the first perspective replaces it (`Organization.Integrated.cls_eliminable`).  Here
the two perspectives classify the same portions, each with its own supplied information and its own
outside record of one relation occurrence:

* portions: `0 = p₁`, `1 = p₂`, `2 = p₃` of a region, `3 = q` outside; every other number an
  anonymous portion of the region's open interior;
* perspective **A** (`inS`): `p₃ ∉ S`, and the supplied law "the open interior is outside `S`";
  its outside record says the occurrence is a supply connection (`sbit`, assembled by
  `sbit = inS land`);
* perspective **B** (`body`): `p₁` is not of body class; its outside record says the occurrence
  lands on a body portion (`bbit = body land`).

No premise mentions the landing.  **Both together determine it** (`landing_determined`: `p₂`,
with `p₂ ∈ S` and `p₂` of body class derived), every premise is necessary (`drop_*`), and:

**The substitution grammar.**  *Eliminating* a perspective means deleting all of its information
(its classification coordinate, its supplied facts and its outside record) and adding **one fact**
`φ` about what remains.  The fact may be *any* predicate whatever on the other perspective's
classification and record — far more than a single implication or Horn clause — but it may not
mention the landing (that would restate the conclusion), and it must be **entailed** by the full
family (a substitution must be sound).
`eliminate_B`, `eliminate_A`: **under every such substitution the landing stays open**, with
explicit witnesses.  The reason is structural: for each perspective there is a situation of the
full family whose classification-and-record profile coincides with that of a counter-witness, so no
fact about that profile alone can exclude the counter-witness.  `landing_fact_eliminates` shows the
grammar boundary is sharp: one fact *about the landing* (the projection of B's information) does
replace B.  A bundled coordinate with values in `Bool × Bool` is two perspectives, not one.

Distinctions: the question "lands on `p₁`?" is determined **false** (`not_p1`); adding the
supplied B-fact `p₂` not of body class empties the family (**inconsistent**, `inconsistent_empty`);
single deletions leave it **open**.

*Scope.*  The two perspectives here are bare classifications (`ℕ → Bool` predicates) of the
portions; the result is about this family and this substitution grammar, not a general criterion.

## 2. Shared witnesses for overlapping zone records

The generic facts are in `Cascade.Assembly`: one fixed evidence never needs a set-valued interface
(`Cascade.Assembly.single_evidence_single_valued`), and an interface serving every point evidence
exists with single values iff the compatibility is difunctional on the listed parts
(`Cascade.Assembly.serves_points_iff_difunctional`).  Their organizational reading
(`OverlappingZones`): an occurrence's endpoint is recorded by two outside observers, each naming a
zone; zone `0 = {p₁, p₂}`, zone `1 = {p₂, u}` overlap at `p₂`.  The compatibility "the landing
lies in both recorded zones" is not difunctional (`not_difunctional`).  The shared-witness interface
(witnesses = pairs of zones) serves **every** outside evidence through the certified
`Cascade.Assembly.shareRoute` (`route_agrees`); the records "zones 0 and 1" determine `p₂`
(`two_records_determine`), while each single record leaves the landing open
(`first_record_open`, `second_record_open`).  **No single-valued interface serves both of the
overlapping evidences "zones (0,0)" and "zones (0,1)"** (`no_single_valued_for_overlap`): two
evidences already suffice.  The family is finite and the anonymous interior is represented by one
portion `u`: a listed instance, not the open-interior family.
-/

namespace Organization.Indispensable
open Cascade.Answer Cascade.Family

/-! ## 1. Two perspectives -/

/-- Named portions: `0 = p₁`, `1 = p₂`, `2 = p₃`, `3 = q`. -/
abbrev Named (x : ℕ) : Prop := x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3

structure Sit where
  land : ℕ
  inS : ℕ → Bool
  body : ℕ → Bool
  sbit : Bool
  bbit : Bool

abbrev Lic (s : Sit) : Prop := s.land ≠ 3
abbrev CompatA (s : Sit) : Prop := s.sbit = s.inS s.land
abbrev EvA (s : Sit) : Prop := s.sbit = true
abbrev PerspA (s : Sit) : Prop := s.inS 2 = false
abbrev LawA (s : Sit) : Prop := ∀ n, ¬ Named n → s.inS n = false
abbrev CompatB (s : Sit) : Prop := s.bbit = s.body s.land
abbrev EvB (s : Sit) : Prop := s.bbit = true
abbrev PerspB (s : Sit) : Prop := s.body 0 = false

/-- All of perspective A's information. -/
abbrev InfoA (s : Sit) : Prop := CompatA s ∧ EvA s ∧ PerspA s ∧ LawA s
/-- All of perspective B's information. -/
abbrev InfoB (s : Sit) : Prop := CompatB s ∧ EvB s ∧ PerspB s

def Γ : Set Sit := {s | Lic s ∧ InfoA s ∧ InfoB s}

def sOf (l : List ℕ) (x : ℕ) : Bool := decide (x ∈ l)

/-- The base situation: lands on `p₂`; `S = {p₁, p₂}`, body `= {p₂, p₃}`. -/
def base : Sit := ⟨1, sOf [0, 1], sOf [1, 2], true, true⟩

theorem lawA_sOf (l : List ℕ) (hl : ∀ x ∈ l, Named x) : ∀ n, ¬ Named n → sOf l n = false := by
  intro n hn; simp only [sOf, decide_eq_false_iff_not]; exact fun h => hn (hl n h)

theorem base_mem : base ∈ Γ :=
  ⟨by decide, ⟨rfl, rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl, rfl⟩⟩

theorem land_eq {s : Sit} (h : s ∈ Γ) : s.land = 1 := by
  obtain ⟨hl, ⟨hca, hea, hpa, hla⟩, ⟨hcb, heb, hpb⟩⟩ := h
  have hS : s.inS s.land = true := hca ▸ hea
  have hB : s.body s.land = true := hcb ▸ heb
  by_cases hn : Named s.land
  · rcases hn with h | h | h | h
    · rw [h, hpb] at hB; cases hB
    · exact h
    · rw [h, hpa] at hS; cases hS
    · exact absurd h hl
  · rw [hla _ hn] at hS; cases hS

/-- **Both perspectives together determine the landing**, which no premise mentions. -/
theorem landing_determined : Field.Determined Γ Sit.land 1 :=
  ⟨⟨base, base_mem⟩, fun _ h => land_eq h⟩

/-- The question "does it land on `p₁`?" is determined *false* (not open). -/
theorem not_p1 : Field.Determined Γ (fun s => decide (s.land = 0)) false :=
  ⟨⟨base, base_mem⟩, fun s h => by simp [land_eq h]⟩

/-- **Inconsistent supply** empties the family: adding "`p₂` is not of body class". -/
theorem inconsistent_empty : {s | s ∈ Γ ∧ s.body 1 = false} = (∅ : Set Sit) := by
  ext s; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, hb⟩
  have hl := land_eq h
  obtain ⟨-, -, ⟨hcb, heb, -⟩⟩ := h
  have : s.body s.land = true := hcb ▸ heb
  rw [hl, hb] at this; cases this

theorem und {Γ' : Set Sit} {s₁ s₂ : Sit} (h₁ : s₁ ∈ Γ') (h₂ : s₂ ∈ Γ') (hne : s₁.land ≠ s₂.land) :
    Field.Underdetermined Γ' Sit.land := ⟨s₁, h₁, s₂, h₂, hne⟩

/-! ### Every premise is necessary -/

theorem drop_lic : Field.Underdetermined {s | InfoA s ∧ InfoB s} Sit.land :=
  und (s₁ := base) (s₂ := ⟨3, sOf [0, 1, 3], sOf [1, 2, 3], true, true⟩)
    ⟨base_mem.2.1, base_mem.2.2⟩ ⟨⟨rfl, rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl, rfl⟩⟩ (by decide)

theorem drop_compatA :
    Field.Underdetermined {s | Lic s ∧ (EvA s ∧ PerspA s ∧ LawA s) ∧ InfoB s} Sit.land :=
  und (s₁ := base) (s₂ := ⟨2, sOf [0, 1], sOf [1, 2], true, true⟩)
    ⟨by decide, ⟨rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl, rfl⟩⟩
    ⟨by decide, ⟨rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl, rfl⟩⟩ (by decide)

theorem drop_evA :
    Field.Underdetermined {s | Lic s ∧ (CompatA s ∧ PerspA s ∧ LawA s) ∧ InfoB s} Sit.land :=
  und (s₁ := base) (s₂ := ⟨2, sOf [0, 1], sOf [1, 2], false, true⟩)
    ⟨by decide, ⟨rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl, rfl⟩⟩
    ⟨by decide, ⟨rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl, rfl⟩⟩ (by decide)

theorem drop_perspA :
    Field.Underdetermined {s | Lic s ∧ (CompatA s ∧ EvA s ∧ LawA s) ∧ InfoB s} Sit.land :=
  und (s₁ := base) (s₂ := ⟨2, sOf [0, 1, 2], sOf [1, 2], true, true⟩)
    ⟨by decide, ⟨rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl, rfl⟩⟩
    ⟨by decide, ⟨rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl, rfl⟩⟩ (by decide)

/-- Dropping the supplied law about the open interior: an anonymous portion (`7`) in `S` and of
body class receives the landing. -/
theorem drop_lawA :
    Field.Underdetermined {s | Lic s ∧ (CompatA s ∧ EvA s ∧ PerspA s) ∧ InfoB s} Sit.land :=
  und (s₁ := base) (s₂ := ⟨7, sOf [0, 1, 7], sOf [1, 2, 7], true, true⟩)
    ⟨by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ ⟨by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    (by decide)

theorem drop_compatB :
    Field.Underdetermined {s | Lic s ∧ InfoA s ∧ (EvB s ∧ PerspB s)} Sit.land :=
  und (s₁ := base) (s₂ := ⟨0, sOf [0, 1], sOf [1, 2], true, true⟩)
    ⟨by decide, base_mem.2.1, ⟨rfl, rfl⟩⟩ ⟨by decide, ⟨rfl, rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl⟩⟩
    (by decide)

theorem drop_evB :
    Field.Underdetermined {s | Lic s ∧ InfoA s ∧ (CompatB s ∧ PerspB s)} Sit.land :=
  und (s₁ := base) (s₂ := ⟨0, sOf [0, 1], sOf [1, 2], true, false⟩)
    ⟨by decide, base_mem.2.1, ⟨rfl, rfl⟩⟩ ⟨by decide, ⟨rfl, rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl⟩⟩
    (by decide)

theorem drop_perspB :
    Field.Underdetermined {s | Lic s ∧ InfoA s ∧ (CompatB s ∧ EvB s)} Sit.land :=
  und (s₁ := base) (s₂ := ⟨0, sOf [0, 1], sOf [0, 1, 2], true, true⟩)
    ⟨by decide, base_mem.2.1, ⟨rfl, rfl⟩⟩ ⟨by decide, ⟨rfl, rfl, rfl, lawA_sOf _ (by decide)⟩, ⟨rfl, rfl⟩⟩
    (by decide)

/-! ### Neither perspective is eliminable by any sound fact about the other -/

/-- The family with perspective B's information replaced by one fact `φ` about perspective A's
classification and record. -/
def ΓA (φ : (ℕ → Bool) → Bool → Prop) : Set Sit := {s | Lic s ∧ InfoA s ∧ φ s.inS s.sbit}

/-- The family with perspective A's information replaced by one fact `ψ` about perspective B's
classification and record. -/
def ΓB (ψ : (ℕ → Bool) → Bool → Prop) : Set Sit := {s | Lic s ∧ InfoB s ∧ ψ s.body s.bbit}

/-- **Perspective B cannot be eliminated**: for every fact `φ` about A's classification and
record that the full family entails, the landing stays open. -/
theorem eliminate_B (φ : (ℕ → Bool) → Bool → Prop) (hφ : ∀ s ∈ Γ, φ s.inS s.sbit) :
    Field.Underdetermined (ΓA φ) Sit.land := by
  have hb := hφ base base_mem
  refine und (s₁ := base) (s₂ := ⟨0, sOf [0, 1], fun _ => false, true, false⟩)
    ⟨by decide, base_mem.2.1, hb⟩ ⟨by decide, ⟨rfl, rfl, rfl, lawA_sOf _ (by decide)⟩, hb⟩ (by decide)

/-- **Perspective A cannot be eliminated**: for every fact `ψ` about B's classification and
record that the full family entails, the landing stays open. -/
theorem eliminate_A (ψ : (ℕ → Bool) → Bool → Prop) (hψ : ∀ s ∈ Γ, ψ s.body s.bbit) :
    Field.Underdetermined (ΓB ψ) Sit.land := by
  have hb := hψ base base_mem
  refine und (s₁ := base) (s₂ := ⟨2, fun _ => false, sOf [1, 2], false, true⟩)
    ⟨by decide, base_mem.2.2, hb⟩ ⟨by decide, ⟨rfl, rfl, rfl⟩, hb⟩ (by decide)

/-- **Two perspectives are needed**: both together determine the landing,
and neither can be replaced by any entailed fact about the other. -/
theorem two_perspectives_needed :
    Field.Determined Γ Sit.land 1 ∧
      (∀ φ : (ℕ → Bool) → Bool → Prop, (∀ s ∈ Γ, φ s.inS s.sbit) →
        Field.Underdetermined (ΓA φ) Sit.land) ∧
      (∀ ψ : (ℕ → Bool) → Bool → Prop, (∀ s ∈ Γ, ψ s.body s.bbit) →
        Field.Underdetermined (ΓB ψ) Sit.land) :=
  ⟨landing_determined, eliminate_B, eliminate_A⟩

/-- **The grammar boundary is sharp**: one fact about the *landing* — the projection of B's
information, "the landing is a named portion other than `p₁`" — does replace perspective B.
This is why substitution facts may not mention the landing. -/
theorem landing_fact_eliminates :
    (∀ s ∈ Γ, s.land ≠ 0 ∧ Named s.land) ∧
      Field.Determined {s | Lic s ∧ InfoA s ∧ s.land ≠ 0 ∧ Named s.land} Sit.land 1 := by
  refine ⟨fun s h => by rw [land_eq h]; decide, ⟨base, base_mem.1, base_mem.2.1, by decide, by decide⟩,
    fun s h => ?_⟩
  obtain ⟨hl, ⟨hca, hea, hpa, -⟩, h0, hn⟩ := h
  have hS : s.inS s.land = true := hca ▸ hea
  rcases hn with h | h | h | h
  · exact absurd h h0
  · exact h
  · rw [h, hpa] at hS; cases hS
  · exact absurd h hl

/-! ## 2. Shared witnesses -/


namespace OverlappingZones
open Cascade.Assembly Cascade.Listed

/-- Portions: `0 = p₁`, `1 = p₂`, `2 = u` (the anonymous interior's representative).  The outside
point `q` is excluded by licensing and is not an inside part. -/
abbrev Por := Fin 3
/-- Zones `0 = {p₁, p₂}`, `1 = {p₂, u}`. -/
def inZone (x : Por) (z : Fin 2) : Bool := decide ((x = 0 ∧ z = 0) ∨ x = 1 ∨ (x = 2 ∧ z = 1))

/-- Inside parts: the possible landings. -/
def xs : List Por := [0, 1, 2]
/-- Outside parts: the two observers' zone records. -/
def ys : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]

/-- Inside witnesses: the pairs of zones containing the landing. -/
def ι (x : Por) : List (Fin 2 × Fin 2) := ys.filter (fun p => inZone x p.1 && inZone x p.2)
/-- Outside witnesses: the record itself. -/
def κ (y : Fin 2 × Fin 2) : List (Fin 2 × Fin 2) := [y]

/-- The compatibility: the landing lies in both recorded zones. -/
abbrev K (x : Por) (y : Fin 2 × Fin 2) : Prop := inZone x y.1 = true ∧ inZone x y.2 = true

theorem shares_iff_K (x : Por) (y : Fin 2 × Fin 2) : shares ι κ x y = true ↔ K x y := by
  obtain ⟨a, b⟩ := y; revert x a b; decide

/-- The compatibility is not difunctional, hence has no single-interface-value representation. -/
theorem not_difunctional : ¬ Difunctional K := by
  intro h
  have := h 0 1 (0, 0) (0, 1) (by decide) (by decide) (by decide)
  exact absurd this (by decide)

theorem not_eqRep : ¬ EqRep K := fun h => not_difunctional ((eqRep_iff_difunctional K).1 h)

/-- **The shared-witness route is certified for every outside evidence.** -/
theorem route_agrees (o : Fin 2 × Fin 2 → Bool) (q : Por → Por) :
    Agree (shareRoute xs ys ι κ (fun _ => true) o q)
      (eval (shareJoint xs ys ι κ (fun _ => true) o) (fun p => q p.1)) :=
  shareRoute_agree xs ys ι κ _ o q

/-- **Two overlapping records determine the landing `p₂`** … -/
theorem two_records_determine :
    shareRoute xs ys ι κ (fun _ => true) (fun y => decide (y = (0, 1))) id = .determined 1 ∧
      eval (shareJoint xs ys ι κ (fun _ => true) (fun y => decide (y = (0, 1)))) (fun p => p.1) =
        .determined 1 := by
  decide

/-- … while the first record alone (zone `0`) leaves it open … -/
theorem first_record_open :
    shareRoute xs ys ι κ (fun _ => true) (fun y => decide (y.1 = 0)) id = .underdetermined [0, 1] := by
  decide

/-- … and so does the second record alone (zone `1`). -/
theorem second_record_open :
    shareRoute xs ys ι κ (fun _ => true) (fun y => decide (y.2 = 1)) id = .underdetermined [1, 2] := by
  decide

/-- **No single-valued interface serves the two overlapping evidences** "both records name zone
`0`" and "the records name zones `0` and `1`": whatever the interface type and readouts, the
single-valued route has the wrong survivors for one of them. -/
theorem no_single_valued_for_overlap {I : Type} [DecidableEq I] (α : Por → I) (β : Fin 2 × Fin 2 → I) :
    ¬ ((∀ x, x ∈ survivors xs ys α β (fun _ => true) (fun y => decide (y = (0, 0))) ↔
          x ∈ shareSurvivors xs ys ι κ (fun _ => true) (fun y => decide (y = (0, 0)))) ∧
        (∀ x, x ∈ survivors xs ys α β (fun _ => true) (fun y => decide (y = (0, 1))) ↔
          x ∈ shareSurvivors xs ys ι κ (fun _ => true) (fun y => decide (y = (0, 1))))) := by
  rintro ⟨h00, h01⟩
  have s00 : shareSurvivors xs ys ι κ (fun _ => true) (fun y => decide (y = (0, 0))) = [0, 1] := by decide
  have s01 : shareSurvivors xs ys ι κ (fun _ => true) (fun y => decide (y = (0, 1))) = [1] := by decide
  rw [s00] at h00; rw [s01] at h01
  have a0 := ((mem_survivors_point xs ys α β (r := (0, 0)) (by decide) 0).1 ((h00 0).2 (by decide))).2
  have a1 := ((mem_survivors_point xs ys α β (r := (0, 0)) (by decide) 1).1 ((h00 1).2 (by decide))).2
  have b1 := ((mem_survivors_point xs ys α β (r := (0, 1)) (by decide) 1).1 ((h01 1).2 (by decide))).2
  have nb0 : ¬ (0 : Por) ∈ survivors xs ys α β (fun _ => true) (fun y => decide (y = (0, 1))) :=
    fun h => absurd ((h01 0).1 h) (by decide)
  apply nb0
  exact (mem_survivors_point xs ys α β (r := (0, 1)) (by decide) 0).2 ⟨by decide, a0.trans (a1.symm.trans b1)⟩

/-- The modelled cost of the shared-witness route on the inference, against the joint list. -/
theorem cost_instance :
    shareCost xs ys ι κ (fun y => decide (y = (0, 1))) = 11 ∧ jointCost xs ys = 12 := by
  decide

end OverlappingZones

end Organization.Indispensable
