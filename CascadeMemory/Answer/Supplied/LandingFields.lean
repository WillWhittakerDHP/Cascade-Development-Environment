import Cascade.Examples.SuppliedLanding
import CascadeMemory.Organization.ElementField.FieldFormula

/-!
# The landings over a family of suppliers, bearer by bearer

For every selection of premises, the landings admitted over the suppliers within the laws' ranges, the landings
admitted at the union of those suppliers, and the field of an element family whose admissible sets are read from
the ranges are one set, with an explicit description (`landing_tfae`).  So the agreement of the union with the
family is an instance of the field formula: a landing asks for one supplier entry at one bearer, and the union has
each of them.

The least interval of suppliers containing the correlated family `combFamily` is the family with the three laws
deleted, over which the landing is open; over `combFamily` it is determined (`combination_box`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Supplied.LandingFields
open Cascade.Reference Cascade.Supplied Cascade.Examples.SuppliedLanding Cascade.Organization.ElementField

/-- The classifications (in the supply class, in the body class) that the laws allow a bearer. -/
def allowed (P : Premises) (x : ℕ) : Set (Bool × Bool) :=
  {v | (v.1 = true → x ∈ supplyRange P) ∧ (v.2 = true → x ∈ bodyRange P)}

/-- The landings licensed. -/
def licensed (P : Premises) (x : ℕ) : Prop := x ∈ portions ∧ (P.lic = true → x ≠ 3)

/-- What the records require of the classification at the landing: a record counts with its assembly, and the
second one only if the two are of one occurrence. -/
def required (P : Premises) (v : Bool × Bool) : Prop :=
  (P.recA = true ∧ P.asmA = true → v.1 = true) ∧
    (P.ident = true ∧ P.recB = true ∧ P.asmB = true → v.2 = true)

theorem landing_tfae (P : Premises) (x : ℕ) : List.TFAE [
    some x ∈ Field (Adm P) landing,
    ∃ W, AdmissibleA (upper P).toAtoms (input P) W ∧ W.ref 0 = some x,
    x ∈ Field (elementFamily (allowed P) (licensed P) (required P)) Prod.fst,
    licensed P x ∧ (P.recA = true ∧ P.asmA = true → x ∈ supplyRange P) ∧
      (P.ident = true ∧ P.recB = true ∧ P.asmB = true → x ∈ bodyRange P)] := by
  tfae_have 2 → 1 := fun ⟨W, hW, h⟩ => ⟨(_, W), ⟨upper_mem P, hW⟩, h⟩
  tfae_have 1 → 4 := by
    rintro ⟨⟨A, W⟩, ⟨hA, hW⟩, h : W.ref 0 = some x⟩
    obtain ⟨h0, -, hlic, hid, hrA, hrB, haA, haB⟩ := premises_hold hW
    refine ⟨⟨by simpa [h, cands] using h0, fun hl e => hlic hl (e ▸ h)⟩, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
    · have hr := hrA h1
      have ha := fsem_asmA.1 (haA h2)
      simp only [h, Option.some.injEq, exists_eq_left'] at hr ha
      exact family_supply hA (by simpa [hr] using ha)
    · have hi := hid h1
      simp only [h, Option.some.injEq, exists_eq_left'] at hi
      have hr := hrB h2
      have ha := fsem_asmB.1 (haB h3)
      simp only [hi, Option.some.injEq, exists_eq_left'] at hr ha
      exact family_body hA (by simpa [hr] using ha)
  tfae_have 4 → 2 := by
    rintro ⟨⟨hx, hl⟩, hS, hB⟩
    have h1 : 1 ∈ bodyRange P := by simp [bodyRange]
    refine ⟨world x (if P.ident then x else 1) (P.recA || decide (x ∈ supplyRange P))
      (P.recB || decide ((if P.ident then x else 1) ∈ bodyRange P)), world_admissible hx ?_ hl ?_ ?_ ?_ ?_ ?_, rfl⟩
    · split
      exacts [hx, by decide]
    all_goals cases hi : P.ident <;> simp_all [upper, tbl_supply, tbl_body]
  tfae_have 3 ↔ 4 := by
    rw [field_elementFamily _ _ _ fun _ => ⟨(false, false), by simp [allowed]⟩]
    refine and_congr_right fun _ => ⟨fun ⟨v, hv, h⟩ => ⟨fun h1 => hv.1 (h.1 h1), fun h2 => hv.2 (h.2 h2)⟩, fun h => ?_⟩
    exact ⟨(decide (x ∈ supplyRange P), decide (x ∈ bodyRange P)), by simp [allowed], by simpa [required] using h⟩
  tfae_finish

theorem combination_box :
    IsLeast {F | (∃ V : AtomInterval, V.family = F) ∧ combFamily ⊆ F} (family deleteLaws).denote ∧
      LandingOpen deleteLaws ∧ semanticAnswerOver combFamily (input deleteLaws) qLand = .determined .yes := by
  have hr (k b) : (k, b) ∈ classEntries (supplyRange deleteLaws) (bodyRange deleteLaws) ↔
      (k, b) ∈ classEntries portions portions := by
    simp only [mem_classEntries]
    refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_) <;>
      simp [supplyRange, bodyRange, deleteLaws, Premises.full, opt, portions] <;> omega
  refine ⟨⟨⟨⟨_, rfl⟩, fun A hA => mem_family.2 fun k b h => (hr k b).2 (hA.1 k b h)⟩, ?_⟩,
    by rw [LandingOpen, verdict]; rfl, combination_same⟩
  rintro _ ⟨⟨V, rfl⟩, hV⟩ A hA
  refine ⟨fun e he => ?_, fun k b h => ?_⟩
  · have := (hV (tbl_mem_comb (S := []) (B := []) (by simp) (by simp) (by simp))).1 e he
    simp [tbl, classEntries, AtomTable.toAtoms] at this
  · obtain ⟨B, hB, h'⟩ := (combUpper_is_union k b).1 (by
      simpa [combUpper, tbl, AtomTable.toAtoms] using (hr k b).1 (mem_family.1 hA k b h))
    exact (hV hB).2 k b h'

end Cascade.Answer.Supplied.LandingFields
