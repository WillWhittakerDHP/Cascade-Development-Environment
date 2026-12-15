import Form.JointPotential
import Form.JointPotentialDemo

/-!
# CE-22 — one construction, two parameters: the joint reading spaces of
`Form.JointSlots` and `Form.JointPotential`

Both modules instantiate `Cascade.Answer.Readings.Space` at the same members (`JSit`), the same
readings (slot valuations) and the same answers (`jAnsS`).  This file makes the common
construction explicit as `jSpace J q B W`, with two parameters:

* `B` — the **stratum** on which faithfulness is judged;
* `W` — the **fidelity sites**: at member `s`, the slot instances at which a reading must lie
  within its contract.

`crSpace` is `jSpace Potential Essential` (definitionally, `crSpace_eq_jSpace`); `listedSpace`
agrees on its stratum with `jSpace Base readInsts` (`listedSpace_agreeOn_jSpace`).

Findings formalized here:
1. The stratum parameter is immaterial at the essential sites (release `stratum_insensitive`,
   restated on the grid as `potential_base_grid`), but the site parameter is not:
   `stratum_parameter_insufficient` exhibits a release input whose listed space does not agree on
   its stratum with *any* `jSpace Base W` sharing crSpace's relative readings — so the two
   developments are not one theory "with the stratum as a parameter".
2. Generic forms of results each module proves twice: `Space.exists_adequate_iff_rel`,
   `Space.verdict_of_adequate_rel`, and the comparison principle `Space.adequate_iff_of_repair`, of
   which the release's `crAdequate_iff_listed` is an instance (`crAdequate_iff_listed'`).
3. A procedure-level conservativity the release states only by examples:
   `slotAdequacy_of_listedAdequacy` — whenever the listed procedure answers, the completion-
   relative procedure answers with the same verdict.  The converse fails
   (`listed_refuses_where_slot_answers`, from the release's `idle_routes`).
-/

namespace CE22
open Cascade Cascade.Answer.Readings Form.Joint

/-! ## Generic reading-space lemmas (each module proves an instance of each) -/

namespace Space
variable {X Sig : Type}

/-- **Adequacy with a relative reference reading is invariance**, for any space and any reference
reading `R`.  `Form.Joint.JInput.exists_adequate_iff` and `exists_listedAdequate_iff` are the
instances `R := J.slotSem` at `crSpace` and at `listedSpace`. -/
theorem exists_adequate_iff_rel (S : Cascade.Answer.Readings.Space X Sig Ans) (R : X → Sig) :
    (∃ v, S.Relative R ∧ ∀ M, S.Relative M → S.verdict M = v) ↔ S.Relative R ∧ S.Invariant := by
  constructor
  · rintro ⟨v, hs, h⟩; exact ⟨hs, Cascade.Answer.Readings.Space.invariant_of_verdicts h⟩
  · rintro ⟨hs, hi⟩
    refine ⟨S.verdict R, hs, fun M hM => ?_⟩
    rw [Cascade.Answer.Readings.Space.verdict_of_invariant hi hM,
      Cascade.Answer.Readings.Space.verdict_of_invariant hi hs]

/-- Under adequacy, a relative reference reading has the adequate verdict.  The modules' instances:
`jVerdict_of_adequate`, `jVerdict_of_listedAdequate` (after `jVerdict_eq`, `jVerdict_eq_listed`). -/
theorem verdict_of_adequate_rel (S : Cascade.Answer.Readings.Space X Sig Ans) {R : X → Sig}
    {v : Verdict} (hs : S.Relative R) (h : ∀ M, S.Relative M → S.verdict M = v) : S.verdict R = v :=
  h R hs

/-- **The comparison principle.**  Let `S` be a stricter space than `T`: every `S`-relative reading
is `T`-relative, both give every reading the same field, and every `T`-relative reading can be
*repaired* into an `S`-relative reading with the same field.  Then `S` and `T` certify exactly the
same verdicts.  (`crAdequate_iff_listed` is the instance `S := listedSpace`, `T := crSpace`, with
`repairBy` as the repair; the repair exists only when the supplied meaning is listed-faithful.) -/
theorem adequate_iff_of_repair {S T : Cascade.Answer.Readings.Space X Sig Ans}
    (hrel : ∀ M, S.Relative M → T.Relative M)
    (hfield : ∀ M, S.field M = T.field M)
    (repair : (X → Sig) → (X → Sig))
    (hrep : ∀ M, T.Relative M → S.Relative (repair M))
    (hrepf : ∀ M, S.field (repair M) = T.field M) (v : Verdict) :
    (∀ M, T.Relative M → T.verdict M = v) ↔ (∀ M, S.Relative M → S.verdict M = v) := by
  constructor
  · intro h M hM
    have e : S.verdict M = T.verdict M := by unfold Cascade.Answer.Readings.Space.verdict; rw [hfield]
    rw [e]; exact h M (hrel M hM)
  · intro h M hM
    have e : S.verdict (repair M) = T.verdict M := by
      unfold Cascade.Answer.Readings.Space.verdict; rw [hrepf]
    rw [← e]; exact h _ (hrep M hM)

end Space

/-! ## The common construction -/

/-- **The joint reading space with stratum `B` and fidelity sites `W`.** -/
noncomputable def jSpace (J : JInput) (q : JQ) (B : JSit → Prop)
    (W : JSit → String × List Nat → Prop) :
    Cascade.Answer.Readings.Space JSit (String → List Nat → Prop) Ans where
  base := B
  within := fun s σ => ∀ p, W s p → ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
    (lo.holds J.pres s.G s.v → σ p.1 p.2) ∧ (σ p.1 p.2 → hi.holds J.pres s.G s.v)
  cons := fun s σ => J.ConsUnder s σ
  ans := fun s σ => J.jAnsS s q σ

/-- The sites of the listed standard: the instances the question and the constraints read as
written. -/
def readSites (J : JInput) (q : JQ) : JSit → String × List Nat → Prop :=
  fun s p => p ∈ J.readInsts s.ref q

/-- The sites of the completion-relative standard: the instances essential at the member. -/
def essSites (J : JInput) (q : JQ) : JSit → String × List Nat → Prop :=
  fun s p => J.Essential s q p

variable (J : JInput) (q : JQ)

/-- `crSpace` **is** the common construction at (`Potential`, essential sites). -/
theorem crSpace_eq_jSpace : J.crSpace q = jSpace J q J.Potential (essSites J q) := rfl

/-- `listedSpace` agrees on its stratum with the common construction at (`Base`, read sites).  Its
constraint field is written as the slot constraints only (`slotCons`); on `Base` this is the whole
list (`consUnder_iff_slotCons`), so only the presentation differs. -/
theorem listedSpace_agreeOn_jSpace :
    (J.listedSpace q).AgreeOn (jSpace J q J.Base (readSites J q)) where
  base := fun _ => Iff.rfl
  within := fun _ _ _ => Iff.rfl
  cons := fun s hb σ => (J.consUnder_iff_slotCons hb σ).symm
  ans := fun _ _ _ => rfl

/-- On the grid, the stratum is immaterial at the essential sites: `Base` and `Potential` give the
same relative readings and the same fields (the release's `stratum_insensitive` at `B := Base`). -/
theorem potential_base_grid (M : JSit → String → List Nat → Prop) :
    ((jSpace J q J.Base (essSites J q)).Relative M ↔ (jSpace J q J.Potential (essSites J q)).Relative M) ∧
    (jSpace J q J.Base (essSites J q)).field M = (jSpace J q J.Potential (essSites J q)).field M :=
  J.stratum_insensitive q (fun _ h => J.potential_base h) (fun _ h => ⟨h.dom, h.exist, h.comp, h.rep, h.typ⟩) M

/-- Fidelity sites are monotone: more sites, fewer relative readings (same stratum). -/
theorem relative_mono {B : JSit → Prop} {W W' : JSit → String × List Nat → Prop}
    (hW : ∀ s p, W s p → W' s p) (M : JSit → String → List Nat → Prop)
    (h : (jSpace J q B W').Relative M) : (jSpace J q B W).Relative M :=
  fun s hb p hp lo hi hk => h s hb p (hW s p hp) lo hi hk

/-- Essential sites are read sites (`essential_mem`), so read-site fidelity implies essential-site
fidelity at any stratum. -/
theorem relative_read_to_ess {B : JSit → Prop} (M : JSit → String → List Nat → Prop)
    (h : (jSpace J q B (readSites J q)).Relative M) : (jSpace J q B (essSites J q)).Relative M :=
  relative_mono J q (fun _ _ hp => J.essential_mem hp) M h

/-! ## A stratum parameter does not suffice -/

/-- **The site parameter is material.**  On the release input `JpackT cIdle` with question `qAttr`
the supplied meaning is completion-relative but not listed-relative (release `idle_routes`).  Hence
the listed space agrees on its stratum with **no** space over `Base` whose relative readings are
crSpace's — in particular not with `jSpace Base essSites`.  A theory with the stratum as its only
parameter cannot have both spaces as instances. -/
theorem stratum_parameter_insufficient :
    let J0 := Form.JointPotentialDemo.JpackT Form.JointPotentialDemo.cIdle
    let q0 := Form.JointSlotsDemo.qAttr
    J0.SuppliedRelative q0 ∧ ¬ J0.ListedSuppliedRelative q0 ∧
    ∀ S : Cascade.Answer.Readings.Space JSit (String → List Nat → Prop) Ans,
      (∀ M, S.Relative M ↔ (J0.crSpace q0).Relative M) → ¬ (J0.listedSpace q0).AgreeOn S := by
  intro J0 q0
  obtain ⟨h1, h2, h3⟩ := Form.JointPotentialDemo.idle_routes
  have hrel : J0.SuppliedRelative q0 := (J0.slotAdequacy_sound h2).1
  have hnot : ¬ J0.ListedSuppliedRelative q0 := (J0.listedAdequacy_unfaithful h3).1
  refine ⟨hrel, hnot, fun S hS hag => hnot ?_⟩
  exact (hag.relative_iff _).mpr ((hS _).mpr hrel)

/-- In particular `jSpace Base essSites` (crSpace with the listed stratum) is not the listed
space up to agreement on the stratum. -/
theorem listed_not_base_ess :
    let J0 := Form.JointPotentialDemo.JpackT Form.JointPotentialDemo.cIdle
    let q0 := Form.JointSlotsDemo.qAttr
    ¬ (J0.listedSpace q0).AgreeOn (jSpace J0 q0 J0.Base (essSites J0 q0)) := by
  intro J0 q0
  exact (stratum_parameter_insufficient).2.2 _ (fun M =>
    ((potential_base_grid J0 q0 M).1))

/-! ## The release's conservativity, as an instance of the comparison principle -/

theorem crAdequate_iff_listed' (hl : J.ListedSuppliedRelative q) (v : Verdict) :
    J.CRAdequate q v ↔ J.ListedAdequate q v :=
  Space.adequate_iff_of_repair (fun M h => J.relative_of_listed h) (J.field_listed q)
    (J.repairBy q) (fun M h => J.listed_relative_of_repair hl h) (J.field_repair q) v

/-! ## Procedure-level conservativity -/

/-- **Whenever the listed procedure answers, the completion-relative procedure answers with the same
verdict.** -/
theorem slotAdequacy_of_listedAdequacy {v : Verdict} (h : J.listedAdequacy q = .adequate v) :
    J.slotAdequacy q = .adequate v := by
  obtain ⟨hrel, -, hadq, hv⟩ := J.listedAdequacy_sound h
  have hsup : J.Supplied q := J.listedAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩))
  obtain ⟨hcr, hcrA⟩ := J.listed_conservative hrel hadq
  have hinv : J.CRInvariant q := Cascade.Answer.Readings.Space.invariant_of_verdicts hcrA
  rw [J.slotAdequacy_complete (J.neededSupplied_of_supplied hsup) hcr hinv, hv]

/-- The converse fails: the release input of `idle_routes` is answered by `slotAdequacy` and
refused as unfaithful by `listedAdequacy`. -/
theorem listed_refuses_where_slot_answers :
    ∃ (J : JInput) (q : JQ) (v : Verdict) (ps : List (String × List Nat)),
      J.slotAdequacy q = .adequate v ∧ J.listedAdequacy q = .unfaithful ps :=
  ⟨_, _, _, _, Form.JointPotentialDemo.idle_routes.2.1, Form.JointPotentialDemo.idle_routes.2.2⟩

end CE22
