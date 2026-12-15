import Form.JointPotential
import Form.JointLimits

/-!
# CE-22 — the one construction behind `Form.JointSlots` and `Form.JointPotential`

Both modules build a `Cascade.Answer.Readings.Space` over the same members (`JSit`), the same
readings (`String → List Nat → Prop`), the same answer (`jAnsS`) and, on their strata, the same
constraint condition.  They differ in two parameters:

* `B`, the stratum (`Base` for the listed standard, `Potential` for Book I's);
* `R s p`, the instances at which a reading must respect its contract at `s`
  (`p ∈ readInsts s.ref q` for the listed standard, `Essential s q p` for Book I's).

`spaceOn J B R q` is that construction.  `crSpace` is literally an instance (`crSpace_eq_spaceOn`,
by `rfl`); `listedSpace` agrees with an instance on its stratum (`listedSpace_agreeOn`).

`crAdequate_iff_on` is conservativity proved once, for every `B` between `Potential` and `Frame`
and every `R` containing the essential instances on the potential stratum.  The release's
`crAdequate_iff_listed` is recovered as one instance (`crAdequate_iff_listed'`).
-/

namespace CE22
open Cascade Cascade.Answer.Readings Form Form.Joint Form.Joint.JInput

variable (J : JInput)

/-- A reading lies within the contracts at every instance that `R` requires at `s`. -/
def WithinOn (R : JSit → String × List Nat → Prop) (s : JSit) (σ : String → List Nat → Prop) : Prop :=
  ∀ p, R s p → ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
    (lo.holds J.pres s.G s.v → σ p.1 p.2) ∧ (σ p.1 p.2 → hi.holds J.pres s.G s.v)

/-- **The construction**: the reading space of a joint question with stratum `B` and required
instances `R`. -/
noncomputable def spaceOn (B : JSit → Prop) (R : JSit → String × List Nat → Prop) (q : JQ) :
    Space JSit (String → List Nat → Prop) Ans where
  base := B
  within := fun s σ => WithinOn J R s σ
  cons := fun s σ => J.ConsUnder s σ
  ans := fun s σ => J.jAnsS s q σ

/-- Book I's required instances: the essential ones. -/
def essR (q : JQ) : JSit → String × List Nat → Prop := fun s p => J.Essential s q p

/-- The listed standard's required instances: every instance read as written. -/
def readR (q : JQ) : JSit → String × List Nat → Prop := fun s p => p ∈ J.readInsts s.ref q

/-- `crSpace` is the construction at (`Potential`, essential instances). -/
theorem crSpace_eq_spaceOn (q : JQ) : J.crSpace q = spaceOn J J.Potential (essR J q) q := rfl

/-- `listedSpace` agrees, on its stratum, with the construction at (`Base`, instances read). -/
theorem listedSpace_agreeOn (q : JQ) :
    (J.listedSpace q).AgreeOn (spaceOn J J.Base (readR J q) q) where
  base := fun _ => Iff.rfl
  within := fun _ _ _ => Iff.rfl
  cons := fun _ hb σ => (J.consUnder_iff_slotCons hb σ).symm
  ans := fun _ _ _ => rfl

theorem base_frame {s : JSit} (hb : J.Base s) : J.Frame s :=
  ⟨hb.dom, hb.exist, hb.comp, hb.rep, hb.typ⟩

variable {J}

/-- Fields do not depend on `R`, nor on `B` between `Potential` and `Frame`. -/
theorem field_spaceOn {q : JQ} {B : JSit → Prop} (R : JSit → String × List Nat → Prop)
    (h1 : ∀ s, J.Potential s → B s) (h2 : ∀ s, B s → J.Frame s) (M : JSit → String → List Nat → Prop) :
    (spaceOn J B R q).field M = (J.crSpace q).field M := by
  ext a
  rw [Space.field_mem_iff, Space.field_mem_iff]
  constructor
  · rintro ⟨s, hb, hc, he⟩
    exact ⟨s, ⟨M s, (J.admUnder_frame s _).mpr ⟨h2 s hb, hc⟩⟩, hc, he⟩
  · rintro ⟨s, hp, hc, he⟩; exact ⟨s, h1 s hp, hc, he⟩

/-- A reading relative for `(B, R)` is relative for Book I's space when `R` covers the essential
instances on the potential stratum. -/
theorem relative_cr_of_spaceOn {q : JQ} {B : JSit → Prop} {R : JSit → String × List Nat → Prop}
    (h1 : ∀ s, J.Potential s → B s) (hR : ∀ s, J.Potential s → ∀ p, J.Essential s q p → R s p)
    {M : JSit → String → List Nat → Prop} (hM : (spaceOn J B R q).Relative M) :
    (J.crSpace q).Relative M := by
  intro s hs p hp lo hi hk
  exact hM s (h1 s hs) p (hR s hs p hp) lo hi hk

/-- The repair of a Book I relative reading by the supplied meaning is relative for `(B, R)`
whenever the supplied meaning is. -/
theorem spaceOn_relative_of_repair {q : JQ} {B : JSit → Prop} {R : JSit → String × List Nat → Prop}
    (hl : (spaceOn J B R q).Relative J.slotSem) {M : JSit → String → List Nat → Prop}
    (hM : (J.crSpace q).Relative M) : (spaceOn J B R q).Relative (J.repairBy q M) := by
  intro s hb p hp lo hi hk
  by_cases he : J.Potential s ∧ J.Essential s q p
  · have := hM s he.1 p he.2 lo hi hk
    simpa [repairBy, he] using this
  · have := hl s hb p hp lo hi hk
    simpa [repairBy, he] using this

theorem field_repair_on {q : JQ} {B : JSit → Prop} (R : JSit → String × List Nat → Prop)
    (h1 : ∀ s, J.Potential s → B s) (h2 : ∀ s, B s → J.Frame s) (M : JSit → String → List Nat → Prop) :
    (spaceOn J B R q).field (J.repairBy q M) = (J.crSpace q).field M := by
  rw [field_spaceOn R h1 h2]
  ext a
  rw [Space.field_mem_iff, Space.field_mem_iff]
  have key : ∀ s, J.Potential s → J.SameOut s q (M s) (J.repairBy q M s) := fun s hs =>
    J.sameOut_of_agree_essential (fun p hp => by simp [repairBy, hs, hp])
  constructor
  · rintro ⟨s, hp, hc, he⟩
    have hcm := (key s hp).1.mpr hc
    exact ⟨s, hp, hcm, ((key s hp).2 hcm).trans he⟩
  · rintro ⟨s, hp, hc, he⟩
    exact ⟨s, hp, (key s hp).1.mp hc, ((key s hp).2 hc).symm.trans he⟩

/-- **Conservativity, once for the whole family**: for any stratum `B` between `Potential` and
`Frame` and any required set `R` that contains the essential instances on the potential stratum,
wherever the supplied meaning is relative for `(B, R)`, the `(B, R)` standard and Book I's certify
exactly the same verdicts. -/
theorem crAdequate_iff_on {q : JQ} {B : JSit → Prop} {R : JSit → String × List Nat → Prop}
    (h1 : ∀ s, J.Potential s → B s) (h2 : ∀ s, B s → J.Frame s)
    (hR : ∀ s, J.Potential s → ∀ p, J.Essential s q p → R s p)
    (hl : (spaceOn J B R q).Relative J.slotSem) (v : Verdict) :
    J.CRAdequate q v ↔ ∀ M, (spaceOn J B R q).Relative M → (spaceOn J B R q).verdict M = v := by
  constructor
  · intro h M hM
    have := h M (relative_cr_of_spaceOn h1 hR hM)
    unfold Space.verdict at this ⊢
    rw [field_spaceOn R h1 h2 M]; exact this
  · intro h M hM
    have := h _ (spaceOn_relative_of_repair hl hM)
    unfold Space.verdict at this ⊢
    rw [field_repair_on R h1 h2 M] at this; exact this

/-- The release's `crAdequate_iff_listed`, recovered as the instance `(Base, readInsts)`. -/
theorem crAdequate_iff_listed' {q : JQ} (hl : J.ListedSuppliedRelative q) (v : Verdict) :
    J.CRAdequate q v ↔ J.ListedAdequate q v := by
  have hA := listedSpace_agreeOn J q
  rw [crAdequate_iff_on (B := J.Base) (R := readR J q) (fun _ hs => J.potential_base hs)
    (fun _ hb => base_frame J hb) (fun _ _ _ hp => J.essential_mem hp)
    ((hA.relative_iff _).mp hl) v]
  constructor
  · intro h M hM; rw [hA.verdict_eq]; exact h M ((hA.relative_iff M).mp hM)
  · intro h M hM; rw [← hA.verdict_eq]; exact h M ((hA.relative_iff M).mpr hM)

/-- Book I's own instance of the generic theorem is trivial (`R = essR`, `B = Potential`). -/
theorem crAdequate_iff_self {q : JQ} (hl : J.SuppliedRelative q) (v : Verdict) :
    J.CRAdequate q v ↔ ∀ M, (spaceOn J J.Potential (essR J q) q).Relative M →
      (spaceOn J J.Potential (essR J q) q).verdict M = v :=
  crAdequate_iff_on (fun _ h => h) (fun _ h => J.potential_frame h) (fun _ _ _ h => h) hl v

end CE22
