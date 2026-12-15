import Factor

/-! # CE-22 — the stratum axis moves only the gate; under the listed gate the standards are one -/

namespace CE22
open Cascade Cascade.Answer.Readings Form.Joint

variable (J : JInput) (q : JQ)

/-- At any fidelity sites, the listed and the potential stratum give every reading the same
field: a member of `Base` off `Potential` satisfies the constraints under no reading. -/
theorem field_base_potential (W : JSit → String × List Nat → Prop) (M : JSit → String → List Nat → Prop) :
    (jSpace J q J.Base W).field M = (jSpace J q J.Potential W).field M := by
  ext a
  rw [Cascade.Answer.Readings.Space.field_mem_iff, Cascade.Answer.Readings.Space.field_mem_iff]
  constructor
  · rintro ⟨s, hb, hc, he⟩
    exact ⟨s, (J.potential_iff s).mpr ⟨hb, M s, hc⟩, hc, he⟩
  · rintro ⟨s, hp, hc, he⟩
    exact ⟨s, J.potential_base hp, hc, he⟩

open Classical in
/-- **At any fidelity sites, the stratum changes no certified verdict once a reference reading is
relative on the larger stratum**: `Base` and `Potential` then certify the same verdicts.  The
stratum axis therefore moves only the gate (whether the reference reading counts as faithful). -/
theorem adequate_base_iff_potential (W : JSit → String × List Nat → Prop)
    {R : JSit → String → List Nat → Prop} (hR : (jSpace J q J.Base W).Relative R) (v : Verdict) :
    (∀ M, (jSpace J q J.Potential W).Relative M → (jSpace J q J.Potential W).verdict M = v) ↔
    (∀ M, (jSpace J q J.Base W).Relative M → (jSpace J q J.Base W).verdict M = v) := by
  refine Space.adequate_iff_of_repair (S := jSpace J q J.Base W) (T := jSpace J q J.Potential W)
    (fun _ h s hp => h s (J.potential_base hp)) (field_base_potential J q W)
    (fun M s => if J.Potential s then M s else R s) ?_ ?_ v
  · intro M hM s hb
    by_cases hp : J.Potential s
    · simp only [hp, if_true]; exact hM s hp
    · simp only [hp, if_false]; exact hR s hb
  · intro M
    rw [field_base_potential]
    ext a
    rw [Cascade.Answer.Readings.Space.field_mem_iff, Cascade.Answer.Readings.Space.field_mem_iff]
    constructor
    · rintro ⟨s, hp, hc, he⟩
      simp only [jSpace] at hp
      simp only [jSpace, hp, if_true] at hc he
      exact ⟨s, hp, hc, he⟩
    · rintro ⟨s, hp, hc, he⟩
      simp only [jSpace] at hp
      exact ⟨s, hp, by simpa [jSpace, hp] using hc, by simpa [jSpace, hp] using he⟩

/-- With the supplied meaning listed-faithful, listed invariance is completion-relative
invariance. -/
theorem listedInvariant_iff_crInvariant (hl : J.ListedSuppliedRelative q) :
    J.ListedInvariant q ↔ J.CRInvariant q := by
  have hcr := J.suppliedRelative_of_listed hl
  constructor
  · intro hi
    obtain ⟨v, -, hv⟩ := (J.exists_listedAdequate_iff q).mpr ⟨hl, hi⟩
    exact ((J.exists_adequate_iff q).mp ⟨v, hcr, (J.crAdequate_iff_listed hl v).mpr hv⟩).2
  · intro hi
    obtain ⟨v, -, hv⟩ := (J.exists_adequate_iff q).mpr ⟨hcr, hi⟩
    exact ((J.exists_listedAdequate_iff q).mp ⟨v, hl, (J.crAdequate_iff_listed hl v).mp hv⟩).2

/-- **Where the written supplies are complete and the supplied meaning is listed-faithful, the two
procedures answer on exactly the same inputs, with the same verdict.**  Outside that region the
listed procedure only refuses more (`slotAdequacy_of_listedAdequacy`). -/
theorem listed_slot_same_answers (hsup : J.Supplied q) (hl : J.ListedSuppliedRelative q) (v : Verdict) :
    J.listedAdequacy q = .adequate v ↔ J.slotAdequacy q = .adequate v := by
  constructor
  · exact slotAdequacy_of_listedAdequacy J q
  · intro h
    obtain ⟨-, hinv, -, hv⟩ := J.slotAdequacy_sound h
    rw [J.listedAdequacy_complete hsup hl ((listedInvariant_iff_crInvariant J q hl).mpr hinv), hv]

end CE22
