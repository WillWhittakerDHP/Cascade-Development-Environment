import Cascade.Answer.Readings

/-!
# Which verdict a supplied reading licenses

Several records read under one common reading form one reading space: `cons x σ` asks every record to hold at `x`
under the same `σ`.  A supplied reading licenses a verdict when it is relative and every relative reading gives the
verdict, as in `Form.Joint.JInput.exists_adequate_iff`, here for any reading space with polar answers.  This holds
exactly when the supplied reading is relative, the space is invariant and the reading gives the verdict
(`licensed_iff`).  The relative readings share one verdict exactly when the space is invariant
(`exists_shared_verdict_iff`).

* If no reading is relative, invariance holds vacuously, and nothing is licensed.
* `noAdmissible` is licensed exactly when the supplied reading is relative and the records exclude every member under
  every reading in the contracts (`licensed_noAdmissible_iff`).  If they do so only under the supplied reading, nothing
  is licensed.
* An answer is licensed exactly when the supplied reading is relative, the answer is forced, and no other is possible
  (`licensed_determined_iff`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.Space

variable {X Sig : Type}

/-- The supplied reading `M₀` licenses the verdict `v`: it is relative, and every relative reading gives `v`. -/
def Licensed (S : Space X Sig Ans) (M₀ : X → Sig) (v : Verdict) : Prop :=
  S.Relative M₀ ∧ ∀ M, S.Relative M → S.verdict M = v

variable {S : Space X Sig Ans} {M₀ : X → Sig}

theorem licensed_iff {v : Verdict} :
    S.Licensed M₀ v ↔ S.Relative M₀ ∧ S.Invariant ∧ S.verdict M₀ = v :=
  ⟨fun ⟨h₀, h⟩ => ⟨h₀, invariant_of_verdicts h, h _ h₀⟩,
   fun ⟨h₀, hi, hv⟩ => ⟨h₀, fun M hM => (verdict_congr (hi M M₀ hM h₀)).trans hv⟩⟩

theorem licensed_noAdmissible_iff :
    S.Licensed M₀ .noAdmissible ↔
      S.Relative M₀ ∧ ∀ x, S.base x → ∀ σ, S.within x σ → ¬ S.cons x σ := by
  rw [licensed_iff, verdict_noAdmissible_iff]
  refine and_congr_right fun h₀ => ⟨fun ⟨hi, he⟩ x hb σ hw hc => ?_, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hcy, -⟩ := S.field_mem_iff.1 (mem_of_forced h₀ (invariant_iff.1 hi _ ⟨x, hb, σ, hw, hc, rfl⟩))
    exact (he ▸ (⟨hy, hcy⟩ : y ∈ S.family M₀) : y ∈ (∅ : Set X))
  · exact invariant_iff.2 fun _ ⟨x, hb, σ, hw, hc, _⟩ => (h x hb σ hw hc).elim
  · exact Set.eq_empty_of_forall_notMem fun x hx => h x hx.1 _ (h₀ x hx.1) hx.2

theorem licensed_determined_iff {a : Ans} :
    S.Licensed M₀ (.determined a) ↔ S.Relative M₀ ∧ S.Forced a ∧ ∀ b, S.Possible b → b = a := by
  rw [licensed_iff, verdict_determined_iff]
  refine and_congr_right fun h₀ => ⟨fun ⟨hi, hf⟩ => ?_, fun ⟨hf, hu⟩ => ?_⟩
  · rw [field_eq_possible hi h₀] at hf
    exact ⟨invariant_iff.1 hi a (hf.symm ▸ rfl : a ∈ {b | S.Possible b}), fun b hb => (hf ▸ hb : b ∈ ({a} : Set Ans))⟩
  · exact ⟨invariant_iff.2 fun b hb => hu b hb ▸ hf,
      Set.eq_singleton_iff_unique_mem.2 ⟨mem_of_forced h₀ hf, fun b hb => hu b (possible_of_mem h₀ hb)⟩⟩

theorem exists_shared_verdict_iff :
    (∃ v, ∀ M, S.Relative M → S.verdict M = v) ↔ S.Invariant := by
  constructor
  · rintro ⟨v, h⟩; exact invariant_of_verdicts h
  · intro hi
    by_cases hex : ∃ M, S.Relative M
    · obtain ⟨M0, hM0⟩ := hex
      exact ⟨S.verdict M0, fun M hM => verdict_congr (hi M M0 hM hM0)⟩
    · exact ⟨.noAdmissible, fun M hM => absurd ⟨M, hM⟩ hex⟩

end Cascade.Answer.Readings.Space
