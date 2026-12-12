import Research.B042.Calibration
import Research.B042.CarryOver

/-!
# Boundaries of the B042 calibration and carry-over results (critic-1)

1. Totality: `Sufficient` and `Refines` accept calibrations that produce no outcome in some mode.
   The empty calibration is sufficient for every problem and refines every calibration, and the
   canonical calibration is "sufficient" even when no strategy wins anywhere.
2. Universe: the converse of `refines_iff_forall_sufficient` needs only strategy types in the
   universe of the modes (sections of `R'` as strategies), not in the universe of `O'`.
3. Shape: in an additive group a *common* shift of values and errors does not preserve readings;
   the transcript-preserving shift is value `+c`, error `-c`. In `Bool` the two coincide.
4. Mutual: the witness `shared_reference_error` compares only corrected readings; the raw readings
   of its two histories differ. A witness with equal raw readings needs the errors flipped too.
5. A supplied restriction on the error itself (known accuracy) pins the subject with no reference.
-/

namespace B042.Critic

open B042.Calibration

/-! ## 1. Totality -/

/-- The empty calibration is sufficient for the three-mode problem, which has no uniform strategy. -/
theorem empty_sufficient_wins3 :
    Sufficient wins3 (fun (_ : Fin 3) (_ : Empty) => False) :=
  ⟨fun e => e.elim, fun _ _ h => h.elim⟩

/-- The empty calibration refines every calibration: it is the top of the order. -/
theorem empty_refines {M O' : Type*} (R' : M → O' → Prop) :
    Refines (fun (_ : M) (_ : Empty) => False) R' :=
  ⟨fun e => e.elim, fun _ _ h => h.elim⟩

/-- With a target nobody can settle in any mode, the canonical calibration is still `Sufficient`. -/
theorem canonical_sufficient_of_unwinnable :
    Sufficient (fun (_ : Unit) (_ : Unit) => False) (canonical (fun (_ : Unit) (_ : Unit) => False)) :=
  canonical_sufficient _

/-- Left-total sufficient calibrations exist iff the canonical one is total (`∀m∃π`). -/
theorem exists_total_sufficient_iff.{u, v} {M : Type u} {S : Type v} (wins : S → M → Prop) :
    (∃ (O : Type v) (R : M → O → Prop), (∀ m, ∃ o, R m o) ∧ Sufficient wins R) ↔
      ∀ m, ∃ π, wins π m := by
  constructor
  · rintro ⟨O, R, ht, σ, hσ⟩ m
    obtain ⟨o, ho⟩ := ht m
    exact ⟨σ o, hσ m o ho⟩
  · intro h
    exact ⟨S, canonical wins, h, canonical_sufficient wins⟩

/-! ## 2. Universe: strategies in the universe of the modes suffice -/

theorem refines_iff_forall_sufficient_modeUniv.{u, v, w} {M : Type u} {O : Type v} {O' : Type w}
    (R : M → O → Prop) (R' : M → O' → Prop) :
    Refines R R' ↔ ∀ (S' : Type u) (wn : S' → M → Prop), Sufficient wn R' → Sufficient wn R := by
  constructor
  · intro h S' wn h'; exact sufficient_of_refines wn h h'
  · intro h
    -- strategies: the sections of `R'`, as subsets of `M`
    let S' : Type u := {A : Set M // ∃ o', A = {m | R' m o'}}
    obtain ⟨σ, hσ⟩ := h S' (fun A m => m ∈ A.1)
      ⟨fun o' => ⟨{m | R' m o'}, o', rfl⟩, fun _ _ hmo => hmo⟩
    classical
    refine ⟨fun o => Classical.choose (σ o).2, fun m o hmo => ?_⟩
    have hm : m ∈ (σ o).1 := hσ m o hmo
    have e := Classical.choose_spec (σ o).2
    rw [e] at hm
    exact hm

/-! ## 3. Shape: in ℤ a common shift is not transcript-preserving; the opposite shift is -/

/-- Reading = value + error. Shifting value and error by the same `c ≠ 0` changes the reading. -/
theorem common_shift_changes_reading : (0 + 1 : ℤ) + (0 + 1) ≠ 0 + 0 := by decide

theorem opposite_shift_preserves (v e c : ℤ) : (v + c) + (e - c) = v + e := by ring

/-- In `Bool` (xor), the common shift does preserve readings, since `c = -c`. -/
theorem bool_common_shift (v e c : Bool) : ((v ^^ c) ^^ (e ^^ c)) = (v ^^ e) := by
  cases v <;> cases e <;> cases c <;> rfl

/-! ## 4. Mutual: raw versus corrected transcripts -/

/-- Raw transcript of two instruments: reference reading and subject reading of each. -/
def rawT (z x a₁ b₁ a₂ b₂ : Bool) : Bool × Bool × Bool × Bool :=
  (z ^^ a₁, x ^^ b₁, z ^^ a₂, x ^^ b₂)

/-- The two histories in `shared_reference_error` have different raw readings. -/
theorem shared_reference_error_raw_differs :
    rawT false false false false false false ≠ rawT true true false false false false := by decide

/-- The raw-transcript-preserving witness: flip reference, subject and every reversal. Still no
instrument changes (`aᵢ = bᵢ`), and the subjects are opposite. -/
theorem shared_reference_error_raw :
    rawT false false false false false false = rawT true true true true true true := by decide

/-! ## 5. A supplied restriction on the error itself pins the subject without a reference -/

theorem known_accuracy_settles (x x' : Bool) (h : (x ^^ false) = (x' ^^ false)) : x = x' := by
  simpa using h

/-- A known nonzero error difference serves as well as carry-over: `a ^^ b = true` known, the
estimate `r ^^ u ^^ v ^^ true` is correct. -/
theorem known_difference_estimate (r x a b : Bool) (h : (a ^^ b) = true) :
    (((r ^^ (r ^^ a)) ^^ (x ^^ b)) ^^ true) = x := by
  cases r <;> cases x <;> cases a <;> cases b <;> simp_all

end B042.Critic
