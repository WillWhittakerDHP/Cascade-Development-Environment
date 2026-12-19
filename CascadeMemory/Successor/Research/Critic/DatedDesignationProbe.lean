import Research.DatedResolution

/-!
# B029 critic-2 · probes on dated designation over admitted histories (aae66m49, n5zswh4g)

Nothing here is adopted.  Four probes:

* P1 `fixedEval_not_lift`: tdzn723k §3 (one fixed separating evaluation forces the designatum)
  does not lift to world-varying designations; `core_separation` needs its quantifier over all
  world-indexed evaluations.
* P2 `twoInstalls_correction_not_interval`: with two installs into one role, correcting the date of
  the first past the second falsifies constituent-resolved records at dates 3 and 7 but not at 6;
  the falsified dates are not the corrected interval [3,7).
* P3 meaning as history: a designation that runs through an interpretation in force at each time
  is an occupancy history in aae66m49's sense, so a later change of meaning is covered by
  `asMade_eq_of_agree_upTo` and a correction of the meaning in force at `t₀` by
  `constituent_preserves_iff`; frozen versus re-read witness `Meaning.frozen_vs_reread`.
* P4 `placeReading_not_preserves_constant`: `placeReading_not_preserves` holds for a constant
  occupancy history: it is about the time of evaluation, not about place versus occupant.
-/

set_option autoImplicit false

namespace B029.CriticDated

open B029.DatedResolution

/-! ## P1 -/

/-- A fixed evaluation that separates candidates across worlds, two world-varying designations
whose values agree in every world, which nevertheless designate differently at `true`. -/
theorem fixedEval_not_lift :
    let c : Bool → Bool → Bool := fun w k => if w then true else k
    let k₁ : Bool → Bool := fun _ => true
    let k₂ : Bool → Bool := fun w => !w
    (∀ k k' : Bool, (∀ w, c w k = c w k') → k = k') ∧
      (∀ w, c w (k₁ w) = c w (k₂ w)) ∧ ¬ ∀ w, k₁ w = k₂ w := by
  decide

/-! ## P2 -/

/-- Occupant at `t` of one role given an initial occupant and a list of installs (date, constituent):
the constituent of the latest install dated `≤ t` (later list entries win ties). -/
def occ (init : ℕ) (ins : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  ((ins.filter (fun p => decide (p.1 ≤ t))).foldl
      (fun acc p => if acc.1 ≤ p.1 then p else acc) (0, init)).2

/-- Worlds are install lists; the single role is `()`. -/
def insHist : List (ℕ × ℕ) → ℕ → Unit → ℕ := fun ins t _ => occ 0 ins t

/-- Recorded: constituent 1 installed at 3, constituent 2 at 6.  Corrected: constituent 1 was in
fact installed at 7. -/
def recorded : List (ℕ × ℕ) := [(3, 1), (6, 2)]
def corrected : List (ℕ × ℕ) := [(7, 1), (6, 2)]

/-- The constituent record resolved under the recorded history survives the correction at `t₀`
iff the two histories agree at `t₀` (F1 at `{corrected}`). -/
theorem survives_iff (t₀ : ℕ) (v : Bool) :
    (∀ c : List (ℕ × ℕ) → ℕ → ℕ → Bool, PreservesOn {corrected}
        (asMade insHist c () t₀ v) (constituentContent c (insHist recorded t₀ ()) t₀ v)) ↔
      insHist corrected t₀ () = insHist recorded t₀ () := by
  rw [constituent_preserves_iff]
  simp

/-- **P2.** Falsified at 3 and at 7, not at 6: not the interval [3,7) of the corrected date,
and not an interval at all. -/
theorem twoInstalls_correction_not_interval (v : Bool) :
    ¬ (∀ c : List (ℕ × ℕ) → ℕ → ℕ → Bool, PreservesOn {corrected}
        (asMade insHist c () 3 v) (constituentContent c (insHist recorded 3 ()) 3 v)) ∧
    (∀ c : List (ℕ × ℕ) → ℕ → ℕ → Bool, PreservesOn {corrected}
        (asMade insHist c () 6 v) (constituentContent c (insHist recorded 6 ()) 6 v)) ∧
    ¬ (∀ c : List (ℕ × ℕ) → ℕ → ℕ → Bool, PreservesOn {corrected}
        (asMade insHist c () 7 v) (constituentContent c (insHist recorded 7 ()) 7 v)) := by
  rw [survives_iff, survives_iff, survives_iff]
  decide

/-- The falsified dates below 10, computed. -/
theorem falsified_dates :
    (List.range 10).filter (fun t => insHist corrected t () ≠ insHist recorded t ()) =
      [3, 4, 5, 7, 8, 9] := by
  decide

/-! ## P3 -/

section Meaning

variable {W T R K V I : Type}

/-- Designation through the interpretation in force: in world `w` at time `t`, role `r` designates
`den (μ w t) (occ w t) r`, where `μ w t` is the interpretation in force and `occ w t` the occupancy. -/
def meaningHist (μ : W → T → I) (occ : W → T → R → K) (den : I → (R → K) → R → K) :
    W → T → R → K :=
  fun w t r => den (μ w t) (occ w t) r

/-- A later change of meaning (or occupancy) leaves dated as-made content alone. -/
theorem meaning_later_change [Preorder T] (μ μ' : W → T → I) (occ occ' : W → T → R → K)
    (den : I → (R → K) → R → K) (c c' : W → T → K → V) (t₀ : T)
    (hμ : ∀ w, ∀ t ≤ t₀, μ w t = μ' w t) (ho : ∀ w, ∀ t ≤ t₀, occ w t = occ' w t)
    (hc : ∀ w, ∀ t ≤ t₀, c w t = c' w t) :
    ∀ t ≤ t₀, ∀ (r : R) (v : V),
      asMade (meaningHist μ occ den) c r t v = asMade (meaningHist μ' occ' den) c' r t v :=
  asMade_eq_of_agree_upTo _ _ c c' t₀
    (fun w t ht => by funext r; simp only [meaningHist, hμ w t ht, ho w t ht]) hc

/-- A correction of the meaning in force at `t₀` is a change of admitted set, with the F1
criterion. -/
theorem meaning_correction_iff [Nontrivial V] (A' : Set W) (μ : W → T → I)
    (occ : W → T → R → K) (den : I → (R → K) → R → K) (r : R) (t₀ : T) (k : K) (v : V) :
    (∀ c : W → T → K → V, PreservesOn A' (asMade (meaningHist μ occ den) c r t₀ v)
        (constituentContent c k t₀ v)) ↔ ∀ w ∈ A', den (μ w t₀) (occ w t₀) r = k :=
  constituent_preserves_iff A' _ r t₀ k v

end Meaning

namespace Meaning

/-- Occupancy fixed; the description is read under interpretation `false` (designates `false`)
or `true` (designates `true`).  The fixed occupancy is `Witness.hOld` of the probed file (the
single role holds constituent `false` at all times) and conditions are its `Witness.cId` (each
constituent's condition is its own name). -/
def den : Bool → (Unit → Bool) → Unit → Bool := fun i _ _ => i
def μOld : Unit → ℕ → Bool := fun _ _ => false
def μNew : Unit → ℕ → Bool := fun _ t => decide (1 ≤ t)

/-- Meaning changes at time 1: the frozen (as-made, dated 0) content is unchanged, the re-reading at
1 under the meaning then in force flips.  Same shape as `Witness.later_replacement`. -/
theorem frozen_vs_reread :
    asMade (meaningHist μOld Witness.hOld den) Witness.cId () 0 false =
        asMade (meaningHist μNew Witness.hOld den) Witness.cId () 0 false ∧
      asMade (meaningHist μOld Witness.hOld den) Witness.cId () 1 false () ∧
      ¬ asMade (meaningHist μNew Witness.hOld den) Witness.cId () 1 false () := by
  refine ⟨?_, rfl, by simp [asMade, meaningHist, μNew, den, Witness.cId]⟩
  refine meaning_later_change μOld μNew Witness.hOld Witness.hOld den Witness.cId Witness.cId 0 ?_
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) 0 le_rfl () false
  intro w t ht
  have : t = 0 := Nat.le_zero.mp ht
  subst this
  rfl

end Meaning

/-! ## P4 -/

/-- `placeReading_not_preserves` applies to a constant occupancy history: the failure is caused by
evaluating the condition at another time, not by any change of occupant. -/
theorem placeReading_not_preserves_constant {W T R K V : Type} [Nontrivial V] (k₀ : K)
    (A : Set W) (r : R) (t₀ t₁ : T) (ht : t₀ ≠ t₁) (v : V) (w₀ : W) (hw₀ : w₀ ∈ A) :
    ¬ ∀ c : W → T → K → V,
      PreservesOn A (asMade (fun _ _ _ => k₀) c r t₀ v) (asMade (fun _ _ _ => k₀) c r t₁ v) :=
  placeReading_not_preserves A _ r t₀ t₁ ht v w₀ hw₀

end B029.CriticDated

#print axioms B029.CriticDated.fixedEval_not_lift
#print axioms B029.CriticDated.twoInstalls_correction_not_interval
#print axioms B029.CriticDated.falsified_dates
#print axioms B029.CriticDated.meaning_correction_iff
#print axioms B029.CriticDated.Meaning.frozen_vs_reread
