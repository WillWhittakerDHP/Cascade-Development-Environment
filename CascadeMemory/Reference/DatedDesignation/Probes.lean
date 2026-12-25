import CascadeMemory.Organization.Occupancy.DatedResolution

/-!
# Dated designation over admitted histories

* For designations constant over worlds one fixed separating evaluation determines the designatum
  (`Designation.ContentPreservation.separates_iff`); for designations that vary with the world it does not
  (`fixedEval_not_lift`), so `core_separation` needs its quantifier over all world-indexed evaluations.
* With two installs into one role, correcting the date of the first from 3 to 7, past the second at 6, falsifies
  constituent-resolved records at dates 3 and 7 but not at 6 (`twoInstalls_correction_not_interval`).
* A designation that runs through an interpretation in force at each time (`meaningHist`) is an occupancy history in
  the sense of `Organization.Occupancy.DatedResolution`.  Changes of meaning after `t₀` leave as-made content up to
  `t₀` unchanged (`meaning_later_change`), and a correction preserves every content dated `t₀` exactly when the
  designatum at `t₀` is the recorded one in every world then admitted (`meaning_correction_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.DatedDesignation

open Organization.Occupancy.DatedResolution

/-! ## One fixed evaluation and designations that vary with the world -/

theorem fixedEval_not_lift :
    let c : Bool → Bool → Bool := fun w k => if w then true else k
    let k₁ : Bool → Bool := fun _ => true
    let k₂ : Bool → Bool := fun w => !w
    (∀ k k' : Bool, (∀ w, c w k = c w k') → k = k') ∧
      (∀ w, c w (k₁ w) = c w (k₂ w)) ∧ ¬ ∀ w, k₁ w = k₂ w := by
  decide

/-! ## A corrected install date -/

/-- Occupant at `t` of one role given an initial occupant and a list of installs (date, constituent):
the constituent of the latest install dated `≤ t` (later list entries win ties). -/
def occ (init : ℕ) (ins : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  ((ins.filter (fun p => decide (p.1 ≤ t))).foldl
      (fun acc p => if acc.1 ≤ p.1 then p else acc) (0, init)).2

/-- Worlds are install lists; the single role is `()`. -/
def insHist : List (ℕ × ℕ) → ℕ → Unit → ℕ := fun ins t _ => occ 0 ins t

/-- Recorded: constituent 1 installed at 3, constituent 2 at 6.  Corrected: constituent 1 installed at 7. -/
def recorded : List (ℕ × ℕ) := [(3, 1), (6, 2)]
def corrected : List (ℕ × ℕ) := [(7, 1), (6, 2)]

theorem survives_iff (t₀ : ℕ) (v : Bool) :
    (∀ c : List (ℕ × ℕ) → ℕ → ℕ → Bool, PreservesOn {corrected}
        (asMade insHist c () t₀ v) (constituentContent c (insHist recorded t₀ ()) t₀ v)) ↔
      insHist corrected t₀ () = insHist recorded t₀ () := by
  rw [constituent_preserves_iff]
  simp

theorem twoInstalls_correction_not_interval (v : Bool) :
    ¬ (∀ c : List (ℕ × ℕ) → ℕ → ℕ → Bool, PreservesOn {corrected}
        (asMade insHist c () 3 v) (constituentContent c (insHist recorded 3 ()) 3 v)) ∧
    (∀ c : List (ℕ × ℕ) → ℕ → ℕ → Bool, PreservesOn {corrected}
        (asMade insHist c () 6 v) (constituentContent c (insHist recorded 6 ()) 6 v)) ∧
    ¬ (∀ c : List (ℕ × ℕ) → ℕ → ℕ → Bool, PreservesOn {corrected}
        (asMade insHist c () 7 v) (constituentContent c (insHist recorded 7 ()) 7 v)) := by
  rw [survives_iff, survives_iff, survives_iff]
  decide

/-! ## Meaning as history -/

section Meaning

variable {W T R K V I : Type}

/-- Designation through the interpretation in force: in world `w` at time `t`, role `r` designates
`den (μ w t) (occ w t) r`, where `μ w t` is the interpretation in force and `occ w t` the occupancy. -/
def meaningHist (μ : W → T → I) (occ : W → T → R → K) (den : I → (R → K) → R → K) :
    W → T → R → K :=
  fun w t r => den (μ w t) (occ w t) r

theorem meaning_later_change [Preorder T] (μ μ' : W → T → I) (occ occ' : W → T → R → K)
    (den : I → (R → K) → R → K) (c c' : W → T → K → V) (t₀ : T)
    (hμ : ∀ w, ∀ t ≤ t₀, μ w t = μ' w t) (ho : ∀ w, ∀ t ≤ t₀, occ w t = occ' w t)
    (hc : ∀ w, ∀ t ≤ t₀, c w t = c' w t) :
    ∀ t ≤ t₀, ∀ (r : R) (v : V),
      asMade (meaningHist μ occ den) c r t v = asMade (meaningHist μ' occ' den) c' r t v :=
  asMade_eq_of_agree_upTo _ _ c c' t₀
    (fun w t ht => by funext r; simp only [meaningHist, hμ w t ht, ho w t ht]) hc

theorem meaning_correction_iff [Nontrivial V] (A' : Set W) (μ : W → T → I)
    (occ : W → T → R → K) (den : I → (R → K) → R → K) (r : R) (t₀ : T) (k : K) (v : V) :
    (∀ c : W → T → K → V, PreservesOn A' (asMade (meaningHist μ occ den) c r t₀ v)
        (constituentContent c k t₀ v)) ↔ ∀ w ∈ A', den (μ w t₀) (occ w t₀) r = k :=
  constituent_preserves_iff A' _ r t₀ k v

end Meaning

end Cascade.Reference.DatedDesignation
