import CascadeMemory.Histories.JointReturns.BlockReturns
import CascadeMemory.Histories.JointReturns.DeterministicComposition

/-!
# Joint returns of deterministic runs

A run of a deterministic system (`DLTS`, in `DeterministicComposition.lean`) is read here as a state sequence:
`present S u` for a part `S` with word `u`, `present T v` for `T` with `v`, with values in `Option`, since a step may
be undefined.  `JointReturns` and `CompReturns`, which ask that the state that returns be defined, then become returns
of state sequences (`jointReturns_iff`, `compReturns_iff`), and blocks decide whether some joint word has a joint return
(`exists_jointReturns_iff_blocks`).

These equivalences assume that each part executes its whole run (`(S.exec S.init u).isSome`), so that the state is
defined after every prefix.  For one joint word this is needed (`Examples.DeadComponent.jointReturns_iff_needs_full_run`
in `PartialRuns.lean`).  `exists_jointReturns_iff_blocks_of_partial`, there, is the block condition for runs that may
stop.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.DeterministicRuns

open OrderedCuts BlockReturns
open UnavoidableCuts (PossibleReturn)
open DeterministicComposition (CompReturns DLTS DLTS.exec JointReturns JointWord P jointPresent present)

variable {L σ τ : Type}

theorem exec_append (S : DLTS σ L) :
    ∀ (s : σ) (x y : List L), S.exec s (x ++ y) = (S.exec s x).bind fun s' => S.exec s' y := by
  intro s x y
  induction x generalizing s with
  | nil => simp [DLTS.exec]
  | cons l x ih => simp [DLTS.exec, ih, Option.bind_assoc]

theorem present_isSome (S : DLTS σ L) {u : List L} (hS : (S.exec S.init u).isSome) (a : ℕ) :
    (present S u a).isSome := by
  rw [← List.take_append_drop a u, exec_append] at hS
  unfold present
  cases h : S.exec S.init (u.take a) with
  | none => simp [h] at hS
  | some s => simp

/-- The pair of two optional presents, defined when both are. -/
def optPair (p : Option σ × Option τ) : Option (σ × τ) :=
  p.1.bind fun s => p.2.map fun t => (s, t)

theorem optPair_isSome {p : Option σ × Option τ} (h1 : p.1.isSome) (h2 : p.2.isSome) :
    (optPair p).isSome := by
  obtain ⟨_ | s, _ | t⟩ := p <;> simp_all [optPair]

theorem optPair_inj {p q : Option σ × Option τ} (h1 : p.1.isSome) (h2 : p.2.isSome)
    (h3 : q.1.isSome) (h4 : q.2.isSome) (h : optPair p = optPair q) : p = q := by
  obtain ⟨_ | s, _ | t⟩ := p <;> obtain ⟨_ | s', _ | t'⟩ := q <;> simp_all [optPair]

theorem jointPresent_eq (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v w : List L}
    (hw : JointWord A B u v w) (k : ℕ) :
    jointPresent A B S T (w.take k) =
      optPair (jointState (P A) (P B) (present S u) (present T v) w k) := by
  obtain ⟨-, rfl, rfl⟩ := hw
  have key (C : L → Bool) : (proj (P C) w).take (proj (P C) (w.take k)).length = proj (P C) (w.take k) :=
    (List.prefix_iff_eq_take.1 ((List.take_prefix k w).filter _)).symm
  simp only [jointPresent, jointState, optPair, present, key]

theorem jointState_isSome (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v : List L}
    (w : List L) (hS : (S.exec S.init u).isSome) (hT : (T.exec T.init v).isSome)
    (k : ℕ) :
    (jointState (P A) (P B) (present S u) (present T v) w k).1.isSome ∧
      (jointState (P A) (P B) (present S u) (present T v) w k).2.isSome :=
   ⟨present_isSome S hS _, present_isSome T hT _⟩

theorem jointReturns_iff (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v w : List L}
    (hw : JointWord A B u v w) (hS : (S.exec S.init u).isSome) (hT : (T.exec T.init v).isSome) :
    JointReturns A B S T w ↔ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧
      jointState (P A) (P B) (present S u) (present T v) w k₁ =
        jointState (P A) (P B) (present S u) (present T v) w k₂ := by
  have hs := jointState_isSome A B S T w hS hT
  constructor
  · rintro ⟨i, j, hij, hj, -, heq⟩
    rw [jointPresent_eq A B S T hw, jointPresent_eq A B S T hw] at heq
    exact ⟨i, j, hij, hj, optPair_inj (hs i).1 (hs i).2 (hs j).1 (hs j).2 heq⟩
  · rintro ⟨i, j, hij, hj, heq⟩
    refine ⟨i, j, hij, hj, ?_, ?_⟩
    · rw [jointPresent_eq A B S T hw]; exact optPair_isSome (hs i).1 (hs i).2
    · rw [jointPresent_eq A B S T hw, jointPresent_eq A B S T hw, heq]

theorem compReturns_iff (S : DLTS σ L) {u : List L} (hS : (S.exec S.init u).isSome) :
    CompReturns S u ↔ ∃ a₁ a₂, a₁ < a₂ ∧ a₂ ≤ u.length ∧ present S u a₁ = present S u a₂ := by
  constructor
  · rintro ⟨a₁, a₂, h, h2, -, e⟩; exact ⟨a₁, a₂, h, h2, e⟩
  · rintro ⟨a₁, a₂, h, h2, e⟩
    exact ⟨a₁, a₂, h, h2, present_isSome S hS a₁, e⟩

theorem exists_jointReturns_iff (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v : List L}
    (hS : (S.exec S.init u).isSome) (hT : (T.exec T.init v).isSome) :
    (∃ w, JointWord A B u v w ∧ JointReturns A B S T w) ↔
      PossibleReturn (P A) (P B) u v (present S u) (present T v) := by
  constructor
  · rintro ⟨w, hw, hr⟩
    exact ⟨w, hw, (jointReturns_iff A B S T hw hS hT).1 hr⟩
  · rintro ⟨w, hw, hr⟩
    exact ⟨w, hw, (jointReturns_iff A B S T hw hS hT).2 hr⟩

theorem exists_jointReturns_iff_blocks (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L)
    {u v : List L} (hu : ∀ l ∈ u, A l = true) (hv : ∀ l ∈ v, B l = true)
    (hj : proj (P B) u = proj (P A) v)
    (hS : (S.exec S.init u).isSome) (hT : (T.exec T.init v).isSome) :
    (∃ w, JointWord A B u v w ∧ JointReturns A B S T w) ↔
      ReturnWithinBlock (P A) (P B) u (present S u) ∨
        ReturnWithinBlock (P A) (P B) v (present T v) ∨
        CrossReturn (P A) (P B) u v (present S u) (present T v) := by
  rw [exists_jointReturns_iff A B S T hS hT]
  exact joint_return_iff_blocks (P A) (P B) hu hv
    (by rw [shared_eq_proj_right _ _ hu, shared_eq_proj_left _ _ hv, hj]) _ _

end Cascade.Histories.JointReturns.DeterministicRuns
