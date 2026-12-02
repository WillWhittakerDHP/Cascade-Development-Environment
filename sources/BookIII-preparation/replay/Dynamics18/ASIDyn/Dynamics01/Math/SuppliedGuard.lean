import ASIDyn.Dynamics01.Math.SharedEvent

/-!
# ASIDyn.Dynamics01.Math.SuppliedGuard — the unrestricted passive existence premise is not necessary

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics01 adverse model.  Added after the separated review (REVIEW_DYN01_A, finding 1); the model and its proofs are
the reviewer's probe `WeakPremise.lean`, adopted with the names changed.

`OneWay.opFitAt` asks existence (`hex`) for EVERY passive re-formation.  The model below has a passive part with a
hidden installed guard that excludes only a reference the operation never supplies:

* initiator: a switch `false → true` (the one operation), supplying `0` when off and `1` when on;
* passive presents `(flag, reference)`; the flag is the bearer and is hidden (the key keeps only the reference); a
  present is formed iff its reference is at most `1` or its flag is set.

Then
* `hex_fails`: the unrestricted existence premise fails (a flagged junction re-forms `0 → 2`; an unflagged start
  with the same key has no completion at `2`);
* `opFitAt_holds`: the operation nevertheless replays at the joint key;
* `supplied_premises_hold`: the premises of `OneWay.opFitAt_of_supplied` hold, so that theorem proves the replay
  from component premises where `OneWay.opFitAt` cannot be applied.

Scope.  One three-line model.  It shows the restriction to supplied values is a real weakening; it does not show
the restricted premises are necessary.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.SuppliedGuard

open ASIMath ASIMath.TimedInput ASIMath.Dynamics

noncomputable section

/-- Initiator: a switch, `false → true` by the one operation. -/
def swDyn : Dyn ℝ Bool :=
  Dyn.ofFormation (fun _ => True) (ConstOn (fun b : Bool => b)) (fun x y => x = false ∧ y = true)
    (fun a x _ => constOn_unit _ a x) (fun _ => ⟨trivial, trivial⟩)

/-- Passive formation: the unflagged bearer cannot be formed at a reference above `1`. -/
def pΦ (x : Bool × Nat) : Prop := x.2 ≤ 1 ∨ x.1 = true

/-- Passive dynamics: no events of its own. -/
def pDyn : Dyn ℝ (Bool × Nat) :=
  Dyn.ofFormation pΦ (ConstOn (fun x : Bool × Nat => x)) (fun _ _ => False)
    (fun a x _ => constOn_unit _ a x) (fun h => h.elim)

/-- The one-way pair.  The passive key retains ONLY the reference: the installed flag is hidden. -/
def cm : OneWay Bool (Bool × Nat) Bool Nat Unit Bool Nat where
  D₁ := swDyn
  D₂ := pDyn
  π₁ := id
  π₂ := Prod.snd
  Op := fun _ x y => x = false ∧ y = true
  op_ev := fun _ _ _ h => h
  F := ⟨Prod.fst, Prod.snd⟩
  out := fun b => if b then 1 else 0
  rin := id
  rin_ref := fun _ => rfl

/-- **The unrestricted existence premise fails.** -/
theorem hex_fails :
    ¬ ∀ x y x' : Bool × Nat, cm.F.Re cm.D₂.Φ x y → cm.D₂.Φ x' → cm.π₂ x' = cm.π₂ x →
      cm.F.Solv cm.D₂.Φ (cm.F.bearer x') (cm.F.ref y) := by
  intro h
  have hRe : cm.F.Re cm.D₂.Φ (true, 0) (true, 2) := ⟨Or.inr rfl, Or.inr rfl, rfl⟩
  have hx' : cm.D₂.Φ (false, 0) := Or.inl (Nat.zero_le 1)
  obtain ⟨y, hy, hb, hr⟩ := h (true, 0) (true, 2) (false, 0) hRe hx' rfl
  have hb' : y.1 = false := hb
  have hr' : y.2 = 2 := hr
  have hy' : y.2 ≤ 1 ∨ y.1 = true := hy
  rw [hb', hr'] at hy'
  rcases hy' with h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- **The operation replays at the joint key all the same** (it only ever supplies `1`). -/
theorem opFitAt_holds : OpFitAt cm.conn.dyn cm.conn.SEv cm.conn.key () := by
  intro x y x' hE hx' hπ
  obtain ⟨hop, hre, hcx, hcy⟩ := (cm.sev_iff () x y).1 hE
  obtain ⟨hx1, hy1⟩ : x.1 = false ∧ y.1 = true := hop
  have hπ' : (x'.1, x'.2.2) = (x.1, x.2.2) := hπ
  have hπ1 : x'.1 = x.1 := (Prod.mk.inj hπ').1
  have hyr : y.2.2 = 1 := by
    have : y.2.2 = (if y.1 then 1 else 0) := hcy
    rw [this, hy1]
    rfl
  have hx'c : x'.2.2 = (if x'.1 then 1 else 0) := cm.Φ_ref hx'
  refine ⟨(true, (x'.2.1, 1)), (cm.sev_iff () x' _).2 ⟨⟨hπ1.trans hx1, rfl⟩,
    ⟨hx'.2.1, Or.inl (Nat.le_refl 1), rfl⟩, hx'c, rfl⟩, ?_⟩
  show ((true : Bool), (1 : Nat)) = (y.1, y.2.2)
  rw [hy1, hyr]

/-- **The premises restricted to supplied values hold**, so `OneWay.opFitAt_of_supplied` applies. -/
theorem supplied_premises_hold : OpFitAt cm.conn.dyn cm.conn.SEv cm.conn.key () := by
  refine cm.opFitAt_of_supplied ?_ ?_ ?_
  · intro x y x' hA _ _ _ hπ
    obtain ⟨hx, hy⟩ : x = false ∧ y = true := hA
    have hπ' : x' = x := hπ
    exact ⟨true, ⟨hπ'.trans hx, rfl⟩, trivial, hy.symm⟩
  · rintro x y x' hRe ⟨x₁, y₁, ⟨-, hy₁⟩, -, hs⟩ hx' hπ
    have hr : y.2 = 1 := by
      have : (if y₁ then 1 else 0) = y.2 := hs
      rw [← this, hy₁]
      rfl
    exact ⟨(x'.1, 1), Or.inl (Nat.le_refl 1), rfl, hr.symm⟩
  · intro x y x' y' _ _ _ _ hr
    exact hr

end

end ASIMath.Dynamics.SuppliedGuard
