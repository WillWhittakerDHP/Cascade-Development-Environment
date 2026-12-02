import BookIII.Draft.Span
import BookIII.History.Transport
import Cascade.Relational

/-!
# BookIII.History.Keyed — from a key to a joint history: the draft's span criteria ARE Book I's middle exchange

The first draft compared joining at one middle (`Joint`) with joining at two middles that share a key
(`Rejoin`), with and without the key reported (`BookIII.Span`).  The second assembly's
`Cascade.Relational` compares composition through a middle witness (`comp`) with composition through its
value (`viaValue`).  These are the same mathematics, at the level of declarations:

* `joint_iff_comp`, `rejoin_iff_viaValue`, `mixClosed_iff_middleExchange` — the unkeyed reading.
* `kjoint_iff_comp`, `krejoin_iff_viaValue`, `kMixClosed_iff_middleExchange` — the keyed reading is the SAME
  middle exchange for a different right relation: the one that also reports the key
  (`rightRelK`).  Retaining the reported key changes the pair of relations, not the law.
* `rightLift_of_rightSat`, `me_of_rightSatOn`, `rightSatOn_strictly_weaker`: the draft's right transport is
  right saturation restricted to middles the left side actually reaches.  It still gives middle exchange,
  and it is strictly weaker than the assembly's `RightSat`.  (A proposal for Book I §6; see the technical
  companion.)
* **Histories.**  `prefixRel`, `contRel`: prefixes reaching a present and continuations leaving it, read by
  their logs.  `joinedLog_iff_comp`: a history with log `l₁ ++ l₂` through an actual middle is the composite.
  `history_exchange_of_transport`: data-level transport at a key gives the middle exchange of that key (keyed,
  with the continuation's end key retained).  `furnace_exchange_fails`: for the furnace at the burner key it
  fails — the rejoin promises a log that no history has.

What must be retained, by grade: the actual present (composition is `Hist.append`, nothing to prove); a
reported key (the keyed exchange); the continuation as data (`TransportData`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.History

open BookIII.Span Cascade.Relational

/-! ## The span criteria are middle exchange -/

section Span
variable {O₁ O₂ X K P Q : Type} (k : X → K) (x₁ : O₁ → X) (x₂ : O₂ → X) (f : O₁ → P) (g : O₂ → Q)

/-- The left relation of a span: an outer reading reaches a middle. -/
def leftRel (p : P) (m : X) : Prop := ∃ o₁, f o₁ = p ∧ x₁ o₁ = m

/-- The right relation of a span: a middle leads to an outer reading. -/
def rightRel (m : X) (q : Q) : Prop := ∃ o₂, x₂ o₂ = m ∧ g o₂ = q

/-- The right relation that also reports the key of the middle. -/
def rightRelK (m : X) (cq : K × Q) : Prop := k m = cq.1 ∧ rightRel x₂ g m cq.2

theorem joint_iff_comp (p : P) (q : Q) :
    Joint x₁ x₂ f g p q ↔ comp (leftRel x₁ f) (rightRel x₂ g) p q := by
  constructor
  · rintro ⟨o₁, o₂, e, hp, hq⟩; exact ⟨x₁ o₁, ⟨o₁, hp, rfl⟩, ⟨o₂, e.symm, hq⟩⟩
  · rintro ⟨m, ⟨o₁, hp, rfl⟩, ⟨o₂, e, hq⟩⟩; exact ⟨o₁, o₂, e.symm, hp, hq⟩

theorem rejoin_iff_viaValue (p : P) (q : Q) :
    Rejoin k x₁ x₂ f g p q ↔ viaValue (leftRel x₁ f) k (rightRel x₂ g) p q := by
  constructor
  · rintro ⟨o₁, o₂, e, hp, hq⟩
    exact ⟨k (x₁ o₁), ⟨x₁ o₁, ⟨o₁, hp, rfl⟩, rfl⟩, ⟨x₂ o₂, e.symm, ⟨o₂, rfl, hq⟩⟩⟩
  · rintro ⟨v, ⟨m, ⟨o₁, hp, rfl⟩, rfl⟩, ⟨m', hm', ⟨o₂, rfl, hq⟩⟩⟩
    exact ⟨o₁, o₂, hm'.symm, hp, hq⟩

/-- **The unkeyed criterion is middle exchange.** -/
theorem mixClosed_iff_middleExchange :
    MixClosed k x₁ x₂ f g ↔ MiddleExchange (leftRel x₁ f) k (rightRel x₂ g) := by
  rw [← rejoin_le_joint_iff]
  constructor
  · intro h p q hv
    exact (joint_iff_comp x₁ x₂ f g p q).1 (h p q ((rejoin_iff_viaValue k x₁ x₂ f g p q).2 hv))
  · intro h p q hr
    exact (joint_iff_comp x₁ x₂ f g p q).2 (h p q ((rejoin_iff_viaValue k x₁ x₂ f g p q).1 hr))

theorem kjoint_iff_comp (c : K) (p : P) (q : Q) :
    KJoint k x₁ x₂ f g c p q ↔ comp (leftRel x₁ f) (rightRelK k x₂ g) p (c, q) := by
  constructor
  · rintro ⟨o₁, o₂, e, hc, hp, hq⟩; exact ⟨x₁ o₁, ⟨o₁, hp, rfl⟩, hc, ⟨o₂, e.symm, hq⟩⟩
  · rintro ⟨m, ⟨o₁, hp, rfl⟩, hc, ⟨o₂, e, hq⟩⟩; exact ⟨o₁, o₂, e.symm, hc, hp, hq⟩

theorem krejoin_iff_viaValue (c : K) (p : P) (q : Q) :
    KRejoin k x₁ x₂ f g c p q ↔ viaValue (leftRel x₁ f) k (rightRelK k x₂ g) p (c, q) := by
  constructor
  · rintro ⟨o₁, o₂, hc, hc', hp, hq⟩
    exact ⟨c, ⟨x₁ o₁, ⟨o₁, hp, rfl⟩, hc⟩, ⟨x₂ o₂, hc', hc', ⟨o₂, rfl, hq⟩⟩⟩
  · rintro ⟨v, ⟨m, ⟨o₁, hp, rfl⟩, rfl⟩, ⟨m', hm', hc, ⟨o₂, rfl, hq⟩⟩⟩
    exact ⟨o₁, o₂, hm'.symm.trans hc, hc, hp, hq⟩

/-- **The keyed criterion is the same middle exchange, for the right relation that reports the key.** -/
theorem kMixClosed_iff_middleExchange :
    KMixClosed k x₁ x₂ f g ↔ MiddleExchange (leftRel x₁ f) k (rightRelK k x₂ g) := by
  rw [← krejoin_le_kjoint_iff]
  constructor
  · rintro h p ⟨c, q⟩ hv
    exact (kjoint_iff_comp k x₁ x₂ f g c p q).1 (h c p q ((krejoin_iff_viaValue k x₁ x₂ f g c p q).2 hv))
  · intro h c p q hr
    exact (kjoint_iff_comp k x₁ x₂ f g c p q).2 (h p (c, q) ((krejoin_iff_viaValue k x₁ x₂ f g c p q).1 hr))

/-- The assembly's right saturation gives the draft's right transport. -/
theorem rightLift_of_rightSat (h : RightSat k (rightRel x₂ g)) : RightLift k x₁ x₂ g := by
  intro o₁ o₂ e
  obtain ⟨o₂', e', hq⟩ := h (x₁ o₁) (x₂ o₂) (g o₂) e ⟨o₂, rfl, rfl⟩
  exact ⟨o₂', e', hq⟩

end Span

/-! ## Right saturation on the reached middles (a proposal for Book I §6) -/

section Proposal
variable {α μ ν γ : Type}

/-- **Right saturation on the middles the left relation reaches.** -/
def RightSatOn (R : α → μ → Prop) (h : μ → ν) (S : μ → γ → Prop) : Prop :=
  ∀ a m m' c, R a m → h m = h m' → S m' c → S m c

/-- It still gives middle exchange, and keeps the actual left witness. -/
theorem me_of_rightSatOn {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} (hs : RightSatOn R h S) :
    MiddleExchange R h S := by
  rintro a c ⟨v, ⟨m, hR, rfl⟩, ⟨m', hm', hS⟩⟩
  exact ⟨m, hR, hs a m m' c hR hm'.symm hS⟩

theorem rightSatOn_of_rightSat {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} (hs : RightSat h S) :
    RightSatOn R h S := fun _ m m' c _ e hS => hs m m' c e hS

/-- **Strictly weaker than `RightSat`.**  With a left relation that reaches only the middle `true`, the
restricted saturation holds while `RightSat` fails at the unreached middle. -/
theorem rightSatOn_strictly_weaker :
    RightSatOn (fun (_ : Unit) (m : Bool) => m = true) (fun _ : Bool => ()) (fun (m : Bool) (_ : Unit) => m = true) ∧
      ¬ RightSat (fun _ : Bool => ()) (fun (m : Bool) (_ : Unit) => m = true) :=
  ⟨fun _ _ _ _ hR _ _ => hR, fun h => Bool.noConfusion (h false true () rfl rfl)⟩

end Proposal

/-! ## Histories -/

section Histories

open ASIMath ASIMath.Inquiry

variable {T V K O : Type} [LE T] [Std.IsLinearOrder T] {D : Dyn T V} {Ev : O → V → V → Prop}

/-- A prefix over `[a, t]` from `x` with log `l` reaches the present `w`. -/
def prefixRel (D : Dyn T V) (Ev : O → V → V → Prop) (a t : T) (x : V) (l : List (T × O)) (w : V) : Prop :=
  ∃ h : Hist D Ev a t x w, h.ops = l

/-- A continuation over `[t, c]` from the present `w` has log `l` and ends at key `κ`. -/
def contRel (D : Dyn T V) (Ev : O → V → V → Prop) (k : V → K) (t c : T) (w : V) (lκ : List (T × O) × K) :
    Prop :=
  ∃ (z : V) (h : Hist D Ev t c w z), h.ops = lκ.1 ∧ k z = lκ.2

/-- **Composition through the actual present is one history.**  A composite of a prefix and a continuation
gives a history from `x` over `[a, c]` with the concatenated log and the continuation's end key. -/
theorem hist_of_comp (k : V → K) {a t c : T} {x : V} {l₁ l₂ : List (T × O)} {κ : K}
    (h : comp (prefixRel D Ev a t x) (contRel D Ev k t c) l₁ (l₂, κ)) :
    ∃ (z : V) (H : Hist D Ev a c x z), H.ops = l₁ ++ l₂ ∧ k z = κ := by
  obtain ⟨w, ⟨h₁, e₁⟩, ⟨z, h₂, e₂, hκ⟩⟩ := h
  exact ⟨z, h₁.append h₂, by rw [append_ops, e₁, e₂], hκ⟩

/-- **Data-level transport at a key gives the middle exchange of that key** for prefixes and continuations:
whatever a continuation recorded from a present with the same key promises, some continuation from the
present actually reached delivers. -/
theorem history_exchange_of_transport (k : V → K) (hT : TransportData D Ev k) (a t c : T) (x : V) :
    MiddleExchange (prefixRel D Ev a t x) k (contRel D Ev k t c) := by
  refine me_of_rightSatOn fun l₁ w w' lκ hR hk hS => ?_
  obtain ⟨h₁, -⟩ := hR
  obtain ⟨z, h₂, e₂, hκ⟩ := hS
  obtain ⟨z', h₂', hz, hops⟩ := hT t c w' w z (stop_formed h₁) hk.symm h₂
  exact ⟨z', h₂', hops.trans e₂, hz.trans hκ⟩

end Histories

/-! ## The furnace at the burner key -/

namespace Furnace

open ASIMath ASIMath.Inquiry ASIInterp.Dynamics.Furnace

/-- "Attempt, then fail": from `s0` to lockout, at time `0`. -/
def toLockout : Hist fur Ev 0 0 s0 sL :=
  Hist.evt Op.attempt ev_attempt (Hist.evt Op.failAttempt ⟨s1_formed, rfl, rfl⟩ (Hist.done 0 sL sL_formed))

/-- **At the burner key the middle exchange fails.**  A prefix "attempt, failAttempt" reaches lockout (burner
off); a continuation "attempt" is recorded from idle (burner off).  Their keys agree, so the rejoin offers the
log "attempt, failAttempt, attempt"; no furnace history from `s0` has it. -/
theorem furnace_exchange_fails :
    ¬ MiddleExchange (prefixRel fur Ev 0 0 s0) (fun x : Pres => x.burner)
      (contRel fur Ev (fun x : Pres => x.burner) 0 0) := by
  intro hME
  have hv : viaValue (prefixRel fur Ev 0 0 s0) (fun x : Pres => x.burner)
      (contRel fur Ev (fun x : Pres => x.burner) 0 0) [(0, Op.attempt), (0, Op.failAttempt)]
      ([(0, Op.attempt)], false) :=
    ⟨false, ⟨sL, ⟨toLockout, rfl⟩, rfl⟩,
      ⟨s0, rfl, ⟨s1, oneStep (o := Op.attempt) 0 s0_formed ⟨rfl, rfl⟩, rfl, rfl⟩⟩⟩
  obtain ⟨z, H, hops, -⟩ := hist_of_comp (fun x : Pres => x.burner) (hME _ _ hv)
  have hc := stepChain_ops fur_segmentsConstant H
  rw [hops] at hc
  have hr := (run_eq_some_iff _ _ _).2 hc
  have h0 : run [Op.attempt, Op.failAttempt, Op.attempt] s0 = none := by decide
  rw [show List.map Prod.snd ([((0 : ℝ), Op.attempt), (0, Op.failAttempt)] ++ [(0, Op.attempt)]) =
    [Op.attempt, Op.failAttempt, Op.attempt] from rfl, h0] at hr
  cases hr

end Furnace

end Cascade.History
