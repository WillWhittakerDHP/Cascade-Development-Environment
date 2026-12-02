import BookIII.History.Keyed
import Mathlib.Data.Set.Image

/-!
# Cascade.Port.G09 — G09 `TermWitness` against the keyed joining criterion (rows G15b, A-Gen/G09)

Native Book III draft.  No `sorry`, no new axiom.  Checked with
`cd current/lean && lake env lean lean_drafts/PortG09.lean`.

Source read: `history/asi/returns/Generalization/09/candidate/ASI_Generalization09.lean` (v3 final,
SHA-256 `8db8d791…`), where `TermWitness` is defined at L187 and characterized at L202
(`image_coarseJoin_eq_iff`).  Definitions marked RESTATED repeat the source bodies verbatim, with the
universe levels fixed at `Type` (the level of `Cascade.Relational`).

## What is tested

The first draft's gap G 15b says that `TermWitness` is "15.2(b) after coarsening the right reading".  In the
draft, 15.2(b) is the UNKEYED criterion (`BookIII.Span.MixClosed`) and 15.2(c) the KEYED one (`KMixClosed`);
in the current book (§5.1) both are `Cascade.Relational.MiddleExchange`, for the right relations
`rightRel` and `rightRelK` (the one that also reports the key).

## Result

* `termWitness_iff_middleExchange`, `termWitness_iff_mixClosed`, `termWitness_iff_keyed_rightRel`:
  `TermWitness k A R w` IS the unkeyed criterion, for the junction span whose right reading is coarsened by
  `w` (`supplies R w`).  The key `k` occurs only as the exchange map (the middle is coarsened to `K` in
  `viaValue`: `viaValue_iff_coarse`); it is NOT reported by the right relation.
* `kTermWitness_iff_middleExchange`, `kTermWitness_iff_kMixClosed`, `kTermWitness_iff_keyed_rightRelK`:
  retaining the reported key in the right relation (`suppliesK`, i.e. `Cascade.History.rightRelK`) gives a
  different predicate, `KTermWitness` (the witness is at the SAME key); it characterizes exactness of the
  keyed terminal readout (`image_coarseJoint_eq_iff`), a statement G09 does not have (G09's joint readout
  keeps the supplied value itself: the case `w = id`, `kTermWitness_id_iff`).
* **Separation** (`termWitness_not_keyed`, `middleExchange_unkeyed_not_keyed`): on G09's own finite example
  `TermWitness` holds and `KTermWitness` fails.  So `TermWitness` is NOT an instance of the keyed criterion
  at the junction key; G 15b is correct only in its unkeyed reading.
  `kTermWitness_not_out`, `out_not_kTermWitness`: the keyed terminal test and G09's `OutWitness` are
  incomparable.
* **All prefixes under a law** (`all_prefix_iff`, `all_prefix_keyed_iff`, `keyDeterminesAvail_iff_rightSat`):
  quantified over every prefix set inside the law, the unkeyed and the keyed tests coincide, and both are
  Book I right saturation (`RightSat`) of `supplies R w` on the law; the witness is then the actual prefix
  present (`all_prefix_keeps_actual`).  The keyed/unkeyed gap is a one-prefix phenomenon.
* **Left reading** (`middleExchange_iff_forall_termWitness`, `termWitness_not_fibrewise`): G09's prefix set
  `A` has a trivial left reading.  Middle exchange for a left relation `L` is `TermWitness` on EVERY fibre
  `{m | L a m}`; `TermWitness` on the pooled set does not give it.
* **Book III histories** (`history_exchange_iff_termWitness`, `kTermWitness_of_transport`,
  `furnace_termWitness_fails`): the history middle exchange of `BookIII.History.Keyed` is `TermWitness`
  (identity reading) at every prefix log; `TransportData` gives the keyed test with the actual reached
  present; at the furnace's burner key the test fails for the prefix log "attempt, failAttempt".

Not ported: the Dynamics10 schedule bridge and the thermal instance (`ASI_Generalization09_Schedule.lean`,
`ASI_Generalization09_Thermal.lean`), which need the historical `ASIDyn.Dynamics10` modules.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Port.G09

open Set Cascade.Relational BookIII.Span Cascade.History

/-! ## The G09 data, restated -/

section Data
variable {X Y K W : Type}

/-- RESTATED `ASI.Generalization09.suppliers` (L93). -/
def suppliers (R : X → Y → Prop) (u : Y) : Set X := {x | R x u}

/-- RESTATED `ASI.Generalization09.exactJoin` (L96). -/
def exactJoin (A : Set X) (R : X → Y → Prop) : Set Y := {u | ∃ x ∈ A, R x u}

/-- RESTATED `ASI.Generalization09.coarseJoin` (L99). -/
def coarseJoin (k : X → K) (A : Set X) (R : X → Y → Prop) : Set Y :=
  {u | ∃ a ∈ A, ∃ b, R b u ∧ k a = k b}

/-- RESTATED `ASI.Generalization09.exactJoint` (L103). -/
def exactJoint (k : X → K) (A : Set X) (R : X → Y → Prop) : Set (K × Y) :=
  {p | ∃ x ∈ A, R x p.2 ∧ k x = p.1}

/-- RESTATED `ASI.Generalization09.coarseJoint` (L107). -/
def coarseJoint (k : X → K) (A : Set X) (R : X → Y → Prop) : Set (K × Y) :=
  {p | p.1 ∈ k '' A ∧ p.1 ∈ k '' suppliers R p.2}

/-- RESTATED `ASI.Generalization09.OutWitness` (L182). -/
def OutWitness (k : X → K) (A : Set X) (R : X → Y → Prop) : Prop :=
  ∀ a ∈ A, ∀ b u, R b u → k a = k b → ∃ x ∈ A, R x u

/-- RESTATED `ASI.Generalization09.TermWitness` (L187). -/
def TermWitness (k : X → K) (A : Set X) (R : X → Y → Prop) (w : Y → W) : Prop :=
  ∀ a ∈ A, ∀ b u, R b u → k a = k b → ∃ x ∈ A, ∃ u', R x u' ∧ w u' = w u

/-- NEW.  The terminal test with the junction key retained: the backing present has the SAME key. -/
def KTermWitness (k : X → K) (A : Set X) (R : X → Y → Prop) (w : Y → W) : Prop :=
  ∀ a ∈ A, ∀ b u, R b u → k a = k b → ∃ x ∈ A, ∃ u', R x u' ∧ w u' = w u ∧ k x = k a

/-! ## The two legs -/

/-- Left leg: the junction presents the prefix reaches (trivial left reading). -/
def reach (A : Set X) : Unit → X → Prop := fun _ m => m ∈ A

/-- Right leg, read through `w`: from the middle `m` the suffix supplies a value with reading `t`. -/
def supplies (R : X → Y → Prop) (w : Y → W) : X → W → Prop := fun m t => ∃ u, R m u ∧ w u = t

/-- Right leg that also reports the key of the middle (`Cascade.History.rightRelK` for this span). -/
def suppliesK (k : X → K) (R : X → Y → Prop) (w : Y → W) : X → K × W → Prop :=
  fun m cq => k m = cq.1 ∧ supplies R w m cq.2

variable (k : X → K) (A : Set X) (R : X → Y → Prop) (w : Y → W)

/-- The exact terminal support is the composite through the actual middle. -/
theorem comp_iff_exact (t : W) : comp (reach A) (supplies R w) () t ↔ t ∈ w '' exactJoin A R := by
  constructor
  · rintro ⟨m, hm, u, hu, rfl⟩; exact ⟨u, ⟨m, hm, hu⟩, rfl⟩
  · rintro ⟨u, ⟨m, hm, hu⟩, rfl⟩; exact ⟨m, hm, u, hu, rfl⟩

/-- **The coarsened middle.**  The coarse terminal support is the composite through the VALUE `k m` of
the middle: the middle `X` is coarsened to `K`. -/
theorem viaValue_iff_coarse (t : W) :
    viaValue (reach A) k (supplies R w) () t ↔ t ∈ w '' coarseJoin k A R := by
  constructor
  · rintro ⟨v, ⟨a, ha, rfl⟩, ⟨b, hb, u, hu, rfl⟩⟩; exact ⟨u, ⟨a, ha, b, hu, hb.symm⟩, rfl⟩
  · rintro ⟨u, ⟨a, ha, b, hu, e⟩, rfl⟩; exact ⟨k a, ⟨a, ha, rfl⟩, ⟨b, e.symm, u, hu, rfl⟩⟩

/-- **G 15b, unkeyed reading.**  `TermWitness` is middle exchange of the key for the reached presents and
the right relation coarsened by `w`.  The key is the exchange map only. -/
theorem termWitness_iff_middleExchange :
    TermWitness k A R w ↔ MiddleExchange (reach A) k (supplies R w) := by
  constructor
  · rintro h ⟨⟩ t ⟨v, ⟨a, ha, rfl⟩, ⟨b, hb, u, hu, rfl⟩⟩
    obtain ⟨x, hx, u', hu', e⟩ := h a ha b u hu hb.symm
    exact ⟨x, hx, u', hu', e⟩
  · intro h a ha b u hu e
    obtain ⟨x, hx, u', hu', e'⟩ := h () (w u) ⟨k a, ⟨a, ha, rfl⟩, ⟨b, e.symm, u, hu, rfl⟩⟩
    exact ⟨x, hx, u', hu', e'⟩

/-- The source characterization (L202), re-derived through middle exchange. -/
theorem image_coarseJoin_eq_iff :
    w '' coarseJoin k A R = w '' exactJoin A R ↔ TermWitness k A R w := by
  rw [termWitness_iff_middleExchange]
  constructor
  · intro h a t hv
    cases a
    exact (comp_iff_exact A R w t).2 (h ▸ (viaValue_iff_coarse k A R w t).1 hv)
  · intro h
    ext t
    exact ⟨fun ht => (comp_iff_exact A R w t).1 (h () t ((viaValue_iff_coarse k A R w t).2 ht)),
      fun ht => (viaValue_iff_coarse k A R w t).1 (comp_le_viaValue ((comp_iff_exact A R w t).2 ht))⟩

/-- **G 15b on the draft's span.**  `TermWitness` is the UNKEYED criterion `MixClosed` (draft 15.2(b)) of the
junction span of `BookIII.Span` (use 3), with the right reading `jg` coarsened by `w`. -/
theorem termWitness_iff_mixClosed :
    TermWitness k A R w ↔
      MixClosed k (jL (· ∈ A)) (jR R) (jf (· ∈ A)) (fun o => w (jg R o)) := by
  constructor
  · rintro h ⟨a, ha⟩ ⟨⟨b, u⟩, hb⟩ e
    obtain ⟨x, hx, u', hu', e'⟩ := h a ha b u hb e
    exact ⟨⟨x, hx⟩, ⟨(x, u'), hu'⟩, rfl, rfl, e'⟩
  · intro h a ha b u hb e
    obtain ⟨⟨x, hx⟩, ⟨⟨x', u'⟩, hR⟩, e', -, hu⟩ := h ⟨a, ha⟩ ⟨(b, u), hb⟩ e
    have e1 : x = x' := e'
    subst e1
    exact ⟨x, hx, u', hR, hu⟩

/-- The same through `BookIII.History.Keyed`: middle exchange for the right relation `rightRel`, which does
not report the key. -/
theorem termWitness_iff_keyed_rightRel :
    TermWitness k A R w ↔
      MiddleExchange (leftRel (jL (· ∈ A)) (jf (· ∈ A))) k (rightRel (jR R) (fun o => w (jg R o))) :=
  (termWitness_iff_mixClosed k A R w).trans (mixClosed_iff_middleExchange k _ _ _ _)

/-! ## Retaining the reported key in the right relation -/

/-- **Keyed.**  `KTermWitness` is middle exchange for the right relation that reports the key. -/
theorem kTermWitness_iff_middleExchange :
    KTermWitness k A R w ↔ MiddleExchange (reach A) k (suppliesK k R w) := by
  constructor
  · rintro h ⟨⟩ ⟨c, t⟩ ⟨v, ⟨a, ha, rfl⟩, ⟨b, hb, hc, u, hu, rfl⟩⟩
    obtain ⟨x, hx, u', hu', e, ek⟩ := h a ha b u hu hb.symm
    exact ⟨x, hx, (ek.trans hb.symm).trans hc, u', hu', e⟩
  · intro h a ha b u hu e
    obtain ⟨x, hx, hc, u', hu', e'⟩ :=
      h () (k a, w u) ⟨k a, ⟨a, ha, rfl⟩, ⟨b, e.symm, e.symm, u, hu, rfl⟩⟩
    exact ⟨x, hx, u', hu', e', hc⟩

/-- `KTermWitness` is the KEYED criterion `KMixClosed` (draft 15.2(c)) of the same coarsened span. -/
theorem kTermWitness_iff_kMixClosed :
    KTermWitness k A R w ↔
      KMixClosed k (jL (· ∈ A)) (jR R) (jf (· ∈ A)) (fun o => w (jg R o)) := by
  constructor
  · rintro h ⟨a, ha⟩ ⟨⟨b, u⟩, hb⟩ e
    obtain ⟨x, hx, u', hu', e', ek⟩ := h a ha b u hb e
    exact ⟨⟨x, hx⟩, ⟨(x, u'), hu'⟩, rfl, ek, rfl, e'⟩
  · intro h a ha b u hb e
    obtain ⟨⟨x, hx⟩, ⟨⟨x', u'⟩, hR⟩, e', ek, -, hu⟩ := h ⟨a, ha⟩ ⟨(b, u), hb⟩ e
    have e1 : x = x' := e'
    subst e1
    exact ⟨x, hx, u', hR, hu, ek⟩

/-- The same through `BookIII.History.Keyed`: the reported key sits in `rightRelK`. -/
theorem kTermWitness_iff_keyed_rightRelK :
    KTermWitness k A R w ↔
      MiddleExchange (leftRel (jL (· ∈ A)) (jf (· ∈ A))) k
        (rightRelK k (jR R) (fun o => w (jg R o))) :=
  (kTermWitness_iff_kMixClosed k A R w).trans (kMixClosed_iff_middleExchange k _ _ _ _)

/-- **Exactness of the keyed terminal readout** `(junction key, reading of the supplied value)`. -/
theorem image_coarseJoint_eq_iff :
    Prod.map id w '' coarseJoint k A R = Prod.map id w '' exactJoint k A R ↔ KTermWitness k A R w := by
  constructor
  · intro h a ha b u hu e
    have hm : (k a, w u) ∈ Prod.map id w '' coarseJoint k A R :=
      ⟨(k a, u), ⟨⟨a, ha, rfl⟩, ⟨b, hu, e.symm⟩⟩, rfl⟩
    rw [h] at hm
    obtain ⟨⟨c, u'⟩, ⟨x, hx, hR, hk⟩, e'⟩ := hm
    have e1 : c = k a := congrArg Prod.fst e'
    have e2 : w u' = w u := congrArg Prod.snd e'
    exact ⟨x, hx, u', hR, e2, hk.trans e1⟩
  · intro h
    apply Subset.antisymm
    · rintro _ ⟨⟨c, u⟩, ⟨⟨a, ha, hc⟩, ⟨b, hb, hc'⟩⟩, rfl⟩
      have hc : k a = c := hc
      have hc' : k b = c := hc'
      obtain ⟨x, hx, u', hu', e, ek⟩ := h a ha b u hb (hc.trans hc'.symm)
      exact ⟨(c, u'), ⟨x, hx, hu', ek.trans hc⟩, Prod.ext rfl e⟩
    · rintro _ ⟨⟨c, u⟩, ⟨x, hx, hR, hk⟩, rfl⟩
      exact ⟨(c, u), ⟨⟨x, hx, hk⟩, ⟨x, hR, hk⟩⟩, rfl⟩

/-- Keyed implies unkeyed. -/
theorem KTermWitness.termWitness (h : KTermWitness k A R w) : TermWitness k A R w := by
  intro a ha b u hu e
  obtain ⟨x, hx, u', hu', e', -⟩ := h a ha b u hu e
  exact ⟨x, hx, u', hu', e'⟩

/-- RESTATED order (L223): the output test implies the terminal test. -/
theorem TermWitness.of_outWitness (h : OutWitness k A R) : TermWitness k A R w := by
  intro a ha b u hu e
  obtain ⟨x, hx, hR⟩ := h a ha b u hu e
  exact ⟨x, hx, u, hR, rfl⟩

/-- With the identity reading the keyed terminal test is G09's joint criterion: G01 `CommonWitness` (as
restated in `BookIII.Span`) for every supplied value. -/
theorem kTermWitness_id_iff :
    KTermWitness k A R id ↔ ∀ u, CommonWitness k (· ∈ A) (fun x => R x u) := by
  constructor
  · intro h u a ha b hb e
    obtain ⟨x, hx, u', hu', e', ek⟩ := h a ha b u hb e
    have e2 : u' = u := e'
    subst e2
    exact ⟨x, hx, hu', ek⟩
  · intro h a ha b u hu e
    obtain ⟨x, hx, hR, ek⟩ := h u a ha b hu e
    exact ⟨x, hx, u, hR, rfl, ek⟩

/-- A sufficient condition that keeps the actual prefix present: right saturation on the reached middles
(`Cascade.History.RightSatOn`, book §5.2). -/
theorem kTermWitness_of_rightSatOn (h : RightSatOn (reach A) k (supplies R w)) :
    KTermWitness k A R w := by
  intro a ha b u hu e
  obtain ⟨u', hu', e'⟩ := h () a b (w u) ha e ⟨u, hu, rfl⟩
  exact ⟨a, ha, u', hu', e', rfl⟩

end Data

/-! ## Separation: G09's own finite example -/

namespace Example

/-- RESTATED `ASI.Generalization09.Example.kE` (L292). -/
def kE : Fin 3 → Bool := fun x => decide (x = 0)

/-- RESTATED `ASI.Generalization09.Example.RE` (L295). -/
def RE : Fin 3 → Unit → Prop := fun x _ => x = 0 ∨ x = 2

/-- RESTATED `ASI.Generalization09.Example.AE` (L297). -/
def AE : Set (Fin 3) := {0, 1}

theorem outWitness_AE : OutWitness kE AE RE :=
  fun _ _ _ _ _ _ => ⟨0, Or.inl rfl, Or.inl rfl⟩

theorem termWitness_AE : TermWitness kE AE RE id :=
  TermWitness.of_outWitness kE AE RE id outWitness_AE

/-- The keyed test fails: the coarse match (prefix `1`, supplier `2`) is at key `false`, and the only
prefix present that supplies anything, `0`, is at key `true`. -/
theorem not_kTermWitness_AE : ¬ KTermWitness kE AE RE id := by
  intro h
  obtain ⟨x, hx, u', hR, -, ek⟩ := h 1 (Or.inr rfl) 2 () (Or.inr rfl) rfl
  rcases hx with rfl | rfl
  · exact absurd ek (by decide)
  · rcases hR with h | h <;> exact absurd h (by decide)

/-- **`TermWitness` is not an instance of the keyed criterion at the junction key.** -/
theorem termWitness_not_keyed : TermWitness kE AE RE id ∧ ¬ KTermWitness kE AE RE id :=
  ⟨termWitness_AE, not_kTermWitness_AE⟩

/-- The same separation as two middle exchanges that differ only in the right relation. -/
theorem middleExchange_unkeyed_not_keyed :
    MiddleExchange (reach AE) kE (supplies RE id) ∧ ¬ MiddleExchange (reach AE) kE (suppliesK kE RE id) :=
  ⟨(termWitness_iff_middleExchange kE AE RE id).1 termWitness_AE,
    fun h => not_kTermWitness_AE ((kTermWitness_iff_middleExchange kE AE RE id).2 h)⟩

/-- Output test without the keyed terminal test. -/
theorem out_not_kTermWitness : OutWitness kE AE RE ∧ ¬ KTermWitness kE AE RE id :=
  ⟨outWitness_AE, not_kTermWitness_AE⟩

/-- Keyed terminal test without the output test: one key, a constant reading, and a value supplied only
from outside the prefix. -/
theorem kTermWitness_not_out :
    KTermWitness (fun _ : Bool => ()) {true} (fun (m : Bool) (u : Bool) => u = m) (fun _ : Bool => ()) ∧
      ¬ OutWitness (fun _ : Bool => ()) {true} (fun (m : Bool) (u : Bool) => u = m) := by
  refine ⟨fun a ha _ _ _ _ => ⟨a, ha, a, rfl, rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨x, hx, hR⟩ := h true rfl false false rfl rfl
  have hx' : x = true := hx
  subst hx'
  exact Bool.noConfusion hR

/-- **Pooling the prefix loses the left reading.**  `TermWitness` holds on `{0, 1}` and fails on the
sub-prefix `{1}` (the source's `ex_spurious_only`, L328). -/
theorem termWitness_not_fibrewise : TermWitness kE AE RE id ∧ ¬ TermWitness kE {1} RE id := by
  refine ⟨termWitness_AE, fun h => ?_⟩
  obtain ⟨x, hx, u', hR, -⟩ := h 1 rfl 2 () (Or.inr rfl) rfl
  have hx' : x = 1 := hx
  subst hx'
  rcases hR with h | h <;> exact absurd h (by decide)

/-- The keyed test does not need right saturation on the reached middles. -/
theorem kTermWitness_not_rightSatOn :
    KTermWitness (fun _ : Bool => ()) univ (fun (m : Bool) (_ : Unit) => m = true) id ∧
      ¬ RightSatOn (reach (univ : Set Bool)) (fun _ : Bool => ())
        (supplies (fun (m : Bool) (_ : Unit) => m = true) id) := by
  refine ⟨fun _ _ _ u _ _ => ⟨true, trivial, u, rfl, rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨_, hu, -⟩ := h () false true () trivial rfl ⟨(), rfl, rfl⟩
  exact Bool.noConfusion hu

end Example

/-! ## A nontrivial left reading: middle exchange is `TermWitness` on every fibre -/

section Fibre
variable {α X Y K W : Type}

/-- **Middle exchange, fibre by fibre.**  For a left relation `L` with inputs `a`, middle exchange for the
right relation coarsened by `w` is `TermWitness` on each set `{m | L a m}` of middles reached from one
input.  G09's `A` is the case of one input. -/
theorem middleExchange_iff_forall_termWitness (L : α → X → Prop) (k : X → K) (R : X → Y → Prop)
    (w : Y → W) :
    MiddleExchange L k (supplies R w) ↔ ∀ a, TermWitness k {m | L a m} R w := by
  constructor
  · intro h a m hm b u hu e
    obtain ⟨x, hx, u', hu', e'⟩ := h a (w u) ⟨k m, ⟨m, hm, rfl⟩, ⟨b, e.symm, u, hu, rfl⟩⟩
    exact ⟨x, hx, u', hu', e'⟩
  · rintro h a t ⟨v, ⟨m, hm, rfl⟩, ⟨b, hb, u, hu, rfl⟩⟩
    obtain ⟨x, hx, u', hu', e⟩ := h a m hm b u hu hb.symm
    exact ⟨x, hx, u', hu', e⟩

theorem supplies_id (R : X → Y → Prop) : supplies R id = R := by
  funext m t
  exact propext ⟨fun ⟨u, hu, e⟩ => (show u = t from e) ▸ hu, fun h => ⟨t, h, rfl⟩⟩

end Fibre

/-! ## All prefixes under a law -/

section Law
variable {X Y K W : Type}

/-- RESTATED `ASI.Generalization09.restrictR` (L392). -/
def restrictR (Adm : Set X) (R : X → Y → Prop) : X → Y → Prop := fun b u => b ∈ Adm ∧ R b u

/-- RESTATED `ASI.Generalization09.KeyDeterminesAvail` (L400) in the unfolded form of the source's
`keyDeterminesAvail_iff` (L405); the source defines it through the pre-assembly
`Cascade.Determination.Determines` on the subtype of the law. -/
def KeyDeterminesAvail (k : X → K) (Adm : Set X) (R : X → Y → Prop) (w : Y → W) : Prop :=
  ∀ a b, a ∈ Adm → b ∈ Adm → k a = k b → w '' {u | R a u} = w '' {u | R b u}

variable (k : X → K) (Adm : Set X) (R : X → Y → Prop) (w : Y → W)

/-- **The all-prefix criterion is Book I right saturation on the law.** -/
theorem keyDeterminesAvail_iff_rightSat :
    KeyDeterminesAvail k Adm R w ↔
      RightSat (fun m : {x : X // x ∈ Adm} => k m.1) (fun (m : {x : X // x ∈ Adm}) t => supplies R w m.1 t) := by
  constructor
  · rintro h ⟨m, hm⟩ ⟨m', hm'⟩ t e ⟨u, hu, rfl⟩
    have hmem : w u ∈ w '' {u | R m u} := by
      rw [h m m' hm hm' e]; exact ⟨u, hu, rfl⟩
    obtain ⟨u', hu', e'⟩ := hmem
    exact ⟨u', hu', e'⟩
  · intro h a b ha hb e
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨u', hu', e'⟩ := h ⟨b, hb⟩ ⟨a, ha⟩ (w u) e.symm ⟨u, hu, rfl⟩
      exact ⟨u', hu', e'⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨u', hu', e'⟩ := h ⟨a, ha⟩ ⟨b, hb⟩ (w u) e ⟨u, hu, rfl⟩
      exact ⟨u', hu', e'⟩

/-- Under the all-prefix criterion the backing present is the actual prefix present. -/
theorem all_prefix_keeps_actual (h : KeyDeterminesAvail k Adm R w) {a b : X} {u : Y} (ha : a ∈ Adm)
    (hb : b ∈ Adm) (hu : R b u) (e : k a = k b) : ∃ u', R a u' ∧ w u' = w u := by
  have hmem : w u ∈ w '' {u | R a u} := by
    rw [h a b ha hb e]; exact ⟨u, hu, rfl⟩
  obtain ⟨u', hu', e'⟩ := hmem
  exact ⟨u', hu', e'⟩

/-- Native form of the source's `all_prefix_terminal_iff` (L437), with the keyed conclusion. -/
theorem all_prefix_keyed_iff :
    (∀ A : Set X, A ⊆ Adm → KTermWitness k A (restrictR Adm R) w) ↔ KeyDeterminesAvail k Adm R w := by
  constructor
  · intro h
    have incl : ∀ a b, a ∈ Adm → b ∈ Adm → k a = k b → w '' {u | R b u} ⊆ w '' {u | R a u} := by
      rintro a b ha hb e _ ⟨u, hu, rfl⟩
      obtain ⟨x, hx, u', ⟨-, hu'⟩, e', -⟩ :=
        h {a} (singleton_subset_iff.2 ha) a rfl b u ⟨hb, hu⟩ e
      have hx' : x = a := hx
      subst hx'
      exact ⟨u', hu', e'⟩
    exact fun a b ha hb e => Subset.antisymm (incl b a hb ha e.symm) (incl a b ha hb e)
  · intro h A hA a ha b u hu e
    obtain ⟨u', hu', e'⟩ := all_prefix_keeps_actual k Adm R w h (hA ha) hu.1 hu.2 e
    exact ⟨a, ha, u', ⟨hA ha, hu'⟩, e', rfl⟩

/-- The source's `all_prefix_terminal_iff` (L437) in witness form. -/
theorem all_prefix_iff :
    (∀ A : Set X, A ⊆ Adm → TermWitness k A (restrictR Adm R) w) ↔ KeyDeterminesAvail k Adm R w := by
  constructor
  · intro h
    have incl : ∀ a b, a ∈ Adm → b ∈ Adm → k a = k b → w '' {u | R b u} ⊆ w '' {u | R a u} := by
      rintro a b ha hb e _ ⟨u, hu, rfl⟩
      obtain ⟨x, hx, u', ⟨-, hu'⟩, e'⟩ :=
        h {a} (singleton_subset_iff.2 ha) a rfl b u ⟨hb, hu⟩ e
      have hx' : x = a := hx
      subst hx'
      exact ⟨u', hu', e'⟩
    exact fun a b ha hb e => Subset.antisymm (incl b a hb ha e.symm) (incl a b ha hb e)
  · intro h A hA
    exact KTermWitness.termWitness k A _ w ((all_prefix_keyed_iff k Adm R w).2 h A hA)

/-- **Over all prefixes inside a law, the unkeyed and the keyed terminal tests coincide.** -/
theorem all_prefix_term_iff_keyed :
    (∀ A : Set X, A ⊆ Adm → TermWitness k A (restrictR Adm R) w) ↔
      (∀ A : Set X, A ⊆ Adm → KTermWitness k A (restrictR Adm R) w) :=
  (all_prefix_iff k Adm R w).trans (all_prefix_keyed_iff k Adm R w).symm

end Law

/-! ## Book III histories -/

section Histories

open ASIMath ASIMath.Inquiry

variable {T V K O : Type} [LE T] [Std.IsLinearOrder T] {D : Dyn T V} {Ev : O → V → V → Prop}

/-- **The history middle exchange of `BookIII.History.Keyed` is `TermWitness` at every prefix log**
(identity reading of "continuation log and end key"). -/
theorem history_exchange_iff_termWitness (k : V → K) (a t c : T) (x : V) :
    MiddleExchange (prefixRel D Ev a t x) k (contRel D Ev k t c) ↔
      ∀ l, TermWitness k {m | prefixRel D Ev a t x l m} (contRel D Ev k t c) id := by
  rw [← middleExchange_iff_forall_termWitness, supplies_id]

/-- **Data-level transport gives the keyed terminal test, for any reading and any prefix log**, with the
actual reached present as the backing present. -/
theorem kTermWitness_of_transport (k : V → K) (hT : TransportData D Ev k) (a t c : T) (x : V)
    (l : List (T × O)) {W : Type} (w : List (T × O) × K → W) :
    KTermWitness k {m | prefixRel D Ev a t x l m} (contRel D Ev k t c) w := by
  rintro m ⟨h₁, e₁⟩ b lκ ⟨z, h₂, e₂, hκ⟩ hk
  obtain ⟨z', h₂', hz, hops⟩ := hT t c b m z (stop_formed h₁) hk.symm h₂
  exact ⟨m, ⟨h₁, e₁⟩, lκ, ⟨z', h₂', hops.trans e₂, hz.trans hκ⟩, rfl, rfl⟩

end Histories

namespace Furnace

open ASIMath ASIMath.Inquiry ASIInterp.Dynamics.Furnace Cascade.History.Furnace

/-- **At the burner key the terminal test fails for the prefix log "attempt, failAttempt"** (the instance
behind `Cascade.History.Furnace.furnace_exchange_fails`, at one named prefix log). -/
theorem furnace_termWitness_fails :
    ¬ TermWitness (fun x : Pres => x.burner)
      {m | prefixRel fur Ev 0 0 s0 [(0, Op.attempt), (0, Op.failAttempt)] m}
      (contRel fur Ev (fun x : Pres => x.burner) 0 0) id := by
  intro h
  obtain ⟨x, hx, u', hu', e⟩ :=
    h sL ⟨toLockout, rfl⟩ s0 ([(0, Op.attempt)], false)
      ⟨s1, oneStep (o := Op.attempt) 0 s0_formed ⟨rfl, rfl⟩, rfl, rfl⟩ rfl
  have e' : u' = ([(0, Op.attempt)], false) := e
  subst e'
  obtain ⟨z, H, hops, -⟩ := hist_of_comp (fun x : Pres => x.burner) ⟨x, hx, hu'⟩
  have hc := stepChain_ops fur_segmentsConstant H
  rw [hops] at hc
  have hr := (run_eq_some_iff _ _ _).2 hc
  have h0 : run [Op.attempt, Op.failAttempt, Op.attempt] s0 = none := by decide
  rw [show List.map Prod.snd ([((0 : ℝ), Op.attempt), (0, Op.failAttempt)] ++ [(0, Op.attempt)]) =
    [Op.attempt, Op.failAttempt, Op.attempt] from rfl, h0] at hr
  cases hr

end Furnace

end Cascade.Port.G09
