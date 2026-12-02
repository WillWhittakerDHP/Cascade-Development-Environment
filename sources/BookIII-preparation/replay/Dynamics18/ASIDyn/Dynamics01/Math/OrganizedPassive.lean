import ASIMath.Organized
import ASIDyn.Dynamics01.Math.SharedEvent

/-!
# ASIDyn.Dynamics01.Math.OrganizedPassive — an organized whole as a passive part

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics01 construction.  Connects `SharedEvent.Reform` to the accepted `ASIMath.Organized` vocabulary.

`ASIMath.Organized` already separates, in a present `OPres W`, the **bearer** (`OPres.bearer`: the organization `G`
with its installed data `a`), the **exogenous reference** `x`, and the **re-formed part** `(σ, r)` established by
formation (`OPres.Valid`).  Its events (`OEvent`) keep the exogenous reference and move the borne condition.  A
passive response to a connected partner is the complementary change: the bearer is kept and the reference moves.

* `orgReform W`: the `Reform` account of an organized whole — bearer `OPres.bearer`, reference `x`.
* `orgRe_iff`: its re-formation relation is "both valid, same organization and installed data".
* `orgRe_not_oevent`: no change of the exogenous reference is an `OEvent`, for every family of allowed moves (this
  is the definition of `OEvent`; the hypothesis is only that the references differ).  In particular a re-formation at
  a changed reference is not an event of `orgDyn`; it is an event of `OneWay.reDyn` (`OneWay.run_passive`).
* `orgSolv_iff`: solvability at a bearer and a reference is existence of a valid completion `(σ, r)` at that
  reference (the `ok` field of `OWhole.presAt x`, unfolded).
* `orgSeg_re`: inside a segment of `orgDyn` any two presents are related by re-formation (same bearer, formed at
  every instant): the relation a segment maintains between its instants is the one the shared event imposes at one
  instant.  No continuity is involved.

Scope.  Definitional bridges.  No organized whole is shown here to be solvable at any reference; the thermal witness
of `ASIInterp.Dynamics` uses a plain junction record, not an `OWhole`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.Move

noncomputable section

variable {W : OWhole}

/-- The passive account of an organized whole: it bears its organization with the installed data, and is formed at
its exogenous reference. -/
def orgReform (W : OWhole) : Reform (OPres W) (Σ G : W.O, Asg W.St (W.mem G)) W.X where
  bearer := OPres.bearer
  ref := fun p => p.x

/-- Re-formation of an organized present: both valid, the same organization and installed data. -/
theorem orgRe_iff (p q : OPres W) :
    (orgReform W).Re OPres.Valid p q ↔ p.Valid ∧ q.Valid ∧ q.bearer = p.bearer :=
  Iff.rfl

/-- **A change of the exogenous reference is not an `OEvent`** (events keep it); in particular a re-formation at a
changed reference is not one. -/
theorem orgRe_not_oevent (al : Allowed W) {p q : OPres W} (hne : q.x ≠ p.x) : ¬ OEvent al p q :=
  fun h => hne h.2.2.1

/-- **Solvability is existence of a valid completion** of the borne condition at the reference. -/
theorem orgSolv_iff (G : W.O) (a : Asg W.St (W.mem G)) (x : W.X) :
    (orgReform W).Solv OPres.Valid ⟨G, a⟩ x ↔
      ∃ op : W.S × (∀ b, W.mem G b → W.V b), OPres.Valid (W := W) ⟨G, x, a, op.1, op.2⟩ := by
  constructor
  · rintro ⟨⟨G', x', a', σ, r⟩, hv, hb, hx⟩
    have hb' : (⟨G', a'⟩ : Σ G : W.O, Asg W.St (W.mem G)) = ⟨G, a⟩ := hb
    have hx' : x' = x := hx
    cases hb'
    subst hx'
    exact ⟨(σ, r), hv⟩
  · rintro ⟨op, hv⟩
    exact ⟨⟨G, x, a, op.1, op.2⟩, hv, rfl, rfl⟩

section Seg
variable {T : Type} [LE T] [Std.IsLinearOrder T]

/-- **Within a segment every two presents are related by re-formation**: `orgDyn` segments are formed throughout
and keep the bearer. -/
theorem orgSeg_re {al : Allowed W} {Lreg : ILaw T (OPres W)}
    {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)} {a b : T} {f : T → OPres W}
    (h : (orgDyn al Lreg hunit).L.Adm a b f) {s t : T} (hs₁ : a ≤ s) (hs₂ : s ≤ b) (ht₁ : a ≤ t)
    (ht₂ : t ≤ b) : (orgReform W).Re OPres.Valid (f s) (f t) :=
  ⟨h.1 s hs₁ hs₂, h.1 t ht₁ ht₂, (h.2.1 t ht₁ ht₂).trans (h.2.1 s hs₁ hs₂).symm⟩

end Seg

end

end ASIMath.Dynamics
