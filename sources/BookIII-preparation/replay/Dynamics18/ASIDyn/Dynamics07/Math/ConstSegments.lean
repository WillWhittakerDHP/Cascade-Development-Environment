import ASIMath.Trace

/-!
# ASIDyn.Dynamics07.Math.ConstSegments — constant-segment laws fit segments at every key

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics07 construction.  Generic; one lemma.

`segFit_ofFormation_const`: for a dynamics built by `Dyn.ofFormation` whose regularity law is `ConstOn id` ("the
present is constant on the segment"), `SegFit` holds at EVERY key.  The transferred segment is rest at the new
start; its trace is the constant trace of the witnessed segment.  The lemma needs exactly that regularity law; it
says nothing for a law that lets the present move.  (The inherited `segFit_of_rest` is the corresponding statement
with "the KEY is constant on segments and rest is admitted" as premises.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.RecordBridge

open ASIMath

universe u v w

/-- **Constant-segment laws fit segments at every key.**  If the regularity law of the dynamics says the present
is constant on a segment, rest at the new start is admissible and has the constant trace of the witnessed
segment. -/
theorem segFit_ofFormation_const {T : Type u} {V : Type v} {K : Type w} [LE T] [Std.IsLinearOrder T]
    (Φ : V → Prop) (E : V → V → Prop)
    (hunit : ∀ (a : T) (x : V), Φ x → (ConstOn (fun x : V => x) : ILaw T V).Adm a a (fun _ => x))
    (hE : ∀ {x y : V}, E x y → Φ x ∧ Φ y) (π : V → K) :
    SegFit (Dyn.ofFormation Φ (ConstOn (fun x : V => x)) E hunit hE) π := by
  intro a c p _ hp x' hx' hπ
  refine ⟨fun _ => x', ⟨fun _ _ _ => hx', fun _ _ _ => rfl⟩, rfl, fun t h1 h2 => ?_⟩
  have e : p t = p a := hp.2 t h1 h2
  show π x' = π (p t)
  rw [e]
  exact hπ

end ASIMath.Dynamics.RecordBridge
