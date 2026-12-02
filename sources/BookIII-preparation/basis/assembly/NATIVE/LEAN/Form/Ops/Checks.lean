import Form.Ops.Decompose

/-!
# Form.Ops.Checks — executable premise checks for `expose`

The Boolean check `exposeB` of the premise of `expose`, proved sound (`exposeB_sound`), and the
checked operation `exposeC`: an operation whose premise fails is refused, not misapplied.  The
checked forms of the other operations sit with them (`attachC` in `Form.Ops.Attach`, `introB` in
`Form.Ops.Individuate`).

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ## Executable premise checks (operations are refused, not misapplied) -/

/-- Executable `ExposeOK`. -/
def exposeB (P : Pres) (w : Nat) (parts : List Nat) : Bool :=
  decide (w ∈ P.refs) && decide (w ∈ P.openI) && parts.all (fun p => !decide (p ∈ P.refs)) &&
  decide parts.Nodup && P.mentionsOK && P.struct && P.term

theorem exposeB_sound {P : Pres} {w : Nat} {parts : List Nat} (h : P.exposeB w parts = true) :
    ExposeOK P w parts := by
  simp only [exposeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **Checked exposure**: refused (`none`) unless `ExposeOK` holds — in particular a point or a
closed whole is never silently turned into a whole with new parts (that would be an interior
revision, a scope change, not an unfolding). -/
def exposeC (P : Pres) (w : Nat) (parts : List Nat) (opn present : Bool) : Option Pres :=
  if P.exposeB w parts then some (P.expose w parts opn present) else none

theorem exposeC_fieldA {P Q : Pres} {w : Nat} {parts : List Nat} {opn : Bool}
    (h : P.exposeC w parts opn false = some Q) {S T : List Nat} (hS : ∀ x ∈ S, x ∈ P.refs)
    (hT : ∀ y ∈ T, y ∈ P.refs) (ℓ : Nat) : Q.fieldA S T ℓ = P.fieldA S T ℓ := by
  unfold exposeC at h
  split at h
  · rename_i hb; simp only [Option.some.injEq] at h; subst h
    exact fieldA_expose_eq (exposeB_sound hb) hS hT ℓ
  · cases h

end Pres
end Form
