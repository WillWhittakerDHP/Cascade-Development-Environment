import ASIMath.Organized
import ASIMath.Components

/-!
# ASIMath.OrganizedComponents — a single shared assignment is the one-component case

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Constructed in MathDev-04; its MathDev-04 frozen-candidate review (no selected originals or S5; report in the MathDev-04 return)
is preserved in custody.  Verification and review scope of this version: the MathDev-05 account.  Core Lean only; no Cascade.

`ASIMath.Organized.OPres.Valid` asks every member's law to hold at ONE shared assignment.
`ASIMath.Components.CPres.Valid` allows one shared assignment per component.  This file states the
relationship: at a fixed organization `G`, an organized present is exactly a componentwise present of
the one-component whole `W.compAt G` (`valid_iff_compAt`).  Hence the componentwise account contains the
organized-whole formation at an organization as its one-component case, and the general case is the
independent-completion theorem `exists_valid_iff`.

Scope.  `compAt` is *per organization*: it does not model membership change (events) and it does not
derive a component partition from links.  A whole whose partition varies with the organization needs the
partition to be part of the organization; that is not built here.  No physical premise.
-/

set_option autoImplicit false

namespace ASIMath

/-- The one-component whole of the members of organization `G` of `W`. -/
def OWhole.compAt (W : OWhole) (G : W.O) : CWhole where
  B := {b : W.B // W.mem G b}
  C := Unit
  κ := fun _ => ()
  X := W.X
  St := fun b => W.St b.1
  S := W.S
  V := fun b => W.V b.1
  law := fun b d x σ v => W.law b.1 d x σ v
  bal := fun _ x a r => W.bal G x (fun b hb => a ⟨b, hb⟩ rfl) (fun b hb => r ⟨b, hb⟩ rfl)

/-- The componentwise reading of an organized present (the shared assignment is the single
component's assignment). -/
def OPres.toComp {W : OWhole} (p : OPres W) : CPres (W.compAt p.G) where
  x := p.x
  a := fun b => p.a b.1 b.2
  σ := fun _ => p.σ
  r := fun b => p.r b.1 b.2

/-- **Organized-whole formation at an organization is componentwise formation of its one
component.** -/
theorem OPres.valid_iff_compAt {W : OWhole} (p : OPres W) : p.Valid ↔ p.toComp.Valid := by
  constructor
  · rintro ⟨hl, hb⟩
    exact ⟨fun b => hl b.1 b.2, fun _ => hb⟩
  · rintro ⟨hl, hb⟩
    exact ⟨fun b h => hl ⟨b, h⟩, hb ()⟩

/-- Formation of a one-component whole has exactly the one shared assignment and the balance: the
component-level statement of `exists_valid_iff` specializes to the organized case. -/
theorem exists_valid_compAt {W : OWhole} (G : W.O) (x : W.X)
    (a : ∀ b : {b : W.B // W.mem G b}, W.St b.1) :
    (∃ p : CPres (W.compAt G), p.x = x ∧ p.a = a ∧ p.Valid) ↔
      ∃ (s : W.S) (r : ∀ b : {b : W.B // W.mem G b}, W.V b.1), (W.compAt G).CompValid () x a s r :=
  (exists_valid_iff (W.compAt G) x a).trans
    ⟨fun h => h (), fun h _ => h⟩

end ASIMath
