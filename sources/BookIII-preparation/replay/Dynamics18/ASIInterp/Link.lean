import Cascade
import ASIInterp.Thermal

/-!
# ASIInterp.Link — thermal interface temperature in Cascade's determination vocabulary

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Scope: this uses Cascade's *determination* vocabulary only (`HasAnswerKey`/`Determines`/`¬ Determines`); it carries no Cascade reconstruction/composition content, and `Ti` factoring is a direct solve of the balance.

Family `ι` = formed thermal presents (`Th.Φ`).  Query `op = Ti` (interface temperature).

* `Ti_factors`: `Ti` **has an answer key** on the record `(g1, g0, v0, v1)` — i.e. is determined
  (`Cascade.AnswerKey.HasAnswerKey`, `Cascade.Determination.Determines`) — via the weighted mean.
* `Ti_supplied_without_g0`: dropping the lower conductance from the record, `Ti` is **not
  determined** (`¬ Determines`; V2 `SuppliedOn`): two formed presents agree on `(g1, v0, v1)` and differ in `Ti`.  This is the
  determination-level shadow of the connection event of `ASIInterp.Thermal`.
-/

set_option autoImplicit false

namespace ASIInterp.Thermal

open Cascade.Determination Cascade.AnswerKey

abbrev FormedTh := {x : Th // x.Φ}

def ιTh : FormedTh → Th := fun x => x.1

def baseFull : Th → Rat × Rat × Rat × Rat := fun x => (x.g1, x.g0, x.v0, x.v1)

def baseNoG0 : Th → Rat × Rat × Rat := fun x => (x.g1, x.v0, x.v1)

theorem Ti_factors : HasAnswerKey ιTh baseFull Th.Ti := by
  refine ⟨fun b => (b.1 * b.2.2.2 + b.2.1 * b.2.2.1) / (b.1 + b.2.1), ?_⟩
  rintro ⟨x, h1, h2, h3, h4, h5⟩
  simp only [ιTh, baseFull]
  have hpos : x.g1 + x.g0 ≠ 0 := by grind
  have hm : (x.g1 + x.g0) * x.Ti = x.g1 * x.v1 + x.g0 * x.v0 := by grind
  rw [← hm]
  grind

theorem Ti_determined : Determines ιTh baseFull Th.Ti :=
  determines_of_hasAnswerKey _ _ _ Ti_factors

theorem Ti_supplied_without_g0 : ¬ Determines ιTh baseNoG0 Th.Ti := by
  intro h
  have := h (a := ⟨seg1 2, seg1_formed 2⟩) (b := ⟨seg2 2, seg2_formed 2⟩) rfl
  exact event_jump this

end ASIInterp.Thermal
