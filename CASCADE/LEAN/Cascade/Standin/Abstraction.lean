import Cascade.Standin
import Cascade.Abstraction

/-!
# Cascade.Standin.Abstraction — views of completion families, and what a view forgets

* `Cascade.Family.field_view` — a view that is sufficient for a question preserves its exact answer field (the
  set-level form of `Cascade.Abstraction.eval_view`).
* `presence_view_sufficient` — for a route stand-in, forgetting which slots are present is a
  sufficient view for every route question (the answer depends on the edges only) …
* `presence_view_loses_count` — … but not for member-count questions: two completions with the
  same retained edge list and different numbers of members.  The projection has no inverse and
  the count cannot be restored from the view.
* The product of marginals loses a correlation at the level of fields (`Cascade.Family.pair_field_strict`)
  and of listed families (`Cascade.Abstraction.marginals_not_sufficient`).  The quotient of one
  graph can invent passage (`Cascade.Abstraction.zoom_spurious_path`), and the hull of a family can
  invent passage (`Cascade.Family.hull_not_complete`); the stand-in procedures report the hull's result as
  `inconclusive`, never as an answer.
-/

namespace Cascade.Standin.Abstraction
open Cascade Prep Reduce Combined Cascade.Standin

/-- Forgetting presence is sufficient for route questions. -/
theorem presence_view_sufficient {n ℓ : Nat} (p : Standin n) (S T : List (Fin n)) :
    Cascade.Answer.Field p.Γ (fun c => ULinkQ n ℓ S T c.2) =
      Cascade.Answer.Field (Prod.snd '' p.Γ) (ULinkQ n ℓ S T) :=
  Cascade.Family.field_view (fun _ _ => rfl)

/-- A two-slot stand-in: ports `0`, slot `1` of unknown existence, no possible edges. -/
def pCount : Standin 2 :=
  { ports := [⟨0, by decide⟩], named := [], presentLo := [⟨0, by decide⟩],
    maybe := [⟨1, by decide⟩], known := [], possible := [], excluded := [] }

/-- **Information-loss pair.** Two admissible completions with the same retained edge list and
different member counts. -/
theorem presence_view_loses_count :
    ([⟨0, by decide⟩], []) ∈ pCount.Γ ∧ ([⟨0, by decide⟩, ⟨1, by decide⟩], []) ∈ pCount.Γ ∧
      ([⟨0, by decide⟩] : List (Fin 2)).length ≠ ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).length := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by decide⟩ <;>
    simp [pCount, Standin.upSlots]

end Cascade.Standin.Abstraction
