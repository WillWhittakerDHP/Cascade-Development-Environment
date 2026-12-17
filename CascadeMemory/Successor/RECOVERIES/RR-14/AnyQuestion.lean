import Cascade.Assembly
import Research.B001.LocalAmalg

open B001.Local (FieldEqQ)


/-!
# RR-14 lead: field locality for ANY single question, over all evidences, forces amalgamation

Book I §10.3 says the equivalence of field locality with amalgamation "is for that universal
statement with the identity readout", and that "for one arbitrary question about the inside,
amalgamation suffices but is not necessary".  Read with the evidences still universally
quantified, the second sentence is false: for *every* question `q : X → A`, the field equation
for `q ∘ ins` under every inside and outside evidence already forces amalgamation
(`fieldEq_q_iff_amalg`), because point evidences pin the inside part and the answer `q (ins m)`
is then witnessed on the right-hand side.  The identity readout plays no role.  (Non-necessity
holds only for a fixed pair of evidences: `diag_fixed_evidence`.)  Experimental; not adopted.

`FieldEqQ` and `fieldEq_q_iff_amalg` were first stated here; they are now declared once in
`Research/B001/LocalAmalg.lean` (as `B001.Local.FieldEqQ` and `B001.Local.fieldEqQ_iff_amalg`, a
corollary of B001's T4), which this file imports.
-/

namespace RR14
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}


/-- With a fixed pair of evidences, amalgamation is not necessary: on the diagonal of
`Bool × Bool` (which does not amalgamate over a one-point interface) the field equation holds
for the identity question under the trivial evidences. -/
theorem diag_fixed_evidence :
    FieldEqQ diagS id (fun _ => True) (fun _ => True) ∧ ¬ Amalg diagS := by
  refine ⟨?_, fun h => diag_not_fieldEq ((fieldEq_iff_amalg diagS).2 h _ _)⟩
  ext b
  constructor
  · rintro ⟨m, ⟨hm, -, -⟩, rfl⟩
    refine Set.mem_iUnion.2 ⟨(), Set.mem_iUnion.2 ⟨⟨m, hm, trivial, rfl⟩, ?_⟩⟩
    exact ⟨m, ⟨hm, trivial, rfl⟩, rfl⟩
  · intro hb
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hb
    obtain ⟨-, m, ⟨hm, -, -⟩, rfl⟩ := Set.mem_iUnion.1 hv
    exact ⟨m, ⟨hm, trivial, trivial⟩, rfl⟩

end RR14
