import Cascade.Assembly
import Cascade.Abstraction
import Mathlib.Data.Fintype.Prod
import COMMISSIONS.«B3-A05».exterior.Redundant

open B3A05.Redundant (Depth every_inside_admitted gasAtFixture isolates isolates_not_partwise orgIn orgOut passes)


/-!
**Provenance (B059, formalizer-2).**  Verbatim copy of
`COMMISSIONS/B3-A05/exterior/Redundant.lean` at experimental commit
exp:3559da1cc73d3a95e9812e4c0c7be7614f429560 (sha256 03981276969c4ef1…), the source of card
mf6y7y54.  Only this provenance paragraph is added; every declaration below is unchanged and is
re-elaborated here on the 1.0.1+lean4.36.0 build.
-/

/-!
# Revised model after critique: a seal and a check valve in series (B3-A05, on N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.  `Drain.lean`
keeps the first construction; this file answers the critic's findings 1, 3, 4 and 5 (see
`CRITIC.md` and the README).

**Change of model.**  The fixture route now holds two members in series: the trap (a retained
water seal, a *quantity* `Depth = Fin 4`) and a backwater check valve (a *directional passage
constraint*, named modes `closes` / `stuck`).  Gas reaches the room through the fixture route only
if both pass it; a loose cleanout plug is a parallel route.  The vent is kept for the
organization comparison.  Context: whether the sewer side carries gas on the occasion.

* Local passage meanings (supplied static laws, sewer-to-room direction only): the trap passes
  gas iff `depth = 0`; the valve passes iff `stuck`; the plug iff `loose`; the vent iff `clear`.
* Organization (supplied route enumeration): `orgOut = [[trap, check], [cleanout]]` (vent
  terminates outdoors); `orgIn` adds `[vent]`.
* Whole condition `isolates org x`: every route contains a member that does not pass.  Under
  `orgOut` it is `(trap sealed ∨ valve closes) ∧ plug seated`, which no conjunction of separately
  stated part predicates expresses (`isolates_not_partwise`).
* Readout `odor`, test act `test`, interface `gasAtFixture`, the two laws and the tolerance
  criterion as in `Drain.lean`, with a valve criterion `closes`.

**Fault classes.**  Every part fault and combination is admitted (`every_inside_admitted`).
Excluded by supply, and named as such: a failed test charge (charge law), a missed odor (exact
detection; weakened in `limit_*`), dynamic seal loss during the test (static passage laws), and,
until §6, change of the parts between the evidence's occasion and the question's.
-/

namespace B3A05.Redundant

open Cascade.Answer Cascade.Family Cascade.Assembly


instance {M : Type} (D : Set M) (e : M → Prop) [∀ m, Decidable (m ∈ D)] [DecidablePred e]
    (m : M) : Decidable (m ∈ restrict D e) :=
  inferInstanceAs (Decidable (m ∈ D ∧ e m))


/-! ## 1. Admission retains faults; the whole criterion is not partwise -/


/-! ## 2. The inquiry comparison -/


/-! ## 3. A negative reading needs a detectability premise -/


/-! ## 4. All-parts rules and organization -/


/-! ## 5. The bridge to `field_of_amalg` depends on where the act is placed -/


/-! ## 6. Evidence on one occasion, a question on a later one -/


end B3A05.Redundant
