import Cascade.Answer.Order
import Cascade.Public
import Cascade.Core
import Inquiry
import Inquiry.Evidence
import Prep
import Prep.CatalogueRevision
import Prep.DescentOrder
import Reduce
import Reduce.Settlement
import Ops
import Ops.Region
import Combined
import Combined.Public
import Combined.PublicClass
import Combined.CostAudit
import Form
import Cascade.Family.Fitting
import Cascade.Standin
import Cascade.Standin.Presence
import Cascade.Standin.Candidates
import Cascade.Standin.Refine
import Cascade.Standin.Summary
import Cascade.Standin.Handoff
import Cascade.Standin.HandoffExec
import Cascade.Standin.Abstraction
import Cascade.Alternatives
import Cascade.Reversal
import Cascade.DescriptionCount
import Organization.Supplier

/-!
# Cascade.Technical — the procedures, their contracts and their costs

Everything the books compute with, beside the mathematics of `BookI` and `BookII` and the public
entry `Cascade.Public`: the reference evaluator and its proofs, relevance closure and its ordering,
preparation and reduction of requests, counted execution, the combined-distance cone of the admitted
request route, stand-ins with unknown members, open presentations and typed accounts, joint
inquiry and the adequacy of supplied meanings.  It imports `Cascade.Public`; `Cascade.Public` does
not import it.  No worked example or audit is imported here; those are `Cascade.Cases` and the
verification targets.

| area | modules | what it holds |
|---|---|---|
| reference evaluation | `Cascade.Core` (`Ground`, `Frontier`, `Chain`, `Pipeline`, `Cost`, `EndToEndCost`, `Extension`, `Json`) | grounding to a finite-domain problem, the exact frontier dynamic program, `Cascade.Reference.run` proved equal to `Cascade.semanticAnswer`, its counted cost |
| inquiry | `Inquiry` (`Basic`, `Schema`, `Which`, `Locality`, `Apparent`, `Closure`, `Supply`, `Revision`, `Issue`, `Inspect`, `Mention`, `Countermodels`), `Inquiry.Evidence` | conditioning, observation schemas, the `which` semantics, relevance closure and its checked ordering, evidence acceptance and retraction, the countermodels behind the negative results |
| requests | `Prep`, `Prep.CatalogueRevision`, `Prep.DescentOrder`, `Reduce`, `Reduce.Settlement` | requests before their relations have meaning, supplies, validation, preparation, question-guided reduction |
| counted execution | `Ops`, `Ops.Region` | counted versions of preparation and reduction, the supported class, plan selection |
| combined cone | `Combined`, `Combined.Public`, `Combined.PublicClass`, `Combined.CostAudit` | the combined-distance cone and its operation laws; the admitted request route and its cost model |
| open presentations | `Form` (`Witness`, `Types`, `Typed`, `Glue`, `Public`, `Ops.Alternatives`, `Joint`, `Member`, `Variant`, `Adequacy`, `Progress`, `JointSlots`, `JointPotential`, `JointBridge`) | exact answers over open completion families, typed accounts, gluing, joint inquiry, the adequacy of supplied meanings and the supply a question needs |
| stand-ins | `Cascade.Standin`, `.Presence`, `.Candidates`, `.Refine`, `.Summary`, `.Handoff`, `.HandoffExec`, `.Abstraction` | route questions over interiors with unknown members and connections |
| supplied structure | `Cascade.Reference.Evaluator`, `.VaryingEvaluator`, `Organization.Supplier` | the reference evaluator over a certified supplier and over declared families of suppliers (asked as the setting `Cascade.Answer.Setting.supplied`), and the organization's decider (the higraph evaluator as an instance) |
| other | `Cascade.Alternatives`, `Cascade.Reversal`, `Cascade.DescriptionCount`, `Cascade.Family.Fitting` | listed alternative organizations, edge reversal, counting descriptions, generic family consumers |

`OPERATIONS.md` and the generated `INDEX/` describe each operation with its hypotheses, guarantee,
converses and cost.
-/
