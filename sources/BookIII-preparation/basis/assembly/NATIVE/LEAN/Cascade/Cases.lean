import Cascade.Technical
import Cascade.Examples
import Cascade.Examples.Standin
import Cascade.Examples.StandinCandidates
import Cascade.Examples.Alternatives
import Cascade.Answer.Examples
import Cascade.DescriptionCount.Examples
import Prep.Examples
import Form.LicensingCases
import Form.Demo
import Form.StandinBridge
import Form.JointMembership
import Form.TypedDemo
import Form.TypedChecks
import Form.ContractChecks
import Form.GlueDemo
import Form.Oracle
import Form.JointDemo
import Form.JointSlotsDemo
import Form.JointPotentialDemo

/-!
# Cascade.Cases — worked examples, countermodels and fixtures

The cases of the books, each a kernel-checked statement about a small input: a positive example of a
theorem, a countermodel to a tempting generalization, or a fixture for a regression.  A case never
proves a general theorem by itself.  `CASES.md` indexes every case by the distinction it tests.
Importing this module imports the whole library.

| module | cases |
|---|---|
| `Cascade.Examples.Organization`, `.Listed`, `.Inference` | finite higraph presentations; listed families and correlation; inference patterns through the reference evaluator |
| `Cascade.Examples.Standin`, `.StandinCandidates`, `.Alternatives` | a concealed branch circuit; named versus candidate endpoints; unknown nesting |
| `Cascade.Answer.Examples` | coverage witnesses, worked questions and adverse controls for `Cascade.ask` |
| `Cascade.DescriptionCount.Examples` | what a description count is not |
| `Prep.Examples` | a missing meaning is not a value; no supply-free procedure |
| `Form.Demo`, `Form.TypedDemo`, `Form.GlueDemo`, `Form.Oracle`, `Form.LicensingCases`, `Form.TypedChecks`, `Form.ContractChecks` | the furnace progression on open presentations and typed accounts, its checks and oracles |
| `Form.StandinBridge` | the closed stand-in catalogue read as an all-closed presentation |
| `Form.JointDemo`, `Form.JointMembership`, `Form.JointSlotsDemo`, `Form.JointPotentialDemo` | joint inquiry; criteria without membership; domain slots in constraints; equivalent presentations, needed supply, culprits and the global audit |
-/
