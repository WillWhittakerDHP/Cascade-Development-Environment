-- Part I. Families and answer fields
import BookI.Families
import Cascade.Supply
import Cascade.Sufficiency
import Cascade.Agreement
-- Part II. Composition through middles; reachability through a separating interface
import Cascade.Relational
import Cascade.Excursion
-- Part III. Assembly
import Cascade.Assembly
-- Part IV. A general language of inquiry
import Cascade.Language.Basic
import Cascade.Language.Preservation
import Cascade.Language.Polarity
import Cascade.Language.Table
import Cascade.Language.Examples
-- Part V. Partial presentations
import Form.Pres
import Form.Check
import Form.Graph
import Form.Glue
import Form.Identity
import Form.OpenGlue
import Form.OpenGlue.Excursion
import Cascade.Language.Routes
import Form.Witness
import Form.Typed
import Form.Assemble
import Form.Ops.Basic
import Form.Ops.Decompose
import Form.Ops.Checks
import Form.Ops.Frame
import Form.Ops.Revise
import Form.Ops.Attach
import Form.Ops.AttachSource
import Form.Ops.Individuate
import Form.Ops.Alternatives
-- Part VI. Reference and attribution
import Cascade.Reference
import Cascade.Reference.Consequences
import Cascade.Language.Reference
import Form.Joint
import Form.JointSlots
import Form.JointPotential
import Form.JointLimits
-- Prior art of inquiry: partitions of questions; incomplete information
import Cascade.PriorArt.Partition
import Cascade.PriorArt.Incomplete

/-!
# BookI — the mathematics of inquiry

The entry point of Book I.  Its import closure contains no module about how situations are organized
(no hierarchy, higraph, interpreted organization or `Organization` module); `scripts/check_books.py`
checks this on the compiled import graph.  It reaches no route, dispatcher, worked-example or
verification module; those are `Cascade.Public`, `Cascade.Technical` and `Cascade.Cases`.
-/
