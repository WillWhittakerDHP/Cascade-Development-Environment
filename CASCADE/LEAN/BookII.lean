import BookI
-- 1. Incidence, participation and grouping
import Organization.Incidence
import Organization.Language.Incidence
-- 2. Hierarchy: Harel's higraphs, finite presentations, interpreted organizations
import Cascade.PriorArt.Harel
import Cascade.FinHigraph
import Cascade.FinHigraph.Meaning
import Cascade.FinHigraph.Separations
import Cascade.Correspondence.Harel
import Cascade.Org
import Organization.Atoms
-- 3. Perspectives, cells, possibility, laws
import Organization.Perspectives
import Organization.CellGen
import Organization.CellScope
import Organization.CellIso
import Organization.ProductMeaning
import Organization.Laws
-- 4. Relations and their lifts
import Organization.Lift
-- 5. Occurrences
import Organization.Occurrence
import Organization.Language.Occurrence
-- 6. Redescription; what survives reorganization
import Organization.Grain
import Organization.Correspondence
import Organization.Redescription
import Organization.Redescription.WithoutSection
import Organization.Redescription.Joint
import Cascade.Invariance
import Cascade.Relations
import Cascade.Reorganization
-- 7–8. Assembly of organizations; integrated cases; the presentation rival
import Organization.Integrated
import Organization.IntegratedLaws
import Organization.Indispensable
import Organization.PerspectiveCells
import Organization.Rival
import Organization.Language.Connections
import Organization.Language.RivalTranslation
-- 9. Inquiry over interpreted organizations: declarative answers, questions as issues, prior art
import Cascade.Exact
import Inquiry.Resolution
import Cascade.PriorArt
import Cascade.Correspondence

/-!
# BookII — the mathematics of organization

The entry point of Book II.  It is built on Book I (it imports `BookI`; `BookI` never imports it).  It
reaches no route, dispatcher, worked-example or verification module; the questions of `Cascade.ask`
over interpreted organizations are answered by `Cascade.Public`.
-/
