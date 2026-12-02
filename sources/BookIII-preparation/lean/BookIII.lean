-- Historical declarations, verbatim (not new mathematics)
import BookIII.Source.History
import BookIII.Source.HistDuration
import BookIII.Source.Furnace
import BookIII.Source.Basin
import BookIII.Source.Coordinates
-- The first draft's Lean, re-checked against the full definitions
import BookIII.Draft.Span
import BookIII.Draft.Time
import BookIII.Draft.History
import BookIII.Draft.State
-- 1. Histories and their logs
import BookIII.History.Log
import BookIII.History.Places
import BookIII.History.Cuts
import BookIII.History.Joints
import BookIII.History.Transport
import BookIII.History.Keyed
-- 2. Time: thresholds, rates, menus
import BookIII.Time.Threshold
import BookIII.Time.Rate
import BookIII.Time.Menus
import BookIII.Time.CutBridge
-- 3. Records of state and history
import BookIII.Records.Statuses
import BookIII.Records.Forgetting
import BookIII.Records.Recorder
-- 4. From an organization to a present
import BookIII.State.Present
import BookIII.State.Stages
-- 5. The house example and the procedures
import BookIII.Furnace.Orders
import BookIII.Furnace.Field
import BookIII.Furnace.Bucket
import BookIII.Procedures.Evaluator
import BookIII.Time.Ladder
import BookIII.Records.OrderRecord
-- CONTINUATION (30 November 2026, second pass)
-- 6. The recorder as constraints on histories; its stamped special case; regressions; bounded evaluation
import BookIII.Source.G47Partition
import BookIII.Records.Constraint
import BookIII.Records.Stamped
import BookIII.Records.Regressions
import BookIII.Records.Aggregate
import BookIII.Records.Partition
import BookIII.Furnace.AtFour
-- 7. Transport at a key: the counterexample and the exact criterion
import BookIII.History.TransportCriterion
import BookIII.History.KeyedCase
-- 8. Accounts of a present, compared
import BookIII.State.Accounts
-- 9. Ports and consumers for the outstanding source rows (second pass; see CROSSWALK/RECONCILIATION_34.md)
import BookIII.Ports.PortG09
import BookIII.Ports.PortG14
import BookIII.Ports.PortG20
import BookIII.Ports.PortG34
import BookIII.Ports.PortG37
import BookIII.Ports.PortG41
import BookIII.Ports.PortG54G55
import BookIII.Ports.Gen2Standing
import BookIII.Ports.Gen8Modes
import BookIII.Ports.E1E2Adverse
import BookIII.Ports.FittingBridge
import BookIII.Ports.MathTestsNative
import BookIII.Ports.PresentsBridge
import BookIII.Ports.Gen3Fixtures
-- 10. Clauses anchored at occurrences
import BookIII.Records.Anchored

/-!
# BookIII — state, time and history (research)

The entry of the Book III research library: it imports every claimed result.  The library is downstream of the
Books I–II second assembly (`cascade`, unmodified) and of the monolith-free historical ASI modules
(`ASISource`, byte-identical).  Reading order and commentary: `../BOOK/BookIII.md`.
-/
