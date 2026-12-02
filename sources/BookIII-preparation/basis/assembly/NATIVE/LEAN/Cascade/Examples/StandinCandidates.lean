import Cascade.Answer.StandinCandidates

/-!
# Cascade.Examples.StandinCandidates — named endpoints and candidate endpoints, side by side

A breaker (slot 0) is known to feed a receptacle (slot 1) directly; junction 3 may or may not
exist.  "Is the receptacle fed from the breaker or from junction 3?" is asked twice:

* with **named endpoints** (`Cascade.Standin.answerAt`): the breaker and junction 3 are both meant
  as definite referents.  Where junction 3 does not exist the question has a failed reference, so
  the answer is *yes* or *inapplicable* (`readings_differ`);
* with **candidate endpoints** (`Cascade.Standin.answerAtCandidates`): "from any of these that
  exist".  The breaker exists in every completion and feeds the receptacle, so the answer is
  determined *yes*.

Neither reading is the more natural one in general: it depends on whether the speaker is naming
two things or offering two candidates.  The other results run both routes on single endpoints,
known-present endpoints, an empty list, an endpoint present nowhere, mixed lists, duplicates, an
inconsistent declaration, correlated alternatives, the alternative allowance and gated edges
without a world input; each is checked by the kernel.
-/

namespace Cascade.Examples.StandinCandidates
open Cascade Cascade.Standin Cascade.Answer Prep

/-- Ports 0 and 1 (a breaker and a receptacle) known present, named slot 3 (a junction) possibly
present, a known edge `0 → 1`. -/
def pEx : Standin 4 :=
  ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨3, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩],
   [⟨3, by decide⟩], [⟨0, 1, .always⟩], [], []⟩
def f4 (i : Nat) (h : i < 4 := by decide) : Fin 4 := ⟨i, h⟩
def ask4 (ps : List (Standin 4)) (S T : List (Fin 4)) (ℓ : Nat) : StandinAsk 4 := ⟨ps, S, T, ℓ, none⟩

def named (a : StandinAsk 4) : RouteOut (StandinAns 4) := standinExec 64 100000 a
def cand (a : StandinAsk 4) : RouteOut (StandinAns 4) := standinCandidatesExec 64 100000 a
def verdictOf : RouteOut (StandinAns 4) → Option Verdict
  | .answer v => some v.verdict
  | .decline _ => none

/-- **The readings differ** (sources `{0, 3}`, slot 3 possibly absent, target `1`, the known edge
`0 → 1`): the named question answers `yes` or `inapplicable`; the candidate question answers
`yes`. -/
theorem readings_differ :
    verdictOf (named (ask4 [pEx] [f4 0, f4 3] [f4 1] 1)) = some (.underdetermined ⟨true, false, true⟩) ∧
    verdictOf (cand (ask4 [pEx] [f4 0, f4 3] [f4 1] 1)) = some (.determined .yes) := by decide

/-- **Single endpoints: the two questions agree** (here with an unsettled endpoint). -/
theorem singletons_agree :
    verdictOf (named (ask4 [pEx] [f4 3] [f4 1] 1)) = verdictOf (cand (ask4 [pEx] [f4 3] [f4 1] 1)) ∧
    verdictOf (named (ask4 [pEx] [f4 0] [f4 1] 1)) = verdictOf (cand (ask4 [pEx] [f4 0] [f4 1] 1)) := by
  decide

/-- **Every named endpoint known present: the two questions agree.** -/
theorem present_agree :
    verdictOf (named (ask4 [pEx] [f4 0, f4 1] [f4 1, f4 0] 1)) =
      verdictOf (cand (ask4 [pEx] [f4 0, f4 1] [f4 1, f4 0] 1)) := by decide

/-- **An empty source list**: `no` under the named reading (vacuous presupposition), `inapplicable`
under the candidate reading (no candidate). -/
theorem empty_sources :
    verdictOf (named (ask4 [pEx] [] [f4 1] 1)) = some (.determined .no) ∧
    verdictOf (cand (ask4 [pEx] [] [f4 1] 1)) = some (.determined .inapplicable) := by decide

/-- Slot 2 is declared but present in no completion. -/
def pNo2 : Standin 4 := { pEx with named := [f4 2, f4 3] }

/-- **A target present in no completion is `inapplicable`, not `no`, under both readings.** -/
theorem absent_target :
    verdictOf (named (ask4 [pNo2] [f4 0] [f4 2] 1)) = some (.determined .inapplicable) ∧
    verdictOf (cand (ask4 [pNo2] [f4 0] [f4 2] 1)) = some (.determined .inapplicable) := by decide

/-- **Mixed lists**: a target list with an always-absent slot and a reachable present one. -/
theorem mixed_targets :
    verdictOf (named (ask4 [pNo2] [f4 0] [f4 2, f4 1] 1)) = some (.determined .inapplicable) ∧
    verdictOf (cand (ask4 [pNo2] [f4 0] [f4 2, f4 1] 1)) = some (.determined .yes) := by decide

/-- **Duplicates change nothing.** -/
theorem duplicates :
    verdictOf (cand (ask4 [pEx] [f4 0, f4 3, f4 0] [f4 1, f4 1] 1)) =
      verdictOf (cand (ask4 [pEx] [f4 3, f4 0] [f4 1] 1)) := by decide

/-- Inconsistent declarations: a known edge on a slot that cannot be present. -/
def pBad : Standin 4 := { pEx with known := [⟨0, 2, .always⟩] }

theorem empty_family :
    verdictOf (named (ask4 [pBad] [f4 0] [f4 1] 1)) = some .noAdmissible ∧
    verdictOf (cand (ask4 [pBad] [f4 0] [f4 1] 1)) = some .noAdmissible := by decide

/-- Correlated alternatives: slot 3 present with an edge `3 → 1`, or slot 3 absent. -/
def pWith3 : Standin 4 := { pEx with presentLo := [f4 0, f4 1, f4 3], maybe := [], known := [⟨3, 1, .always⟩] }
def pNo3 : Standin 4 := { pEx with maybe := [], known := [] }

/-- **Correlated alternatives**: where slot 3 exists it reaches 1; where it does not, the sources
`{0, 3}` have no route.  The candidate question answers `yes` or `no`; the named question `yes` or
`inapplicable`. -/
theorem correlated :
    verdictOf (named (ask4 [pWith3, pNo3] [f4 0, f4 3] [f4 1] 1)) = some (.underdetermined ⟨true, false, true⟩) ∧
    verdictOf (cand (ask4 [pWith3, pNo3] [f4 0, f4 3] [f4 1] 1)) = some (.underdetermined ⟨true, true, false⟩) := by
  decide

/-- **The alternative allowance**: both routes stop and report it. -/
theorem allowance :
    standinCandidatesExec 1 100000 (ask4 [pWith3, pNo3] [f4 0] [f4 1] 1) = .decline (.resource "stand-in alternatives" 1) := by
  decide

/-- **Gated edges without a world input**: a missing meaning, never an answer. -/
theorem gated_unsupplied :
    standinCandidatesExec 64 100000 (ask4 [{ pEx with known := [⟨0, 1, .attr 0 0 true⟩] }] [f4 0] [f4 1] 1) =
      .decline (.missingMeaning "gated stand-in edges: the gates' meaning (a world input) is not supplied") := by
  decide

/-- **The candidate question does not conflate absence with a negative answer**: with an absent
target it answers `inapplicable` in every member (`candidates_absent_inap`), never `no`.  (The
no-presupposition reading is excluded and is not defined in the library.) -/
theorem not_conflating (c : List (Fin 4) × List GEdge) (W : World) (h : f4 2 ∉ c.1) :
    answerAtCandidates [f4 0] [f4 2] 1 c W = .inapplicable :=
  candidates_absent_inap 1 W (by simpa using h)

end Cascade.Examples.StandinCandidates

