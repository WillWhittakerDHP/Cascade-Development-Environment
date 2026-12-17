import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.Card

/-!
# BookIII.Source.Coordinates — earlier coordinate and persistence witnesses, verbatim

Historical source, not new mathematics.

* `Preservation.Basis` — byte-for-byte excerpts of the recovered MathDev16
  `Preservation/Basis/HistoryCoordinates.lean` (`history/asi_earlier/`): a change over time is consistent where
  the same two claims at one time collide; occurrence position and regime are independent coordinates; a
  version triple is three separately revisable coordinates; world change and record change are independent,
  and no single index tracks both.  Its two statements through the earlier `Cascade.Determination.DeterminedOn`
  (`witnessFamily_independent`, `product_family_independent`) are omitted; the remainder uses no earlier
  Cascade declaration.
* `CascadePositive.DirectionPersistence` — byte-for-byte excerpts of the Gen5 candidate
  `DirectionPersistence.lean` (`history/gen5/candidate/`): a persistence identity is a SUPPLIED cross-stage
  criterion; material continuity and custody continuity are both internally consistent and assign one later
  record to disjoint earlier bearers.  Its two statements through Gen5's `SuppliedOn`/`DeterminedOn` are
  omitted and re-read with the current definitions in `BookIII.State.Stages`.
-/

set_option autoImplicit false

namespace Preservation.Basis

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: Pv  (source lines 43-45)
/-- The three values of `p`, reused from `BasisWitnesses` in spirit (kept local to stay independent). -/
inductive Pv | p60 | p100 | p200
  deriving DecidableEq
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: Hist  (source lines 47-48)
/-- A history assigns the state (here just `p`) to each time index (years). -/
abbrev Hist := Nat → Pv
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: atTime  (source lines 50-51)
/-- The history-indexed entry content "`h(t).p = v`". -/
def atTime (t : Nat) (v : Pv) : Set Hist := {h | h t = v}
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: atState  (source lines 53-54)
/-- The same assertion read on a single-state possibility domain (no time index). -/
def atState (v : Pv) : Set Pv := {x | x = v}
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: change_is_consistent  (source lines 56-58)
/-- Recovers BAS-08: on the history-support domain, `h(2019).p=60 ∧ h(2023).p=200` is nonempty. -/
theorem change_is_consistent : (atTime 2019 .p60 ∩ atTime 2023 .p200).Nonempty :=
  ⟨fun t => if t = 2019 then .p60 else .p200, by simp [atTime]⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: single_state_change_explodes  (source lines 60-62)
/-- Recovers BAS-08 (contrast): on a single-state possibility domain the same two assertions collide. -/
theorem single_state_change_explodes : atState .p60 ∩ atState .p200 = ∅ := by
  ext x; cases x <;> simp [atState]
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: same_time_conflict_empty  (source lines 64-70)
/-- Recovers BAS-08 (contrast): incompatible SIMULTANEOUS claims (same time index) stay inconsistent
on the history domain. -/
theorem same_time_conflict_empty : atTime 2019 .p60 ∩ atTime 2019 .p200 = ∅ := by
  ext h
  simp only [atTime, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  exact absurd (h1.symm.trans h2) (by decide)
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: atTime_inter_nonempty_of_ne  (source lines 72-76)
/-- Generalisation (this module's, not a source claim): claims at distinct times are always jointly
consistent; at the same time, iff the values agree. -/
theorem atTime_inter_nonempty_of_ne {t t' : Nat} (ht : t ≠ t') (v w : Pv) :
    (atTime t v ∩ atTime t' w).Nonempty :=
  ⟨fun s => if s = t then v else w, by simp [atTime, Ne.symm ht]⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: collapse_projection  (source lines 78-80)
/-- The restriction of a history to one time index is the single-state reading; the history witness
projects to a single-state collision at no index (the conflict is created by dropping the index). -/
theorem collapse_projection (t : Nat) (v : Pv) : (fun h : Hist => h t) ⁻¹' atState v = atTime t v := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: Reading  (source lines 86-89)
/-- A reading carries an occurrence POSITION and a regime COORDINATE VALUE (types kept apart). -/
structure Reading (Pos Reg : Type) where
  occ : Pos
  reg : Reg
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: Regime  (source lines 91-93)
/-- The regime values used by the four named witnesses. -/
inductive Regime | seasonal | ratedLoad | rainEvent | preRecall | postRecall
  deriving DecidableEq
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: crack1  (source lines 95-97)
/-- Named witness 1 (same regime, different occurrence): the same crack measured after two comparable
seasonal cycles (occurrences 1 and 2). -/
def crack1 : Reading Nat Regime := ⟨1, .seasonal⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: crack2  (source lines 98-98)
def crack2 : Reading Nat Regime := ⟨2, .seasonal⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: appliance1  (source lines 99-100)
/-- Named witness 2: the same appliance under the same load before and after repair. -/
def appliance1 : Reading Nat Regime := ⟨1, .ratedLoad⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: appliance2  (source lines 101-101)
def appliance2 : Reading Nat Regime := ⟨2, .ratedLoad⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: wall1  (source lines 102-103)
/-- Named witness 3: the same wall tested after two comparable rain events. -/
def wall1 : Reading Nat Regime := ⟨1, .rainEvent⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: wall2  (source lines 104-104)
def wall2 : Reading Nat Regime := ⟨2, .rainEvent⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: recallBefore  (source lines 105-107)
/-- Named witness 4 (different regime, same occurrence): the recall arrives; the house does not
change (occurrence 3 both times). -/
def recallBefore : Reading Nat Regime := ⟨3, .preRecall⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: recallAfter  (source lines 108-108)
def recallAfter : Reading Nat Regime := ⟨3, .postRecall⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: same_regime_different_occurrence  (source lines 110-115)
/-- Recovers H15 (VII.1), direction 1: three named witnesses, same regime and different occurrence. -/
theorem same_regime_different_occurrence :
    (crack1.reg = crack2.reg ∧ crack1.occ ≠ crack2.occ) ∧
    (appliance1.reg = appliance2.reg ∧ appliance1.occ ≠ appliance2.occ) ∧
    (wall1.reg = wall2.reg ∧ wall1.occ ≠ wall2.occ) := by
  refine ⟨?_, ?_, ?_⟩ <;> exact ⟨rfl, by decide⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: different_regime_same_occurrence  (source lines 117-120)
/-- Recovers H15 (VII.1), direction 2: different regime, same occurrence. -/
theorem different_regime_same_occurrence :
    recallBefore.occ = recallAfter.occ ∧ recallBefore.reg ≠ recallAfter.reg :=
  ⟨rfl, by decide⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: evt3_identification_false  (source lines 122-131)
/-- Recovers H15 (VII.1): EVT-3's identification "position index = regime index" (occurrence equal iff
regime equal) is false.  The proof uses ONE failing direction only (`crack1`/`crack2`: same regime, different
occurrence); the other direction (different regime, same occurrence) is `different_regime_same_occurrence`
and is not used in this proof.  "Position index = regime index" is modelled by this module as
`occ = occ ↔ reg = reg` (the author's reading). -/
theorem evt3_identification_false :
    ¬ ∀ a b : Reading Nat Regime, a.occ = b.occ ↔ a.reg = b.reg := by
  intro h
  have h1 := (h crack1 crack2).2 rfl
  exact absurd h1 (by decide)
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: Coord  (source lines 160-162)
/-- The three version coordinates `T` (theory/types/external law), `D` (house structure), `E` (evidence). -/
inductive Coord | T | D | E
  deriving DecidableEq
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: instance : Fintype Coord := ⟨{.T, .D, .E}, by intro x; cases x <;> decide⟩  (source lines 164-164)
instance : Fintype Coord := ⟨{.T, .D, .E}, by intro x; cases x <;> decide⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: VerTriple  (source lines 166-170)
/-- A record version (version triple), one natural number per component of `Γ(h) = T ∪ D(h) ∪ E(h)`. -/
structure VerTriple where
  T : Nat
  D : Nat
  E : Nat
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: VerTriple.proj  (source lines 172-174)
/-- The value of coordinate `c`. -/
def VerTriple.proj (v : VerTriple) : Coord → Nat
  | .T => v.T | .D => v.D | .E => v.E
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: VerTriple.bump  (source lines 176-181)
/-- Revising component `c` (bump). -/
def VerTriple.bump (c : Coord) (v : VerTriple) : VerTriple :=
  match c with
  | .T => { v with T := v.T + 1 }
  | .D => { v with D := v.D + 1 }
  | .E => { v with E := v.E + 1 }
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: three_coordinates  (source lines 183-184)
/-- Recovers H15 (VII.2, count): exactly three coordinates. -/
theorem three_coordinates : Fintype.card Coord = 3 := by decide
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: proj_bijective  (source lines 186-193)
/-- Recovers H15 (VII.2): a version triple is exactly an assignment of one value per coordinate (the
coordinates are the components of the definition, none dropped and none added). -/
theorem proj_bijective : Function.Bijective (fun v : VerTriple => v.proj) := by
  constructor
  · intro v w h
    have hT := congrFun h .T; have hD := congrFun h .D; have hE := congrFun h .E
    cases v; cases w; simp_all [VerTriple.proj]
  · intro f; exact ⟨⟨f .T, f .D, f .E⟩, by funext c; cases c <;> rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: bump_separate  (source lines 195-198)
/-- Recovers H15 (VII.2, separate revisability): bumping `c` changes `c` and leaves the others fixed. -/
theorem bump_separate (c c' : Coord) (v : VerTriple) :
    (VerTriple.bump c v).proj c' = if c' = c then v.proj c' + 1 else v.proj c' := by
  cases c <;> cases c' <;> simp [VerTriple.bump, VerTriple.proj]
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: TracksChange  (source lines 200-202)
/-- A single index `idx` TRACKS the change of an observable `f` iff it differs exactly when `f` does. -/
def TracksChange {H I A : Type} (idx : H → I) (f : H → A) : Prop :=
  ∀ h h', idx h ≠ idx h' ↔ f h ≠ f h'
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: no_common_change_index  (source lines 204-212)
/-- Generic underdetermination (the content behind "a single history index fails by UNDERDETERMINATION"):
if some pair differs in `f` but agrees in `g`, no single index tracks both. -/
theorem no_common_change_index {H I A B : Type} (f : H → A) (g : H → B) {h h' : H}
    (hf : f h ≠ f h') (hg : g h = g h') (idx : H → I) :
    ¬ (TracksChange idx f ∧ TracksChange idx g) := by
  rintro ⟨h1, h2⟩
  have a : idx h ≠ idx h' := (h1 h h').2 hf
  have b : ¬ g h ≠ g h' := fun x => x hg
  exact b ((h2 h h').1 a)
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: no_single_version_index  (source lines 214-219)
/-- Recovers H15 (VII.2, the failed stronger form): no single index on version triples tracks both
`T`-changes and `D`-changes (witness: `(0,0,0)` vs `(1,0,0)`). -/
theorem no_single_version_index (idx : VerTriple → Nat) :
    ¬ (TracksChange idx (fun v => v.T) ∧ TracksChange idx (fun v => v.D)) :=
  no_common_change_index (fun v : VerTriple => v.T) (fun v => v.D)
    (h := ⟨0, 0, 0⟩) (h' := ⟨1, 0, 0⟩) (by simp) rfl idx
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: Snap  (source lines 223-224)
/-- A snapshot: (world state, record state), here Booleans. -/
abbrev Snap := Bool × Bool
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: JHist  (source lines 226-227)
/-- A joint history. -/
abbrev JHist := Nat → Snap
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: worldChanges  (source lines 229-229)
def worldChanges (h : JHist) (t : Nat) : Prop := (h t).1 ≠ (h (t + 1)).1
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: recordChanges  (source lines 230-230)
def recordChanges (h : JHist) (t : Nat) : Prop := (h t).2 ≠ (h (t + 1)).2
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: world_changes_record_not  (source lines 232-234)
/-- Recovers H15 (VII.3), direction 1: the house changes and the record does not (unobserved change). -/
theorem world_changes_record_not : ∃ h : JHist, worldChanges h 0 ∧ ¬ recordChanges h 0 :=
  ⟨fun t => (decide (t ≥ 1), false), by simp [worldChanges, recordChanges]⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: record_changes_world_not  (source lines 236-238)
/-- Recovers H15 (VII.3), direction 2: the record changes and the house does not (a law entry). -/
theorem record_changes_world_not : ∃ h : JHist, recordChanges h 0 ∧ ¬ worldChanges h 0 :=
  ⟨fun t => (false, decide (t ≥ 1)), by simp [worldChanges, recordChanges]⟩
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: no_single_history_index  (source lines 240-245)
/-- Recovers H15 (VII.3): a single index on snapshots cannot track both world-change and
record-change (the world-only-change pair `(false,false)`/`(true,false)` already refutes it; the
record-only-change pair gives the same conclusion, see `no_single_history_index'`). -/
theorem no_single_history_index (idx : Snap → Nat) :
    ¬ (TracksChange idx Prod.fst ∧ TracksChange idx Prod.snd) :=
  no_common_change_index Prod.fst Prod.snd (h := (false, false)) (h' := (true, false)) (by simp) rfl idx
-- END EXCERPT

-- BEGIN EXCERPT asi_earlier/Preservation/Basis/HistoryCoordinates.lean :: no_single_history_index'  (source lines 247-250)
theorem no_single_history_index' (idx : Snap → Nat) :
    ¬ (TracksChange idx Prod.fst ∧ TracksChange idx Prod.snd) := fun h =>
  no_common_change_index Prod.snd Prod.fst (h := (false, false)) (h' := (false, true)) (by simp) rfl idx
    ⟨h.2, h.1⟩
-- END EXCERPT

end Preservation.Basis

namespace CascadePositive.DirectionPersistence

-- BEGIN EXCERPT gen5/candidate/DirectionPersistence.lean :: Staged  (source lines 30-36)
/-- A two-stage presentation with a supplied identity criterion. -/
structure Staged (E L S D : Type) where
  slot₀ : E → S
  desc₀ : E → D
  slot₁ : L → S
  desc₁ : L → D
  crit  : E → L → Bool
-- END EXCERPT

-- BEGIN EXCERPT gen5/candidate/DirectionPersistence.lean :: Consistent  (source lines 38-41)
/-- Internal consistency of a criterion: single-valued forward and backward. -/
def Consistent {E L S D : Type} (P : Staged E L S D) : Prop :=
  (∀ e l l', P.crit e l = true → P.crit e l' = true → l = l') ∧
  (∀ e e' l, P.crit e l = true → P.crit e' l = true → e = e')
-- END EXCERPT

-- BEGIN EXCERPT gen5/candidate/DirectionPersistence.lean :: seat  (source lines 43-50)
/-- The fixture: bearers `false` (the original occupant, `a`) and `true` (`b`); one later record.
Slot 0 is the seat. `a` sits in the seat at stage 0; the later record sits in the same seat with
the same description. Criterion `mat? = false` is custody / registration continuity (the seat's
record continues its occupant, `a`); `mat? = true` is material continuity (the record continues
`b`, whose material it carries). -/
def seat (mat? : Bool) : Staged Bool Unit Bool Bool :=
  ⟨fun e => e, fun e => e, fun _ => false, fun _ => false,
   fun e _ => if mat? then e else !e⟩
-- END EXCERPT

-- BEGIN EXCERPT gen5/candidate/DirectionPersistence.lean :: n12_both_consistent  (source lines 52-54)
theorem n12_both_consistent : Consistent (seat false) ∧ Consistent (seat true) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro a b c <;> (try cases a) <;> (try cases b) <;>
    (try cases c) <;> simp [seat]
-- END EXCERPT

-- BEGIN EXCERPT gen5/candidate/DirectionPersistence.lean :: n12_same_position_and_description  (source lines 56-59)
/-- Same position and same description: the later record and the earlier `a`. -/
theorem n12_same_position_and_description (m : Bool) :
    (seat m).slot₁ () = (seat m).slot₀ false ∧ (seat m).desc₁ () = (seat m).desc₀ false :=
  ⟨rfl, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT gen5/candidate/DirectionPersistence.lean :: n12_disjoint_assignment  (source lines 61-64)
/-- The two criteria assign the same later record to DISJOINT earlier bearers. -/
theorem n12_disjoint_assignment :
    (seat false).crit false () = true ∧ (seat false).crit true () = false ∧
    (seat true).crit true () = true ∧ (seat true).crit false () = false := by decide
-- END EXCERPT

-- BEGIN EXCERPT gen5/candidate/DirectionPersistence.lean :: posDesc  (source lines 66-69)
/-- THE NONCOLLAPSE: over the family of the two criteria, all position and description data is
identical, and whether the later record IS the earlier `a` is not determined by it. -/
def posDesc : Staged Bool Unit Bool Bool → (Bool → Bool) × (Bool → Bool) × Bool × Bool :=
  fun P => (P.slot₀, P.desc₀, P.slot₁ (), P.desc₁ ())
-- END EXCERPT

-- BEGIN EXCERPT gen5/candidate/DirectionPersistence.lean :: shared_primitive_insufficient  (source lines 81-88)
/-- SHARED-PRIMITIVE TEST, answered in the negative. What N-12 shares with N-19 is only the
separation of an earlier and a later stage (here: two carriers); no ORDER on stages is used, and
nothing from `Sit` enters. Two presentations with identical stage carriers and identical
position/description data differ only in the supplied criterion, so no stage structure alone
fixes persistence: N-12 needs its one extra supplied component. -/
theorem shared_primitive_insufficient :
    posDesc (seat false) = posDesc (seat true) ∧ (seat false).crit false () ≠ (seat true).crit false () :=
  ⟨rfl, by decide⟩
-- END EXCERPT

end CascadePositive.DirectionPersistence
