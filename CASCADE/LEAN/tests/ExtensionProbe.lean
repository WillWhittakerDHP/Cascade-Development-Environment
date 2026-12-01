import Cascade.Answer.Supplied
import Organization.Supplier
import Cascade.Examples.SuppliedLanding

/-!
# An extension probe: a later subject adds vocabulary, lets it vary, and keeps the old answers

Run with `lake env lean tests/ExtensionProbe.lean`.  Nothing here edits a module of either book.

A later subject wants questions about a **marking** of bearers — a new unary vocabulary that neither book
supplies.  It supplies, in this file and only here:

* **its questions** (`MarkedAsk`): a reference input and question of Book I, a declared list of base suppliers
  of the structural relations, and a list of **marking alternatives** — the marking varies over the family;
* **its semantics** (`MarkedCorrect`): the semantic verdict of Book I over the family of every base supplier
  with every marking, read as the constituents of one fresh whole (`MarkedAsk.family`).  It is stated with
  Book I's semantic function, not with any procedure;
* **a certified route** (`viaSuppliedRoute`): the question is translated into a question of Book I's supplied
  setting over the listed family of marked tables, and that setting's executable route is run; the route's
  agreement theorem is the supplied route's agreement composed with the proof that the translation denotes the
  same family (`denote_tables`);
* **its coverage** (`account`): after validation the route declines only at the supplied setting's
  allowances;
* **one supplier taken from an organization** of Book II, tabulated (`Organization.Supplier.tabulate`).

**What is kept, and why** (`conservative`): when the list of marking alternatives is nonempty — every base
supplier has at least one marking — a question that reads no key of the fresh whole gets the verdict it has
over the base suppliers alone.  Without that coverage the old verdict can change (`needs_coverage`): with no
marking alternative the family is empty.  The condition has the same shape as the coverage condition of Book
I's conservative expansion (`Cascade.Family.expand_cover_iff`), but no expansion is constructed here: the
statement is proved directly by the locality of reference semantics (`Cascade.Reference.possibleAnsA_congr`).

**What is not provided.**  The convenience entry of the library and its reply type enumerate the library's own
settings; this setting is asked through `Cascade.askIn` only.
-/

namespace ExtensionProbe
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer

/-- A table extended by a marking: every marked bearer is a constituent of the whole `mark`. -/
def marked (T : AtomTable) (mark : Nat) (m : List Nat) : AtomTable :=
  ⟨max T.wholes (mark + 1), T.entries ++ m.map fun b => (Key.constituent mark, b)⟩

/-- A question of the probe's setting. -/
structure MarkedAsk where
  input : InputA
  /-- the wholes the base suppliers declare; the marking is the next whole -/
  wholes : Nat
  base : List AtomTable
  markings : List (List Nat)
  q : Question

/-- The fresh whole of the marking vocabulary. -/
def MarkedAsk.mark (a : MarkedAsk) : Nat := a.wholes

/-- The family the question is asked over: every base supplier with every marking. -/
def MarkedAsk.family (a : MarkedAsk) : Set Atoms :=
  {A | ∃ T ∈ a.base, ∃ m ∈ a.markings, A = (marked T a.mark m).toAtoms}

/-- **The semantics of the new setting**, stated with Book I's semantic verdict. -/
def MarkedCorrect (a : MarkedAsk) (v : Verdict) : Prop := v = semanticAnswerOver a.family a.input a.q

/-- The marked tables, listed. -/
def MarkedAsk.tables (a : MarkedAsk) : List AtomTable :=
  a.base.flatMap fun T => a.markings.map fun m => marked T a.mark m

/-- The translation into a question of the supplied setting. -/
def MarkedAsk.toSupplied (a : MarkedAsk) : SuppliedAsk :=
  ⟨a.input, .listed (a.wholes + 1) (a.tables.map fun T => ⟨a.wholes + 1, T.entries⟩), a.q⟩

/-- **The translation denotes the family.** -/
theorem denote_tables (a : MarkedAsk) : a.toSupplied.family.denote = a.family := by
  ext A
  simp only [MarkedAsk.toSupplied, SupplierFamily.denote, MarkedAsk.tables, List.map_flatMap,
    List.mem_flatMap, List.mem_map, MarkedAsk.family, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨T, hT, _, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩
    exact ⟨T, hT, m, hm, rfl⟩
  · rintro ⟨T, hT, m, hm, rfl⟩
    exact ⟨_, ⟨T, hT, _, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩

/-- The identifiers of the new setting. -/
inductive MarkedRoute where
  | viaSupplied
  deriving DecidableEq, Repr

/-- **The route by translation**: the supplied setting's executable route, run on the translation. -/
def viaSuppliedRoute (p : SuppliedPolicy) : Route MarkedRoute MarkedAsk Verdict MarkedCorrect where
  id := .viaSupplied
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun a => suppliedExec (some p.states) p.openEntries a.toSupplied
  agree := fun a v _ h => by
    have := supplied_agree (some p.states) p.openEntries a.toSupplied v trivial h
    unfold SuppliedCorrect at this
    unfold MarkedCorrect
    rw [this, denote_tables]; rfl

/-- Validation: the base suppliers name no whole at or above the declared count (so the marking whole is
fresh), and the translated question passes the supplied setting's validation. -/
def validateMarked (a : MarkedAsk) : Option Decline :=
  if a.base.all (fun T => T.entries.all fun e => decide (e.1.whole < a.wholes)) then validateSupplied a.toSupplied
  else some (.malformed "a base supplier names the marking whole or a later one")

def MarkedRoute.info : MarkedRoute → RouteInfo
  | .viaSupplied => { label := "marked/via-supplied", question := "a reference question over every base supplier with every marking"
                      routeDecl := ``ExtensionProbe.viaSuppliedRoute, agreement := ``ExtensionProbe.viaSuppliedRoute
                      classTest := "every validated question"
                      procedure := "translate to the listed family of marked tables; run the supplied evaluator"
                      declines := "the supplied setting's allowances only" }

/-- **The new setting**, a value of Book I's type of settings. -/
@[reducible] def markedSetting : Setting where
  name := "marked reference questions (an extension probe)"
  Q := MarkedAsk
  A := Verdict
  Correct := MarkedCorrect
  Id := MarkedRoute
  routes := [.viaSupplied]
  routes_complete := fun r => by cases r; decide
  info := MarkedRoute.info
  Policy := SuppliedPolicy
  default := SuppliedPolicy.default
  validate := validateMarked
  registry := fun p => [viaSuppliedRoute p]
  distinct := fun _ => ids_nodup_of_eq (l := [.viaSupplied]) rfl (by decide)

theorem validateMarked_supplied {a : MarkedAsk} (h : validateMarked a = none) : validateSupplied a.toSupplied = none := by
  unfold validateMarked at h; split at h
  · exact h
  · cases h

/-- **Coverage**: after validation the route declines only at an allowance. -/
theorem covers (p : SuppliedPolicy) (a : MarkedAsk) (hv : validateMarked a = none) :
    markedSetting.CoversAt p .viaSupplied a :=
  ⟨hv, viaSuppliedRoute p, List.mem_singleton_self _, rfl, rfl, fun _ hd =>
    supplied_declines_resource _ _ _ (validateMarked_supplied hv) hd⟩

/-- Its account: questions refused by validation, and every other question, covered by the one route. -/
def account : markedSetting.Account where
  Class := Bool
  classes := [false, true]
  complete := fun c => by cases c <;> decide
  classify := fun a => (validateMarked a).isNone
  label c := if c then "marked, validated" else "marked, refused by validation"
  claim
    | false => .invalid fun a h e => by
        change validateMarked a = none at e
        rw [e] at h; simp at h
    | true => .covers .viaSupplied (fun p a h => covers p a (by simpa using h)) none

/-- **Soundness, by the generic theorem.** -/
theorem marked_sound {a : MarkedAsk} {v : Verdict} {r : MarkedRoute} (h : askIn markedSetting a = .answered v r) :
    v = semanticAnswerOver a.family a.input a.q :=
  askIn_sound h

/-! ## What the extension keeps -/

theorem marked_holds (T : AtomTable) (mark : Nat) (m : List Nat) {k : Key} (hk : k ≠ Key.constituent mark) (b : Nat) :
    (marked T mark m).toAtoms.holds k b ↔ T.toAtoms.holds k b := by
  simp only [marked, AtomTable.toAtoms, Atoms.holds_ofHolds, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨_, -, he⟩)
    · exact h
    · exact absurd (congrArg Prod.fst he).symm hk
  · exact Or.inl

/-- **Old questions keep their verdict when every base supplier has a marking**: a question that reads no key
of the fresh whole — through its presupposition, body, the constraints or the laws — has over the marked family
the verdict it has over the base suppliers alone. -/
theorem conservative (a : MarkedAsk) (hm : a.markings ≠ [])
    (hq : Key.constituent a.mark ∉ relevantKeys a.input a.q) :
    semanticAnswerOver a.family a.input a.q = semanticAnswerOver {A | ∃ T ∈ a.base, A = T.toAtoms} a.input a.q := by
  unfold semanticAnswerOver
  apply ofPoss_eq_of_has
  intro x
  rw [possSemOver_has, possSemOver_has, possibleAnsOver_iff, possibleAnsOver_iff]
  have agree : ∀ T m, PossibleAnsA (marked T a.mark m).toAtoms a.input a.q x ↔ PossibleAnsA T.toAtoms a.input a.q x :=
    fun T m => possibleAnsA_congr (fun k hk b _ => marked_holds T a.mark m (fun e => hq (e ▸ hk)) b) x
  constructor
  · rintro ⟨_, ⟨T, hT, m, -, rfl⟩, h⟩
    exact ⟨T.toAtoms, ⟨T, hT, rfl⟩, (agree T m).1 h⟩
  · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
    obtain ⟨m, hm'⟩ := List.exists_mem_of_ne_nil _ hm
    exact ⟨_, ⟨T, hT, m, hm', rfl⟩, (agree T m).2 h⟩

/-- **Coverage is needed**: with no marking alternative the family is empty, and every question — old ones
included — has no admissible situation. -/
theorem needs_coverage (a : MarkedAsk) (hm : a.markings = []) :
    semanticAnswerOver a.family a.input a.q = .noAdmissible := by
  have : a.family = ∅ := by
    ext A; simp [MarkedAsk.family, hm]
  rw [this]; exact semanticAnswerOver_empty _ _

/-! ## Asked through the generic entry, with one supplier taken from an organization -/

open Cascade.Examples.SuppliedLanding in
/-- One base supplier is the tabulation of a Book II cell organization; the other is a plain table. -/
def orgTable : AtomTable :=
  Organization.Supplier.tabulate baseOrg [.constituent 0, .constituent 1, .constituent 2, .constituent 3] [0, 1, 2]

def plainTable : AtomTable := ⟨baseOrgWholes, [(.constituent 1, 0), (.constituent 1, 2)]⟩
where baseOrgWholes : Nat := Cascade.Examples.SuppliedLanding.baseOrg.n

/-- A description with candidates `0` and `2`; the base declares the organization's wholes; the marking
alternatives mark `0` or mark `2`. -/
def ask (q : Question) : MarkedAsk :=
  ⟨⟨1, [[some 0, some 2]], [], [], [], []⟩, Cascade.Examples.SuppliedLanding.baseOrg.n, [orgTable, plainTable],
    [[0], [2]], q⟩

/-- An old question: is the described bearer a constituent of whole 1? -/
def qOld : Question := ⟨.tt, .constituent 1 (.d 0)⟩
/-- A new question: is the described bearer marked? -/
def qNew : Question := ⟨.tt, .constituent Cascade.Examples.SuppliedLanding.baseOrg.n (.d 0)⟩

/-- The verdict a reply carries, if any. -/
def verdictOf {ι : Type} : Out ι Verdict → Option Verdict
  | .answered v _ => some v
  | .refused _ => none

#guard validateMarked (ask qOld) == none
-- the old question: the same verdict over the marked family as over the base suppliers alone
#guard verdictOf (askIn markedSetting (ask qOld)) ==
  verdictOf (askIn Setting.supplied ⟨(ask qOld).input, .listed (ask qOld).wholes [orgTable, plainTable], qOld⟩)
#guard verdictOf (askIn markedSetting (ask qOld)) == some (.underdetermined ⟨true, true, false⟩)
-- the new question: open, because the marking varies
#guard verdictOf (askIn markedSetting (ask qNew)) == some (.underdetermined ⟨true, true, false⟩)
-- one marking alternative only: the new question is determined
#guard verdictOf (askIn markedSetting { ask qNew with input := ⟨1, [[some 0]], [], [], [], []⟩, markings := [[0]] }) ==
  some (.determined .yes)
-- without coverage the old question changes: no marking alternative, no admissible situation
#guard verdictOf (askIn markedSetting { ask qOld with markings := [] }) == some .noAdmissible
-- a base supplier that names the marking whole is refused at validation
#guard askIn markedSetting { ask qOld with base := [⟨(ask qOld).wholes + 1, [(.constituent (ask qOld).wholes, 0)]⟩] } ==
  .refused (.invalid (.malformed "a base supplier names the marking whole or a later one"))

end ExtensionProbe
