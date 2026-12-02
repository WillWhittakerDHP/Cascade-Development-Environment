import Form.JointLimits
import Form.JointSlotsDemo

/-!
# Form.JointPotentialDemo — equivalent constraint lists, worked

Each input below comes in two or more constraint lists that hold together under every reading of
the slot instances, at every situation meeting the other conditions (`ConsEquiv`).  By
`Form.Joint.JInput.crSpace_agreeOn` they have one reading space on the stratum, hence one adequacy
and one adequate answer; the computations confirm it.  For each, the listed stratum of
`Form.JointSlots` is computed alongside.

* §1 Packaging beyond one conjunction: a resolution of two clauses, a De Morgan form, a reordering,
  a repeated conjunct (with `Form.JointSlotsDemo.Jpack`).
* §2 A list with no admissible member under any reading, written with a slot and without.
* §3 A slot mentioned without effect: the supplied meaning of the idle slot leaves its contract,
  which matters nowhere.
* §4 The slot read at two descriptions that every situation refers to the same referent.
* §5 Two slots: the supplied meaning of one is unfaithful exactly where the other's reading is
  needed.
* §6 Faithfulness is not filtered by the supplied meaning: the stratum of the packaged list equals
  the family the supplied meaning admits (`pack_stratum_eq_family`), yet a meaning that leaves its
  contract there is refused (`pack_unfaithful`).  Agreement of the supplied verdict with every
  faithful reading does not make an unfaithful meaning adequate (`agreement_not_faithfulness`).
* §7 Why the hypothetical readings are unrestricted: the members that some reading within the
  contracts admits can miss what the supplied meaning admits, and then every faithful reading on
  that set gives `noAdmissible` while the supplied verdict is *determined yes*
  (`restricted_projection_misses`).
* §8 A question slot over slot-free constraints and over a constraint that mentions a slot to no
  effect: one adequate answer.
* §9 The supply a question needs, not the supply it mentions: an equivalent list that mentions an
  unsupplied slot to no effect is answered alike; idle mentions in De Morgan, repeated and reordered
  forms; the empty family and *inapplicable* beside an idle slot.
* §10 A needed meaning or contract that is missing or unusable is refused, never read as false.
* §11 Type content read through a supplied meaning is needed exactly where the instance is.
* §12 The response is invariant within its two hypotheses, and each is needed: an ill-formed idle
  conjunct, an uninterpreted idle membership, an idle role reading without its binding.
* §13 Diagnostics name the culprits, not the mentioned slots.
* §14 Discarding the supply of an idle slot changes nothing.
* §15 Question-relative fidelity is not global data hygiene.
* §16 Neededness is not contract-relative: a conservative unfaithful refusal.
* §17 A missing needed meaning, read as false, would give the empty family.
-/

namespace Form.JointPotentialDemo
open Cascade Form Form.Joint Form.Joint.JInput Cascade.Answer.Readings Form.JointSlotsDemo


/-! ## §1 — Packaging beyond one conjunction -/

/-- A resolution: `A ∨ S`, `A ∨ ¬S` and `S` together say `A` and `S`. -/
def cRes : List JF := [.or A S, .or A (.not S), S]
/-- De Morgan: `¬(¬A ∨ ¬S)`. -/
def cDM : List JF := [.not (.or (.not A) (.not S))]
/-- The separate listing, reordered. -/
def cRev : List JF := [S, A]
/-- The packaged conjunction with the conjunct repeated. -/
def cRed : List JF := [.and A S, A]

theorem equiv_split : ∀ cs ∈ [cRes, cDM, cRev, cRed, cJoined], (Jpack cSplit).ConsEquiv cs := by
  intro cs hcs s hf σ
  have hd := hf.dom 0
  simp [candOf, Jpack] at hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcs
  rcases hcs with rfl | rfl | rfl | rfl | rfl <;>
    simp [Jpack, cSplit, cRes, cDM, cRev, cRed, cJoined, A, S, jholdsS, hd] <;> tauto

/-- **One adequate answer for every listing**; the listed stratum certifies only the listings that
keep the attribute in a constraint of its own. -/
theorem packaging_classes :
    (Jpack cRes).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (Jpack cDM).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (Jpack cRev).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (Jpack cRed).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (Jpack cRes).listedAdequacy qAttr = .unfaithful [("S", [0])] ∧
    (Jpack cDM).listedAdequacy qAttr = .unfaithful [("S", [0])] ∧
    (Jpack cRev).listedAdequacy qAttr = .adequate (.determined .yes) ∧
    (Jpack cRed).listedAdequacy qAttr = .adequate (.determined .yes) := by decide

/-! ## §2 — No admissible member under any reading -/

/-- `S ∧ ¬S`, and the slot-free `ff` beside `S`. -/
def cInc : List JF := [.and S (.not S)]
def cIncF : List JF := [.ff, S]

theorem inconsistent_equiv : (Jpack cIncF).ConsEquiv cInc := by
  intro s _ σ; simp [Jpack, cInc, cIncF, S, jholdsS]

/-- **The stratum is empty**: every reading gives `noAdmissible`, and so does the supplied meaning. -/
theorem inconsistent_stratum : ∀ s, ¬ (Jpack cInc).Potential s := by
  rintro s ⟨σ, h⟩
  have := h.cons _ (List.mem_singleton_self _)
  simp [S, jholdsS] at this

theorem inconsistent_routes :
    (Jpack cInc).slotAdequacy qAttr = .adequate .noAdmissible ∧
    (Jpack cIncF).slotAdequacy qAttr = .adequate .noAdmissible ∧
    (Jpack cInc).listedAdequacy qAttr = .unfaithful [("S", [0])] ∧
    (Jpack cIncF).listedAdequacy qAttr = .adequate .noAdmissible := by decide

/-- `noAdmissible` is not `inapplicable`: the same input, asked a question whose presupposition fails
everywhere, has an admissible member and the answer *inapplicable*. -/
theorem noAdmissible_not_inapplicable :
    (Jpack cSplit).slotAdequacy ⟨.ff, .tt⟩ = .adequate (.determined .inapplicable) ∧
    (Jpack cInc).slotAdequacy ⟨.ff, .tt⟩ = .adequate .noAdmissible := by decide

/-! ## §3 — A slot mentioned without effect -/


/-- `T ∨ ¬T` beside the packaged conjunction. -/
def cIdle : List JF := [.and A S, .or T (.not T)]

theorem idle_equiv : (JpackT cJoined).ConsEquiv cIdle := by
  intro s _ σ; simp [JpackT, Jpack, cIdle, cJoined, A, S, T, jholdsS]; tauto

/-- **The idle slot is essential nowhere**, so its unfaithful meaning does not matter; the listed
stratum reads it and refuses. -/
theorem idle_routes :
    (JpackT cJoined).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JpackT cIdle).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JpackT cIdle).listedAdequacy qAttr = .unfaithful [("S", [0]), ("T", [0])] := by decide

theorem idle_inessential (s : JSit) (args : List Nat) : ¬ (JpackT cIdle).Essential s qAttr ("T", args) := by
  rintro ⟨σ, σ', hag, hn⟩
  apply hn
  have hS : σ "S" = σ' "S" := funext fun a => propext (hag "S" a (by simp))
  refine ⟨?_, fun _ => ?_⟩
  · simp only [ConsUnder, JpackT, Jpack, cIdle, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, A, S, T, jholdsS]
    split
    · simp_all; tauto
    · simp_all
  · unfold jAnsS
    simp [qAttr, jholdsS]

/-! ## §4 — One instance written at two descriptions -/

/-- Two descriptions with the single candidate `0`; the slot read at description `0` or `1`. -/
def Jocc (cs : List JF) : JInput :=
  { pres := Pone, nDesc := 2, cands := [[some 0], [some 0]], meanings := [⟨"S", mAttr⟩],
    contracts := [⟨"S", .tt, .tt⟩], constraints := cs }
def cOcc0 : List JF := [.and A (.slot "S" [0])]
def cOcc1 : List JF := [.and A (.slot "S" [1])]

/-- **Equivalent on every situation meeting the other conditions** (both descriptions refer to `0`
there), though not at every situation. -/
theorem occ_equiv : (Jocc cOcc0).ConsEquiv cOcc1 := by
  intro s hf σ
  have h0 := hf.dom 0
  have h1 := hf.dom 1
  simp [candOf, Jocc] at h0 h1
  simp [Jocc, cOcc0, cOcc1, A, jholdsS, h0, h1]

theorem occ_routes :
    (Jocc cOcc0).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (Jocc cOcc1).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (Jocc cOcc0).listedAdequacy qAttr = .unfaithful [("S", [0])] ∧
    (Jocc cOcc1).listedAdequacy qAttr = .unfaithful [("S", [0])] := by decide

/-! ## §5 — Two slots -/

/-- `S` is open (`ff … tt`) and supplied as the attribute; `T` is fixed `tt` by its contract and
supplied as `m`; the constraint `S ∨ T`. -/
def J2 (m : SF Arg) (cs : List JF := [.or S T]) : JInput :=
  { pres := Pone, nDesc := 1, cands := [[some 0]], meanings := [⟨"S", mAttr⟩, ⟨"T", m⟩],
    contracts := [⟨"S", .ff, .tt⟩, ⟨"T", .tt, .tt⟩], constraints := cs }

/-- **`T` is essential at every member of the stratum** (some reading makes `S` false there, and then
`T` decides admission): supplied `ff` it is unfaithful, and named alone, although the supplied verdict
is *determined yes* and every faithful reading gives *underdetermined*; supplied `tt` the input is
adequate; written so that neither slot has an effect, nothing is essential and the input is adequate
whatever well-formed meaning `T` is given, while the listed stratum refuses. -/
theorem two_slots :
    (J2 .ff).slotAdequacy qAttr = .unfaithful [("T", [0])] ∧
    (J2 .ff).jointAsk qAttr = .verdict (.determined .yes) ∧
    (J2 .tt).slotAdequacy qAttr = .adequate (.underdetermined ⟨true, true, false⟩) ∧
    (J2 .ff [.or S (.or T (.not T))]).slotAdequacy qAttr = .adequate (.underdetermined ⟨true, true, false⟩) ∧
    (J2 .ff [.or S (.or T (.not T))]).listedAdequacy qAttr = .unfaithful [("T", [0])] := by decide

/-! ## §6 — The supplied meaning does not filter its own test -/

/-- **The stratum of the packaged list is exactly what the supplied meaning admits** — the members
where the attribute holds. -/
theorem pack_stratum_eq_family (s : JSit) : (Jpack cJoined).Potential s ↔ (Jpack cJoined).JAdm s := by
  constructor
  · rintro ⟨σ, h⟩
    have hd := h.dom 0
    simp [candOf, Jpack] at hd
    have hc := h.cons _ (List.mem_singleton_self _)
    simp [jholdsS, hd] at hc
    refine ⟨h.dom, h.exist, h.comp, h.rep, fun c hcm => ?_, h.typ⟩
    simp only [cJoined, Jpack, List.mem_singleton] at hcm
    subst hcm
    simp [jholds, jholdsS, hd, hc.1, slotSem, slotLf, meaningOf, Jpack, mAttr, SF.inst, SAtom.inst,
      argF, Lf.holds, Pres.AHolds]
  · exact (Jpack cJoined).jAdm_potential

/-- **The stratum does not follow the meaning**: supplied `ff`, the meaning leaves its contract on the
same stratum and is refused. -/
theorem pack_unfaithful :
    ({ Jpack cJoined with meanings := [⟨"S", .ff⟩] } : JInput).slotAdequacy qAttr = .unfaithful [("S", [0])] ∧
    ∀ s, ({ Jpack cJoined with meanings := [⟨"S", .ff⟩] } : JInput).Potential s ↔ (Jpack cJoined).Potential s :=
  ⟨by decide, fun s => (Jpack cJoined).potential_supply [⟨"S", .ff⟩] (Jpack cJoined).contracts s⟩

/-- **Agreement is not faithfulness**: the circular meaning of `Form.JointSlotsDemo.Jself`, asked the
trivial question, gives the verdict every faithful reading gives, a faithful reading exists, and the
input is still refused, because the supplied meaning leaves its contract on the stratum. -/
theorem agreement_not_faithfulness :
    (Jself mAttr).jVerdict ⟨.tt, .tt⟩ = .determined .yes ∧
    (Jself mAttr).CRAdequate ⟨.tt, .tt⟩ (.determined .yes) ∧
    (∃ M, ((Jself mAttr).crSpace ⟨.tt, .tt⟩).Relative M) ∧
    ¬ (Jself mAttr).SuppliedRelative ⟨.tt, .tt⟩ ∧
    (Jself mAttr).slotAdequacy ⟨.tt, .tt⟩ = .unfaithful [("S", [0])] := by
  have hr : (Jself mAttr).jointAsk ⟨.tt, .tt⟩ = .verdict (.determined .yes) ∧
      (Jself mAttr).slotAdequacy ⟨.tt, .tt⟩ = .unfaithful [("S", [0])] ∧
      (Jself .tt).slotAdequacy ⟨.tt, .tt⟩ = .adequate (.determined .yes) := by decide
  have e : (Jself mAttr).crSpace ⟨.tt, .tt⟩ = (Jself .tt).crSpace ⟨.tt, .tt⟩ :=
    (Jself .tt).crSpace_meanings [⟨"S", mAttr⟩] ⟨.tt, .tt⟩
  obtain ⟨hrel, -, hadq, -⟩ := (Jself .tt).slotAdequacy_sound hr.2.2
  refine ⟨((Jself mAttr).jointAsk_eq hr.1).symm, ?_, ⟨(Jself .tt).slotSem, by rw [e]; exact hrel⟩,
    ((Jself mAttr).slotAdequacy_unfaithful hr.2.1).1, hr.2.1⟩
  intro M hM
  rw [e] at hM ⊢
  exact hadq M hM

/-! ## §7 — Why the hypothetical readings are unrestricted

`restricted_projection_misses` and its input `JK` are stated in `Form.JointLimits`, in this namespace. -/

/-! ## §8 — A question slot, with and without an idle constraint slot -/

/-- `Form.JointSlotsDemo.JBq` with the idle constraint "the flue vents or does not". -/
def JBqIdle : JInput :=
  { JBq with constraints := [.or (.slot "vents" [1]) (.not (.slot "vents" [1]))] }

theorem jbq_idle_equiv : JBq.ConsEquiv JBqIdle.constraints := by
  intro s _ σ; simp [JBq, JBqIdle, JB, jholdsS]; exact em _

/-- **One adequate answer**: the pointwise slot-free route refuses `JBq`; the exact analysis certifies
both lists. -/
theorem jbq_idle_routes :
    JBq.progress qOr = .unresolvedMeaning ["vents"] ∧
    JBqIdle.progress qOr = .constraintSlots ["vents"] ∧
    JBq.slotAdequacy qOr = .adequate (.underdetermined ⟨true, true, false⟩) ∧
    JBqIdle.slotAdequacy qOr = .adequate (.underdetermined ⟨true, true, false⟩) := by decide

/-! ## §9 — The supply a question needs, not the supply it mentions -/

/-- `T` contracted, with no meaning. -/
def JnoT (cs : List JF) : JInput :=
  { Jpack cs with contracts := [⟨"S", .tt, .tt⟩, ⟨"T", .tt, .tt⟩] }

theorem noT_equiv : (JnoT cJoined).ConsEquiv cIdle := by
  intro s _ σ; simp [JnoT, Jpack, cIdle, cJoined, A, S, T, jholdsS] <;> tauto

/-- **Equivalent lists, one mentioning an unsupplied slot to no effect, are answered alike**: the
needed gate asks for no meaning of `T`, which is needed at no instance, and answers both lists
*determined yes*.  The written gate, which the listed standard keeps (`Supplied`), refuses the second
list for want of `T`'s meaning. -/
theorem supply_needed_not_written :
    (JnoT cJoined).ConsEquiv cIdle ∧
    (JnoT cJoined).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JnoT cIdle).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JnoT cIdle).neededInsts qAttr = [("S", [0])] ∧
    (JnoT cIdle).listedAdequacy qAttr = .blocked [.meaning "T"] :=
  ⟨noT_equiv, by decide, by decide, by decide, by decide⟩

/-- The same idle mention, written as a De Morgan negation, repeated and placed first; and `T`
contracted with no contract at all. -/
def cIdleDM : List JF := [.not (.and (.not T) T), .and A S, .not (.and (.not T) T)]
def JnoTK (cs : List JF) : JInput := { Jpack cs with contracts := [⟨"S", .tt, .tt⟩] }

theorem idleDM_equiv : (JnoT cJoined).ConsEquiv cIdleDM := by
  intro s _ σ; simp [JnoT, Jpack, cIdleDM, cJoined, A, S, T, jholdsS] <;> tauto

theorem supply_needed_presentations :
    (JnoT cIdleDM).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JnoTK cIdle).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JnoTK cIdleDM).slotAdequacy qAttr = .adequate (.determined .yes) := by decide

/-- **The empty family and `inapplicable` survive an idle unsupplied slot**: written beside an
inconsistent list, the idle `T` asks for nothing and the family stays empty; asked a question whose
presupposition fails, the answer stays *inapplicable*. -/
theorem supply_needed_empty_inapplicable :
    (JnoT [.ff, .or T (.not T)]).slotAdequacy qAttr = .adequate .noAdmissible ∧
    (JnoT cIdle).slotAdequacy ⟨.ff, .tt⟩ = .adequate (.determined .inapplicable) := by decide

/-! ## §10 — A needed supply that is missing or unusable is refused -/

/-- `S`, needed by `qAttr`, without a meaning; without a contract; with a contract that names an
argument position its instance lacks. -/
def JnoS : JInput := { Jpack cJoined with meanings := [] }
def JnoSK : JInput := { Jpack cJoined with contracts := [] }
def JbadSK : JInput := { Jpack cJoined with contracts := [⟨"S", .atom (.attr 0 (.arg 1)), .tt⟩] }

theorem needed_supply_refused :
    JnoS.slotAdequacy qAttr = .blocked [.meaning "S"] ∧
    JnoSK.slotAdequacy qAttr = .noContract ["S"] ∧
    JbadSK.slotAdequacy qAttr = .unusableContract [("S", [0])] ∧
    JnoS.Needed qAttr ("S", [0]) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hs : JnoS.pres.struct = true := by decide
  exact (JnoS.mem_neededInsts hs qAttr ("S", [0])).mp (by decide)

/-- The refusals are refusals: none of the three is answered, and no answer treats the missing
meaning as false — the supplied verdict, which does, is *noAdmissible* (`missing_meaning_reads_false`). -/
theorem needed_supply_not_false :
    JnoS.jointAsk qAttr = .blocked [.meaning "S"] ∧ ¬ JnoS.NeededSupplied qAttr ∧
      ∀ v, JnoS.slotAdequacy qAttr ≠ .adequate v := by
  have hn : ¬ JnoS.NeededSupplied qAttr := fun h => absurd h.meanings (by decide)
  exact ⟨by decide, hn, (JnoS.slotAdequacy_needs_supply hn).1⟩

/-! ## §11 — Type content read through a meaning: needed only where the instance is -/

def mPipe : SF Arg := .atom (.mem (.arg 0) "Pipe")

/-- `T` supplied as membership in `Pipe` (which has no type content for the referent); `S` as the
attribute.  In `cIdle` the slot `T` is idle and its meaning's membership is not needed; in
`[.and A S, T]` it is needed, and so is the type content its meaning reads.  The written gate of the
listed standard refuses both. -/
def JPipe (cs : List JF) : JInput :=
  { Jpack cs with interp := IPipe, meanings := [⟨"S", mAttr⟩, ⟨"T", mPipe⟩], contracts := [⟨"S", .tt, .tt⟩, ⟨"T", .ff, .tt⟩] }

theorem pipe_routes :
    (JPipe cIdle).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JPipe [.and A S, T]).slotAdequacy qAttr = .blocked [.typeContent 0 "Pipe"] ∧
    (JPipe cIdle).listedAdequacy qAttr = .blocked [.typeContent 0 "Pipe"] := by decide

/-! ## §12 — The response is invariant; its two hypotheses are needed -/


/-- **Within the hypotheses the response is invariant**: the idle unsupplied slot of §9, by the
general theorem. -/
theorem noT_invariant :
    ((JnoT cIdle).slotAdequacy qAttr).kind = ((JnoT cJoined).slotAdequacy qAttr).kind :=
  ((JnoT cJoined).slotAdequacy_repackage noT_equiv qAttr (by decide) (by decide)).kind

/-! ## §13 — Diagnostics name the culprits, not the mentioned slots -/

/-- With two slots, `S` open and supplied within its contract and `T` fixed by its contract and
supplied against it, the analysis names `T` alone; an open contract names the instance where the
latitude lies. -/
theorem culprits_two_slots :
    (J2 .ff).slotAdequacy qAttr = .unfaithful [("T", [0])] ∧
    (J2 .ff).neededInsts qAttr = [("S", [0]), ("T", [0])] := by decide

/-! ## §14 — Discarding a supply that is not needed -/

/-- `JpackT` without the meaning and the contract of its idle slot `T`. -/
def JpackTdrop : JInput :=
  { JpackT cIdle with meanings := [⟨"S", mAttr⟩], contracts := [⟨"S", .tt, .tt⟩] }

/-- **Discarding the supply of an idle slot changes nothing**: the general theorem applies, since `T`
is needed at no instance; the computed outcome is the same. -/
theorem discard_idle_supply :
    JpackTdrop.slotAdequacy qAttr = (JpackT cIdle).slotAdequacy qAttr ∧
    (JpackTdrop.slotAdequacy qAttr).kind = ((JpackT cIdle).slotAdequacy qAttr).kind := by
  refine ⟨by decide, ?_⟩
  have hs : (JpackT cIdle).pres.struct = true := by decide
  have hnT : ∀ p, (JpackT cIdle).Needed qAttr p → p = ("S", [0]) := by
    intro p hp
    have := ((JpackT cIdle).mem_neededInsts hs qAttr p).mpr hp
    have e : (JpackT cIdle).neededInsts qAttr = [("S", [0])] := by decide
    rw [e] at this; simpa using this
  exact ((JpackT cIdle).slotAdequacy_supply_congr qAttr _ _ (by decide)
    (fun p hp => by rw [hnT p hp]; decide) (fun p hp => by rw [hnT p hp]; decide)
    (fun p hp => by rw [hnT p hp]; decide)).kind

/-! ## §15 — Question-relative fidelity is not global data hygiene -/


/-! ## §16 — Neededness is not contract-relative -/


/-! ## §17 — A missing needed meaning, read as false -/

open Classical in
/-- **The supplied verdict of `JnoS` is the empty family**: the joint semantics reads the missing
meaning of `S` as false, which no situation satisfies together with the constraint; answering from it
would be wrong, which is why the missing supply is refused (`needed_supply_refused`). -/
theorem missing_meaning_reads_false : JnoS.jVerdict qAttr = .noAdmissible := by
  have hn : ∀ a, ¬ JnoS.JPossible qAttr a := by
    rintro a ⟨s, hs, -⟩
    have hc := hs.cons _ (List.mem_singleton_self _)
    simp only [JnoS, Jpack, cJoined, jholds, jholdsS] at hc
    obtain ⟨-, hc⟩ := hc
    split at hc
    · obtain ⟨φ, hφ, -⟩ := hc
      simp [slotLf, meaningOf] at hφ
    · exact hc
  unfold jVerdict
  rw [decide_eq_false (hn _), decide_eq_false (hn _), decide_eq_false (hn _)]
  rfl

end Form.JointPotentialDemo
