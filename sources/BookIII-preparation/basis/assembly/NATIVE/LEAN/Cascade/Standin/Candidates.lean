import Cascade.Standin.Presence

/-!
# Cascade.Standin.Candidates — the route question over **candidate** endpoints

`Cascade.Standin.answerAt` reads the endpoint lists `S` and `T` of a route question as **named
referents**: it presupposes that every named endpoint exists (`AllPresent c.1 (S ++ T)`).  A
second question reads them as **sets of alternative candidates**: "does some present member of `S`
reach some present member of `T`?"  Its presupposition is that some source candidate and some target
candidate are present (`CandidatesPresent`); where that fails the answer is `inapplicable`, never
`no` (`candidates_absent_inap`).  Dropping the presupposition altogether would answer `no` for a
target that does not exist, conflating "no route" with "no such endpoint".  The two questions have
different contracts and both are provided; which one is meant depends on what the speaker names.

* `answerAtCandidates` — the question in one completion and one world.
* `candidatesYes_iff`, `candidatesNo_iff`, `candidatesInap_iff` — per alternative, each answer is
  possible iff it is realized by the same named completions as for named endpoints (the top, the
  middle, the bottom), with the candidate presupposition in place of `AllPresent`.
* `WitnessSpecBy` — the witness contract for a per-member answer; `WitnessSpec` is its instance at
  `answerAt` (`witnessSpec_eq_by`).
* `askUnionCandidates`, `askUnionCandidates_answered` — the exact procedure over a union of
  alternatives, with the world searches of `worldPart` unchanged; only the presence tests differ.
* Comparisons: `candidates_singletons` (the two questions agree on single endpoints),
  `candidates_of_allPresent` (they agree where every named endpoint is present and both lists are
  nonempty), `empty_sources_differ` (an empty source list with every named target present: `no`
  for named endpoints, `inapplicable` for candidates), `candidates_congr` (order and duplicates do not matter).
-/

namespace Cascade.Standin
open Cascade Prep

variable {n : Nat}

/-! ## The question in one completion -/

/-- Some slot of `E` is present in `P`. -/
def SomePresent (P E : List (Fin n)) : Prop := ∃ x ∈ E, x ∈ P

instance (P E : List (Fin n)) : Decidable (SomePresent P E) :=
  inferInstanceAs (Decidable (∃ x ∈ E, x ∈ P))

/-- **The candidate presupposition**: some source candidate and some target candidate are
present. -/
def CandidatesPresent (P S T : List (Fin n)) : Prop := SomePresent P S ∧ SomePresent P T

instance (P S T : List (Fin n)) : Decidable (CandidatesPresent P S T) :=
  inferInstanceAs (Decidable (SomePresent P S ∧ SomePresent P T))

theorem candidatesPresent_mono {P Q S T : List (Fin n)} (h : ∀ u ∈ P, u ∈ Q)
    (hp : CandidatesPresent P S T) : CandidatesPresent Q S T :=
  ⟨let ⟨x, hx, hxP⟩ := hp.1; ⟨x, hx, h x hxP⟩, let ⟨x, hx, hxP⟩ := hp.2; ⟨x, hx, h x hxP⟩⟩

open Classical in
/-- **The candidate-set route question**, in one completion `c` and one world `W`. -/
noncomputable def answerAtCandidates (S T : List (Fin n)) (ℓ : Nat) (c : List (Fin n) × List GEdge)
    (W : World) : Ans :=
  if CandidatesPresent c.1 S T then (if Ops.LinkQ W n ℓ S T c.2 then .yes else .no) else .inapplicable

theorem answerAtCandidates_yes {S T : List (Fin n)} {ℓ : Nat} {c : List (Fin n) × List GEdge}
    {W : World} : answerAtCandidates S T ℓ c W = .yes ↔ CandidatesPresent c.1 S T ∧ Ops.LinkQ W n ℓ S T c.2 := by
  unfold answerAtCandidates; split <;> (try split) <;> simp_all

theorem answerAtCandidates_no {S T : List (Fin n)} {ℓ : Nat} {c : List (Fin n) × List GEdge}
    {W : World} : answerAtCandidates S T ℓ c W = .no ↔ CandidatesPresent c.1 S T ∧ ¬ Ops.LinkQ W n ℓ S T c.2 := by
  unfold answerAtCandidates; split <;> (try split) <;> simp_all

theorem answerAtCandidates_inap {S T : List (Fin n)} {ℓ : Nat} {c : List (Fin n) × List GEdge}
    {W : World} : answerAtCandidates S T ℓ c W = .inapplicable ↔ ¬ CandidatesPresent c.1 S T := by
  unfold answerAtCandidates; split <;> (try split) <;> simp_all

theorem answerAtCandidates_cases (S T : List (Fin n)) (ℓ : Nat) (c : List (Fin n) × List GEdge) (W : World) :
    answerAtCandidates S T ℓ c W = .yes ∨ answerAtCandidates S T ℓ c W = .no ∨
      answerAtCandidates S T ℓ c W = .inapplicable := by
  cases answerAtCandidates S T ℓ c W <;> simp

/-! ## Comparisons with the named reading -/

/-- **On single endpoints the two readings agree**, in every completion. -/
theorem candidates_singletons (s t : Fin n) (ℓ : Nat) (c : List (Fin n) × List GEdge) (W : World) :
    answerAtCandidates [s] [t] ℓ c W = answerAt [s] [t] ℓ c W := by
  unfold answerAtCandidates answerAt CandidatesPresent SomePresent AllPresent
  congr 1
  simp

/-- **Where every named endpoint is present and both lists are nonempty, they agree.** -/
theorem candidates_of_allPresent {S T : List (Fin n)} (ℓ : Nat) {c : List (Fin n) × List GEdge}
    (W : World) (hS : S ≠ []) (hT : T ≠ []) (h : AllPresent c.1 (S ++ T)) :
    answerAtCandidates S T ℓ c W = answerAt S T ℓ c W := by
  have hc : CandidatesPresent c.1 S T := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil T hT
    exact ⟨⟨s, hs, h s (List.mem_append_left _ hs)⟩, ⟨t, ht, h t (List.mem_append_right _ ht)⟩⟩
  unfold answerAtCandidates answerAt
  rw [if_pos hc, if_pos h]

/-- **An empty candidate list**: no candidate can be present, so the question is `inapplicable`;
when every named target is present the named reading's presupposition holds (vacuously for the
sources) and it answers `no`. -/
theorem empty_sources_differ (T : List (Fin n)) (ℓ : Nat) (c : List (Fin n) × List GEdge) (W : World)
    (hT : AllPresent c.1 T) :
    answerAtCandidates [] T ℓ c W = .inapplicable ∧ answerAt [] T ℓ c W = .no := by
  refine ⟨answerAtCandidates_inap.mpr (fun h => by obtain ⟨x, hx, -⟩ := h.1; cases hx), ?_⟩
  refine answerAt_no.mpr ⟨fun x hx => hT x (by simpa using hx), ?_⟩
  rintro ⟨a, ha, -⟩; cases ha

/-- **No present target candidate means `inapplicable`, never `no`.** -/
theorem candidates_absent_inap {S T : List (Fin n)} (ℓ : Nat) {c : List (Fin n) × List GEdge}
    (W : World) (h : ∀ t ∈ T, t ∉ c.1) : answerAtCandidates S T ℓ c W = .inapplicable :=
  answerAtCandidates_inap.mpr (fun hc => let ⟨t, ht, htc⟩ := hc.2; h t ht htc)

/-- **Order and duplicates do not matter.** -/
theorem candidates_congr {S S' T T' : List (Fin n)} (hS : ∀ x, x ∈ S ↔ x ∈ S')
    (hT : ∀ x, x ∈ T ↔ x ∈ T') (ℓ : Nat) (c : List (Fin n) × List GEdge) (W : World) :
    answerAtCandidates S T ℓ c W = answerAtCandidates S' T' ℓ c W := by
  have hp : CandidatesPresent c.1 S T ↔ CandidatesPresent c.1 S' T' := by
    simp only [CandidatesPresent, SomePresent, hS, hT]
  have hl : Ops.LinkQ W n ℓ S T c.2 ↔ Ops.LinkQ W n ℓ S' T' c.2 := by
    simp only [Ops.LinkQ, hS, hT]
  unfold answerAtCandidates
  by_cases h1 : CandidatesPresent c.1 S T
  · rw [if_pos h1, if_pos (hp.mp h1)]
    by_cases h2 : Ops.LinkQ W n ℓ S T c.2
    · rw [if_pos h2, if_pos (hl.mp h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (hl.mpr h))]
  · rw [if_neg h1, if_neg (fun h => h1 (hp.mpr h))]

/-! ## One alternative: the named completions realize every possible answer -/

theorem candidatesYes_iff (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ x ∈ familyWith p Wok, answerAtCandidates S T ℓ x.1 x.2 = .yes) ↔
      p.loOK = true ∧ CandidatesPresent p.upSlots S T ∧ ∃ W, Wok W ∧ Ops.LinkQ W n ℓ S T p.hiN := by
  constructor
  · rintro ⟨⟨c, W⟩, ⟨hc, hW⟩, h⟩
    obtain ⟨hp, hq⟩ := answerAtCandidates_yes.mp h
    obtain ⟨hok, -, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, candidatesPresent_mono hc.2.1 hp, W, hW, linkQ_mono hhi hq⟩
  · rintro ⟨hok, hp, W, hW, hq⟩
    exact ⟨((p.upSlots, p.hiN), W), ⟨top_mem p hok, hW⟩, answerAtCandidates_yes.mpr ⟨hp, hq⟩⟩

theorem candidatesNo_iff (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ x ∈ familyWith p Wok, answerAtCandidates S T ℓ x.1 x.2 = .no) ↔
      p.loOK = true ∧ CandidatesPresent p.upSlots S T ∧ ∃ W, Wok W ∧ ¬ Ops.LinkQ W n ℓ S T p.known := by
  constructor
  · rintro ⟨⟨c, W⟩, ⟨hc, hW⟩, h⟩
    obtain ⟨hp, hq⟩ := answerAtCandidates_no.mp h
    obtain ⟨hok, hkn, -⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, candidatesPresent_mono hc.2.1 hp, W, hW, fun h' => hq (linkQ_mono hkn h')⟩
  · rintro ⟨hok, hp, W, hW, hq⟩
    exact ⟨((p.upSlots, p.known), W), ⟨mid_mem p hok, hW⟩, answerAtCandidates_no.mpr ⟨hp, hq⟩⟩

theorem candidatesInap_iff (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ x ∈ familyWith p Wok, answerAtCandidates S T ℓ x.1 x.2 = .inapplicable) ↔
      p.loOK = true ∧ ¬ CandidatesPresent p.minSlots S T ∧ ∃ W, Wok W := by
  constructor
  · rintro ⟨⟨c, W⟩, ⟨hc, hW⟩, h⟩
    obtain ⟨hok, -, -⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, fun hp => (answerAtCandidates_inap.mp h) (candidatesPresent_mono (minSlots_sub hc) hp), W, hW⟩
  · rintro ⟨hok, hp, W, hW⟩
    exact ⟨((p.minSlots, p.known), W), ⟨bot_mem p hok, hW⟩, answerAtCandidates_inap.mpr hp⟩

/-! ## Witness triples for a per-member answer -/

/-- `t` records exactly the possible answers of a family for the per-member answer `ans`, with a
realized witness for each. -/
def WitnessSpecBy (ans : (List (Fin n) × List GEdge) → World → Ans)
    (F : Set ((List (Fin n) × List GEdge) × World)) (t : Witnesses n) : Prop :=
  ∀ a, (∀ c, t.get a = some c → ∃ W, (c, W) ∈ F ∧ ans c W = a) ∧
    (t.get a = none → ¬ ∃ x ∈ F, ans x.1 x.2 = a)

/-- The witness contract is the instance at the named reading. -/
theorem witnessSpec_eq_by (F : Set ((List (Fin n) × List GEdge) × World)) (S T : List (Fin n)) (ℓ : Nat)
    (t : Witnesses n) : WitnessSpec F S T ℓ t ↔ WitnessSpecBy (answerAt S T ℓ) F t := Iff.rfl

theorem witnessSpecBy_join {ans : (List (Fin n) × List GEdge) → World → Ans}
    {F G : Set ((List (Fin n) × List GEdge) × World)} {t u : Witnesses n}
    (ht : WitnessSpecBy ans F t) (hu : WitnessSpecBy ans G u) : WitnessSpecBy ans (F ∪ G) (t.join u) := by
  intro a
  rw [Witnesses.join_get]
  refine ⟨fun c hc => ?_, fun hn => ?_⟩
  · cases h : t.get a with
    | some c' =>
      rw [h] at hc; simp only [Option.orElse_some, Option.some.injEq] at hc; subst hc
      obtain ⟨W, hW, hx⟩ := (ht a).1 _ h
      exact ⟨W, Or.inl hW, hx⟩
    | none =>
      rw [h] at hc; simp only [Option.orElse_none] at hc
      obtain ⟨W, hW, hx⟩ := (hu a).1 c hc
      exact ⟨W, Or.inr hW, hx⟩
  · cases h : t.get a with
    | some c' => rw [h] at hn; simp at hn
    | none =>
      rw [h] at hn; simp only [Option.orElse_none] at hn
      rintro ⟨x, hx | hx, hax⟩
      · exact (ht a).2 h ⟨x, hx, hax⟩
      · exact (hu a).2 hn ⟨x, hx, hax⟩

theorem witnessSpecBy_empty {ans : (List (Fin n) × List GEdge) → World → Ans} :
    WitnessSpecBy ans ∅ (Witnesses.none' : Witnesses n) := by
  intro a
  refine ⟨fun c hc => ?_, fun _ => ?_⟩
  · cases a <;> cases hc
  · rintro ⟨x, hx, -⟩; exact hx

/-! ## One alternative, decided -/

/-- The triple of one alternative under the candidate reading: the candidate presupposition on the
top slots (yes, no) and its failure on the bottom slots (inapplicable), with the world part of each
search. -/
def witnessesOfCandidates (p : Standin n) (S T : List (Fin n)) (yesW noW nonempty : Bool) : Witnesses n :=
  if p.loOK then
    ⟨if decide (CandidatesPresent p.upSlots S T) && yesW then some (p.upSlots, p.hiN) else none,
     if decide (CandidatesPresent p.upSlots S T) && noW then some (p.upSlots, p.known) else none,
     if !decide (CandidatesPresent p.minSlots S T) && nonempty then some (p.minSlots, p.known) else none⟩
  else Witnesses.none'

theorem witnessesOfCandidates_spec (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat)
    (yesW noW nonempty : Bool)
    (hy : yesW = true ↔ ∃ W, Wok W ∧ Ops.LinkQ W n ℓ S T p.hiN)
    (hn : noW = true ↔ ∃ W, Wok W ∧ ¬ Ops.LinkQ W n ℓ S T p.known)
    (he : nonempty = true ↔ ∃ W, Wok W) :
    WitnessSpecBy (answerAtCandidates S T ℓ) (familyWith p Wok) (witnessesOfCandidates p S T yesW noW nonempty) := by
  intro a
  by_cases hok : p.loOK = true
  · have hY := candidatesYes_iff p Wok S T ℓ
    have hN := candidatesNo_iff p Wok S T ℓ
    have hI := candidatesInap_iff p Wok S T ℓ
    cases a with
    | yes =>
      simp only [witnessesOfCandidates, hok, ↓reduceIte, Witnesses.get]
      by_cases hc : (decide (CandidatesPresent p.upSlots S T) && yesW) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨fun c h => ?_, fun h => (by cases h)⟩
        cases h
        obtain ⟨W, hW, hq⟩ := hy.mp hc.2
        exact ⟨W, ⟨top_mem p hok, hW⟩, answerAtCandidates_yes.mpr ⟨hc.1, hq⟩⟩
      · rw [if_neg hc]
        refine ⟨fun c h => (by cases h), fun _ h => hc ?_⟩
        obtain ⟨-, hp, hw⟩ := hY.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hp, hy.mpr hw⟩
    | no =>
      simp only [witnessesOfCandidates, hok, ↓reduceIte, Witnesses.get]
      by_cases hc : (decide (CandidatesPresent p.upSlots S T) && noW) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨fun c h => ?_, fun h => (by cases h)⟩
        cases h
        obtain ⟨W, hW, hq⟩ := hn.mp hc.2
        exact ⟨W, ⟨mid_mem p hok, hW⟩, answerAtCandidates_no.mpr ⟨hc.1, hq⟩⟩
      · rw [if_neg hc]
        refine ⟨fun c h => (by cases h), fun _ h => hc ?_⟩
        obtain ⟨-, hp, hw⟩ := hN.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hp, hn.mpr hw⟩
    | inapplicable =>
      simp only [witnessesOfCandidates, hok, ↓reduceIte, Witnesses.get]
      by_cases hc : (!decide (CandidatesPresent p.minSlots S T) && nonempty) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
        refine ⟨fun c h => ?_, fun h => (by cases h)⟩
        cases h
        obtain ⟨W, hW⟩ := he.mp hc.2
        exact ⟨W, ⟨bot_mem p hok, hW⟩, answerAtCandidates_inap.mpr hc.1⟩
      · rw [if_neg hc]
        refine ⟨fun c h => (by cases h), fun _ h => hc ?_⟩
        obtain ⟨-, hp, hw⟩ := hI.mp h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨hp, he.mpr hw⟩
  · have hok' : p.loOK = false := by simpa using hok
    have hemp : familyWith p Wok = ∅ := by
      ext x; simp only [familyWith, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hc _; rw [family_empty_iff p |>.mpr hok'] at hc; exact hc
    simp only [witnessesOfCandidates, hok', Bool.false_eq_true, ↓reduceIte]
    rw [hemp]; exact witnessSpecBy_empty a

/-! ## The union procedure for the candidate reading -/

/-- Decide the alternatives from position `k` on under the candidate reading (the world part,
unchanged). -/
def unionWitnessesCandidates (w : Option Worlds) (S T : List (Fin n)) (ℓ b : Nat) :
    Nat → List (Standin n) → Except (Nat × String) (Witnesses n)
  | _, [] => .ok Witnesses.none'
  | k, p :: ps =>
    if p.loOK then
      match worldPart w k p S T ℓ b with
      | .ok (y, no, ne) =>
        match unionWitnessesCandidates w S T ℓ b (k + 1) ps with
        | .ok t => .ok ((witnessesOfCandidates p S T y no ne).join t)
        | .error e => .error e
      | .error why => .error (k, why)
    else
      match unionWitnessesCandidates w S T ℓ b (k + 1) ps with
      | .ok t => .ok (Witnesses.none'.join t)
      | .error e => .error e

/-- **The procedure over a union, candidate reading**, with at most `budget` alternatives and state
allowance `b` for each world search. -/
def askUnionCandidates (ps : List (Standin n)) (w : Option Worlds) (budget : Nat) (S T : List (Fin n))
    (ℓ b : Nat) : UnionOut n :=
  if !gatesSupplied ps w then
    .unsupplied "gated stand-in edges: the gates' meaning (a world input) is not supplied"
  else if budget < ps.length then .refused budget
  else match unionWitnessesCandidates w S T ℓ b 0 ps with
    | .ok t => .answered t
    | .error (k, why) => .stopped why k b

theorem unionWitnessesCandidates_spec (w : Option Worlds) (S T : List (Fin n)) (ℓ b : Nat)
    (hwf : ∀ wd, w = some wd → wd.I.org.H.acyclicCheck = true) :
    ∀ (ps : List (Standin n)) (k : Nat) (t : Witnesses n), unionWitnessesCandidates w S T ℓ b k ps = .ok t →
      WitnessSpecBy (answerAtCandidates S T ℓ) (unionFamilyFrom ps w k) t
  | [], k, t, h => by
    simp only [unionWitnessesCandidates, Except.ok.injEq] at h; subst h
    rw [unionFamilyFrom_nil]; exact witnessSpecBy_empty
  | p :: ps, k, t, h => by
    rw [unionFamilyFrom_cons]
    simp only [unionWitnessesCandidates] at h
    split at h
    · rename_i hok
      split at h
      · rename_i y no ne hw
        split at h
        · rename_i t' ht'
          simp only [Except.ok.injEq] at h; subst h
          obtain ⟨hy, hn, he⟩ := worldPart_spec hok hwf hw
          exact witnessSpecBy_join (witnessesOfCandidates_spec p _ S T ℓ y no ne hy hn he)
            (unionWitnessesCandidates_spec w S T ℓ b hwf ps _ t' ht')
        · cases h
      · cases h
    · rename_i hok
      split at h
      · rename_i t' ht'
        simp only [Except.ok.injEq] at h; subst h
        have hemp : familyWith p (worldOK w k) = ∅ := by
          ext x; simp only [familyWith, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hc _
          rw [family_empty_iff p |>.mpr (by simpa using hok)] at hc; exact hc
        rw [hemp]
        exact witnessSpecBy_join witnessSpecBy_empty (unionWitnessesCandidates_spec w S T ℓ b hwf ps _ t' ht')
      · cases h

/-- **The procedure is exact**: an answered triple records exactly the possible answers of the
union's family under the candidate reading, each with a realized witness completion. -/
theorem askUnionCandidates_answered {ps : List (Standin n)} {w : Option Worlds} {budget : Nat}
    {S T : List (Fin n)} {ℓ b : Nat} {t : Witnesses n}
    (hwf : ∀ wd, w = some wd → wd.I.org.H.acyclicCheck = true)
    (h : askUnionCandidates ps w budget S T ℓ b = .answered t) :
    WitnessSpecBy (answerAtCandidates S T ℓ) (unionFamily ps w) t := by
  unfold askUnionCandidates at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i t' ht'
    simp only [UnionOut.answered.injEq] at h; subst h
    rw [unionFamily_eq]; exact unionWitnessesCandidates_spec w S T ℓ b hwf ps 0 t' ht'
  · cases h

theorem askUnionCandidates_answered_supplied {ps : List (Standin n)} {w : Option Worlds} {budget : Nat}
    {S T : List (Fin n)} {ℓ b : Nat} {t : Witnesses n}
    (h : askUnionCandidates ps w budget S T ℓ b = .answered t) : gatesSupplied ps w = true := by
  unfold askUnionCandidates at h
  split at h
  · cases h
  · rename_i hs; simpa using hs

end Cascade.Standin

