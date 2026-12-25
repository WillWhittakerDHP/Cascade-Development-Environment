import Cascade.Answer.StandinCandidates

/-!
# Presuppositions on the endpoints of a stand-in route question

A reading of the endpoint lists is a condition `pre` on the slots present in a completion: the route question is
`inapplicable` where it fails and answered by the gated route where it holds.  For a condition that more present slots
never break, one procedure over a union of stand-ins records exactly the possible answers (`askUnionIf_answered`), and
the route built on it answers correctly (`standinExecIf_agree`) and declines only at an allowance or for a missing
meaning of the gates (`standinExecIf_declines_supply`).  A correct answer has the verdict of the possible answers,
whatever the reading (`StandinCorrectBy.verdict_eq`).  "Every named endpoint is present" and "some candidate on each
side is present" are two such conditions, and give the two routes `standinExec` and `standinCandidatesExec`
(`standinExec_eq`, `standinCandidatesExec_eq`).

A witness triple is a set of possible answers with a completion for each (`Witnesses.poss`), and joining triples joins
the sets (`Witnesses.poss_join`).
-/

set_option autoImplicit false

namespace Cascade.Standin
open Prep

variable {n : ℕ}

/-! ## Possible answers -/

/-- The answers a witness triple records as possible. -/
def Witnesses.poss (t : Witnesses n) : Poss := ⟨t.yes.isSome, t.no.isSome, t.inap.isSome⟩

theorem Witnesses.poss_join (t u : Witnesses n) : (t.join u).poss = t.poss.join u.poss := by
  rcases t with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

theorem WitnessSpecBy.poss_has {ans : List (Fin n) × List GEdge → World → Ans}
    {F : Set ((List (Fin n) × List GEdge) × World)} {t : Witnesses n} (h : WitnessSpecBy ans F t) (a : Ans) :
    t.poss.has a = true ↔ ∃ x ∈ F, ans x.1 x.2 = a := by
  have : t.poss.has a = (t.get a).isSome := by cases a <;> rfl
  rw [this]
  cases e : t.get a with
  | none => simpa using (h a).2 e
  | some c => simpa using let ⟨W, hW, hx⟩ := (h a).1 c e; ⟨c.1, c.2, W, hW, hx⟩

/-! ## The question and the procedure -/

open Classical in
/-- The bounded route question under the presupposition `pre` on the present slots. -/
noncomputable def answerIf (pre : List (Fin n) → Prop) (S T : List (Fin n)) (ℓ : ℕ)
    (c : List (Fin n) × List GEdge) (W : World) : Ans :=
  if pre c.1 then (if Ops.LinkQ W n ℓ S T c.2 then .yes else .no) else .inapplicable

theorem answerIf_named (S T : List (Fin n)) (ℓ : ℕ) :
    answerIf (AllPresent · (S ++ T)) S T ℓ = answerAt S T ℓ := by
  funext c W; unfold answerIf answerAt; congr

theorem answerIf_candidates (S T : List (Fin n)) (ℓ : ℕ) :
    answerIf (CandidatesPresent · S T) S T ℓ = answerAtCandidates S T ℓ := by
  funext c W; unfold answerIf answerAtCandidates; congr

variable (pre : List (Fin n) → Prop) [DecidablePred pre]

/-- The triple of one alternative: the presupposition on its top slots (yes, no) and its failure on its bottom slots
(inapplicable), each with the world part of the search. -/
def witnessesIf (p : Standin n) (yesW noW nonempty : Bool) : Witnesses n :=
  if p.loOK then
    ⟨if decide (pre p.upSlots) && yesW then some (p.upSlots, p.hiN) else none,
     if decide (pre p.upSlots) && noW then some (p.upSlots, p.known) else none,
     if !decide (pre p.minSlots) && nonempty then some (p.minSlots, p.known) else none⟩
  else Witnesses.none'

/-- Decide the alternatives from position `k` on and join their triples. -/
def unionWitnessesIf (w : Option Worlds) (S T : List (Fin n)) (ℓ b : ℕ) :
    ℕ → List (Standin n) → Except (ℕ × String) (Witnesses n)
  | _, [] => .ok Witnesses.none'
  | k, p :: ps =>
    if p.loOK then
      match worldPart w k p S T ℓ b with
      | .ok (y, no, ne) =>
        match unionWitnessesIf w S T ℓ b (k + 1) ps with
        | .ok t => .ok ((witnessesIf pre p y no ne).join t)
        | .error e => .error e
      | .error why => .error (k, why)
    else
      match unionWitnessesIf w S T ℓ b (k + 1) ps with
      | .ok t => .ok (Witnesses.none'.join t)
      | .error e => .error e

/-- The procedure over a union under the presupposition `pre`, with at most `budget` alternatives and state allowance
`b` for each world search. -/
def askUnionIf (ps : List (Standin n)) (w : Option Worlds) (budget : ℕ) (S T : List (Fin n)) (ℓ b : ℕ) : UnionOut n :=
  if !gatesSupplied ps w then
    .unsupplied "gated stand-in edges: the gates' meaning (a world input) is not supplied"
  else if budget < ps.length then .refused budget
  else match unionWitnessesIf pre w S T ℓ b 0 ps with
    | .ok t => .answered t
    | .error (k, why) => .stopped why k b

theorem askUnion_eq (ps : List (Standin n)) (w : Option Worlds) (budget : ℕ) (S T : List (Fin n)) (ℓ b : ℕ) :
    askUnion ps w budget S T ℓ b = askUnionIf (AllPresent · (S ++ T)) ps w budget S T ℓ b := by
  have (k : ℕ) : unionWitnesses w S T ℓ b k ps = unionWitnessesIf (AllPresent · (S ++ T)) w S T ℓ b k ps := by
    induction ps generalizing k with
    | nil => rfl
    | cons p ps ih => simp only [unionWitnesses, unionWitnessesIf, ih]; rfl
  simp only [askUnion, askUnionIf, this]; rfl

theorem askUnionCandidates_eq (ps : List (Standin n)) (w : Option Worlds) (budget : ℕ) (S T : List (Fin n))
    (ℓ b : ℕ) : askUnionCandidates ps w budget S T ℓ b = askUnionIf (CandidatesPresent · S T) ps w budget S T ℓ b := by
  have (k : ℕ) : unionWitnessesCandidates w S T ℓ b k ps =
      unionWitnessesIf (CandidatesPresent · S T) w S T ℓ b k ps := by
    induction ps generalizing k with
    | nil => rfl
    | cons p ps ih => simp only [unionWitnessesCandidates, unionWitnessesIf, ih]; rfl
  simp only [askUnionCandidates, askUnionIf, this]; rfl

variable {pre}

private theorem answerIf_iff {S T : List (Fin n)} {ℓ : ℕ} (c : List (Fin n) × List GEdge) (W : World) :
    (answerIf pre S T ℓ c W = .yes ↔ pre c.1 ∧ Ops.LinkQ W n ℓ S T c.2) ∧
      (answerIf pre S T ℓ c W = .no ↔ pre c.1 ∧ ¬ Ops.LinkQ W n ℓ S T c.2) ∧
        (answerIf pre S T ℓ c W = .inapplicable ↔ ¬ pre c.1) := by
  unfold answerIf; split_ifs <;> simp [*]

variable (hpre : ∀ P Q : List (Fin n), P ⊆ Q → pre P → pre Q)
include hpre

theorem witnessesIf_spec (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : ℕ) (yesW noW nonempty : Bool)
    (hy : yesW = true ↔ ∃ W, Wok W ∧ Ops.LinkQ W n ℓ S T p.hiN)
    (hn : noW = true ↔ ∃ W, Wok W ∧ ¬ Ops.LinkQ W n ℓ S T p.known)
    (he : nonempty = true ↔ ∃ W, Wok W) :
    WitnessSpecBy (answerIf pre S T ℓ) (familyWith p Wok) (witnessesIf pre p yesW noW nonempty) := by
  classical
  by_cases hok : p.loOK = true
  swap
  · have : familyWith p Wok = ∅ := by
      ext x; simp [familyWith, (family_empty_iff p).2 (by simpa using hok)]
    simpa [witnessesIf, hok, this] using witnessSpecBy_empty
  have key {a : Ans} {q : Bool} {c : List (Fin n) × List GEdge} (hc : c ∈ p.Γ)
      (h : q = true ↔ ∃ W, Wok W ∧ answerIf pre S T ℓ c W = a)
      (h' : ∀ d ∈ p.Γ, ∀ W, answerIf pre S T ℓ d W = a → answerIf pre S T ℓ c W = a) :
      (∀ d, (if q then some c else none) = some d → ∃ W, (d, W) ∈ familyWith p Wok ∧ answerIf pre S T ℓ d W = a) ∧
        ((if q then some c else none) = none → ¬ ∃ x ∈ familyWith p Wok, answerIf pre S T ℓ x.1 x.2 = a) := by
    cases q
    · refine ⟨by simp, fun _ ⟨x, hx, hxa⟩ => ?_⟩
      simpa using h.2 ⟨x.2, hx.2, h' _ hx.1 _ hxa⟩
    · obtain ⟨W, hW, hWa⟩ := h.1 rfl
      refine ⟨fun d hd => ?_, by simp⟩
      cases hd
      exact ⟨W, ⟨hc, hW⟩, hWa⟩
  rw [witnessesIf, if_pos hok]
  rintro (_ | _ | _)
  · refine key (top_mem p hok)
      (by simp only [(answerIf_iff _ _).1, Bool.and_eq_true, decide_eq_true_eq, hy]; tauto)
      fun d hd W h => ?_
    rw [(answerIf_iff _ _).1] at h ⊢
    exact ⟨hpre _ _ hd.2.1 h.1, linkQ_mono ((edges_family p d.2).1 ⟨d.1, hd⟩).2.2 h.2⟩
  · refine key (mid_mem p hok)
      (by simp only [(answerIf_iff _ _).2.1, Bool.and_eq_true, decide_eq_true_eq, hn]; tauto)
      fun d hd W h => ?_
    rw [(answerIf_iff _ _).2.1] at h ⊢
    exact ⟨hpre _ _ hd.2.1 h.1, fun hq => h.2 (linkQ_mono hd.2.2.1 hq)⟩
  · refine key (bot_mem p hok)
      (by simp only [(answerIf_iff _ _).2.2, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, he]; tauto)
      fun d hd W h => ?_
    rw [(answerIf_iff _ _).2.2] at h ⊢
    exact fun hq => h (hpre _ _ (minSlots_sub hd) hq)

theorem askUnionIf_answered {ps : List (Standin n)} {w : Option Worlds} {budget : ℕ} {S T : List (Fin n)} {ℓ b : ℕ}
    {t : Witnesses n} (hwf : ∀ wd, w = some wd → wd.I.org.H.acyclicCheck = true)
    (h : askUnionIf pre ps w budget S T ℓ b = .answered t) :
    gatesSupplied ps w = true ∧ WitnessSpecBy (answerIf pre S T ℓ) (unionFamily ps w) t := by
  have key (k : ℕ) {t : Witnesses n} (h' : unionWitnessesIf pre w S T ℓ b k ps = .ok t) :
      WitnessSpecBy (answerIf pre S T ℓ) (unionFamilyFrom ps w k) t := by
    clear h
    induction ps generalizing k t with
    | nil => cases h'; rw [unionFamilyFrom_nil]; exact witnessSpecBy_empty
    | cons p ps ih =>
      rw [unionFamilyFrom_cons]
      simp only [unionWitnessesIf] at h'
      split at h'
      · rename_i hok
        split at h' <;> [split at h'; skip] <;> cases h'
        rename_i hw _ _ ht
        obtain ⟨hy, hn, he⟩ := worldPart_spec hok hwf hw
        exact witnessSpecBy_join (witnessesIf_spec hpre p _ S T ℓ _ _ _ hy hn he) (ih _ ‹_›)
      · rename_i hok
        split at h' <;> cases h'
        rename_i ht
        have : familyWith p (worldOK w k) = ∅ := by
          ext x; simp [familyWith, (family_empty_iff p).2 (by simpa using hok)]
        rw [this]
        exact witnessSpecBy_join witnessSpecBy_empty (ih _ ‹_›)
  unfold askUnionIf at h
  split at h <;> [cases h; split at h] <;> [cases h; split at h] <;> cases h
  rename_i hs _ _ ht
  exact ⟨by simpa using hs, unionFamily_eq ps w ▸ key 0 ht⟩

end Cascade.Standin

namespace Cascade.Answer
open Cascade.Standin

variable {n : ℕ}

/-- Correctness of an answer when a completion and a world answer by `ans`. -/
def StandinCorrectBy (ans : List (Fin n) × List Prep.GEdge → World → Ans) (a : StandinAsk n) : StandinAns n → Prop
  | .noAdmissible => gatesSupplied a.ps a.worlds = true ∧ a.fam = ∅
  | .determined x => gatesSupplied a.ps a.worlds = true ∧ a.fam.Nonempty ∧ ∀ y ∈ a.fam, ans y.1 y.2 = x
  | .underdetermined y z i => gatesSupplied a.ps a.worlds = true ∧ WitnessSpecBy ans a.fam ⟨y, z, i⟩ ∧
      2 ≤ y.isSome.toNat + z.isSome.toNat + i.isSome.toNat

theorem standinCorrect_eq (a : StandinAsk n) : StandinCorrect a = StandinCorrectBy (answerAt a.S a.T a.ℓ) a := by
  funext v; cases v <;> rfl

theorem standinCandidatesCorrect_eq (a : StandinAsk n) :
    StandinCandidatesCorrect a = StandinCorrectBy (answerAtCandidates a.S a.T a.ℓ) a := by
  funext v; cases v <;> rfl

theorem StandinCorrectBy.verdict_eq {ans : List (Fin n) × List Prep.GEdge → World → Ans} {a : StandinAsk n}
    {v : StandinAns n} (h : StandinCorrectBy ans a v) {q : Poss}
    (hq : ∀ x, q.has x = true ↔ ∃ y ∈ a.fam, ans y.1 y.2 = x) : v.verdict = Verdict.ofPoss q := by
  cases v with
  | noAdmissible =>
    refine ((Verdict.ofPoss_noAdmissible_iff q).2 ?_).symm
    have hx x : q.has x = false := Bool.eq_false_iff.2 fun hx => by
      obtain ⟨y, hy, -⟩ := (hq x).1 hx
      rw [h.2] at hy; exact hy
    exact ⟨hx .yes, hx .no, hx .inapplicable⟩
  | determined x =>
    refine ((Verdict.ofPoss_determined_iff q x).2 fun z => (hq z).trans ⟨?_, ?_⟩).symm
    · rintro ⟨y, hy, rfl⟩; exact h.2.2 y hy
    · rintro rfl; exact let ⟨y, hy⟩ := h.2.1; ⟨y, hy, h.2.2 y hy⟩
  | underdetermined y z i =>
    have he x : q.has x = (Witnesses.poss ⟨y, z, i⟩).has x := Bool.eq_iff_iff.2 ((hq x).trans (h.2.1.poss_has x).symm)
    obtain rfl : q = Witnesses.poss ⟨y, z, i⟩ := by
      cases q; exact Poss.mk.injEq .. ▸ ⟨he .yes, he .no, he .inapplicable⟩
    have := h.2.2
    revert this
    cases y <;> cases z <;> cases i <;> simp [StandinAns.verdict, Witnesses.poss, Verdict.ofPoss]

/-- The route under the presupposition `pre`. -/
def standinExecIf (pre : List (Fin n) → Prop) [DecidablePred pre] (k b : ℕ) (a : StandinAsk n) :
    RouteOut (StandinAns n) :=
  match askUnionIf pre a.ps a.worlds k a.S a.T a.ℓ b with
  | .answered t => .answer (ofWitnesses t)
  | .refused j => .decline (.resource "stand-in alternatives" j)
  | .stopped st i bb => .decline (.resource s!"{st}, alternative {i}" bb)
  | .unsupplied why => .decline (.missingMeaning why)

theorem standinExec_eq (k b : ℕ) (a : StandinAsk n) :
    standinExec k b a = standinExecIf (AllPresent · (a.S ++ a.T)) k b a := by
  simp only [standinExec, standinExecIf, askUnion_eq]; rfl

theorem standinCandidatesExec_eq (k b : ℕ) (a : StandinAsk n) :
    standinCandidatesExec k b a = standinExecIf (CandidatesPresent · a.S a.T) k b a := by
  simp only [standinCandidatesExec, standinExecIf, askUnionCandidates_eq]; rfl

theorem ofWitnesses_correctBy {ans : List (Fin n) × List Prep.GEdge → World → Ans} {a : StandinAsk n}
    {t : Witnesses n} (hs : gatesSupplied a.ps a.worlds = true) (h : WitnessSpecBy ans a.fam t) :
    StandinCorrectBy ans a (ofWitnesses t) := by
  have hp x : (t.get x).isSome = true ↔ ∃ y ∈ a.fam, ans y.1 y.2 = x := by rw [← h.poss_has]; cases x <;> rfl
  have only x (hx : ∀ z, (t.get z).isSome = true ↔ z = x) :
      a.fam.Nonempty ∧ ∀ y ∈ a.fam, ans y.1 y.2 = x :=
    ⟨let ⟨y, hy, _⟩ := (hp x).1 ((hx x).2 rfl); ⟨y, hy⟩, fun y hy => (hx _).1 ((hp _).2 ⟨y, hy, rfl⟩)⟩
  rcases t with ⟨_ | y, _ | z, _ | i⟩
  · refine ⟨hs, Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_⟩
    have := (hp _).2 ⟨y, hy, rfl⟩
    revert this; cases ans y.1 y.2 <;> simp [Witnesses.get]
  · exact ⟨hs, only _ (by rintro (_ | _ | _) <;> simp [Witnesses.get])⟩
  · exact ⟨hs, only _ (by rintro (_ | _ | _) <;> simp [Witnesses.get])⟩
  · exact ⟨hs, h, by simp⟩
  · exact ⟨hs, only _ (by rintro (_ | _ | _) <;> simp [Witnesses.get])⟩
  all_goals exact ⟨hs, h, by simp⟩

theorem standinExecIf_agree {pre : List (Fin n) → Prop} [DecidablePred pre]
    (hpre : ∀ P Q : List (Fin n), P ⊆ Q → pre P → pre Q) {k b : ℕ} {a : StandinAsk n} {v : StandinAns n}
    (hp : ∀ wd, a.worlds = some wd → wd.I.org.H.acyclicCheck = true) (h : standinExecIf pre k b a = .answer v) :
    StandinCorrectBy (answerIf pre a.S a.T a.ℓ) a v := by
  unfold standinExecIf at h
  split at h <;> cases h
  rename_i ht
  obtain ⟨hs, hw⟩ := askUnionIf_answered hpre hp ht
  exact ofWitnesses_correctBy hs hw

theorem standinExecIf_declines_supply {pre : List (Fin n) → Prop} [DecidablePred pre] {k b : ℕ} {a : StandinAsk n}
    {d : Decline} (h : standinExecIf pre k b a = .decline d) : d.isSupplyOrResource = true := by
  unfold standinExecIf at h
  split at h <;> cases h <;> rfl

end Cascade.Answer
