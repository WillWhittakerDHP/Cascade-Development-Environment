import Prep.Prepare

/-!
# Prep.Validate — what a request must satisfy before any supplied meaning is consulted

A request is **valid on an input** (`requestValid`) when the input is well formed, the arguments of
its slots are in scope (`argNeeds`), and its **skeleton** — the request with every slot replaced by
`tt` (`Request.skeleton`) — passes the evaluator's scope check (`Cascade.Input.checkQ`).  Validity
consults no catalogue: it concerns only the input and the request's own vocabulary.

* `fmlOK_elabR` — the scope check of an elaborated formula is **exactly** the scope check of its
  skeleton together with the scope check of each slot's compiled formula at the binder depth where
  the slot occurs (`RFml.slotsAt`).
* `prepare_ready_valid` — a request that preparation admits is valid; `prepare_blocked_of_invalid` —
  an invalid request is blocked by preparation.  Refusing invalid requests therefore never refuses a
  request that has a prepared meaning.
* `prepare_blocked_supply` — on a **valid** request, every reason preparation blocks concerns the
  supplied meanings: either every listed need is about a slot's supply (`PNeed.concernsSupply`), or
  some supplied slot compiles to a formula that is out of scope where the slot occurs.  A refusal of a
  valid request for a blocked preparation is therefore a refusal for missing or defective supplied
  meaning, never a statement about the input or the request's own vocabulary.
-/

namespace Prep
open Cascade Inquiry

/-- Slot occurrences, each with the binder depth at which it occurs. -/
def RFml.slotsAt : Nat → RFml → List (Nat × List Tm × Nat)
  | _, .base _ => []
  | dep, .slot n args => [(n, args, dep)]
  | dep, .not p => p.slotsAt dep
  | dep, .and p q => p.slotsAt dep ++ q.slotsAt dep
  | dep, .or p q => p.slotsAt dep ++ q.slotsAt dep
  | dep, .allQ κ p => κ.slotsAt (dep + 1) ++ p.slotsAt (dep + 1)
  | dep, .someQ κ p => κ.slotsAt (dep + 1) ++ p.slotsAt (dep + 1)

/-- The skeleton of a request formula: every slot replaced by `tt`. -/
def skeleton (φ : RFml) : Fml := elabR (fun _ _ => .tt) φ

/-- The skeleton of a request: its own vocabulary, with no supplied meaning. -/
def Request.skeleton (r : Request) : Question := ⟨Prep.skeleton r.presup, Prep.skeleton r.body⟩

private theorem and4 (a b c d : Bool) : ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **The scope check of an elaborated formula decomposes exactly** into the check of the skeleton
and the checks of the compiled slot formulas at their depths. -/
theorem fmlOK_elabR (I : Input) (nL : Nat) (c : Nat → List Tm → Fml) :
    ∀ (φ : RFml) (dep : Nat), I.fmlOK nL dep (elabR c φ) =
      (I.fmlOK nL dep (skeleton φ) && (φ.slotsAt dep).all (fun o => I.fmlOK nL o.2.2 (c o.1 o.2.1)))
  | .base φ, dep => by simp [elabR, skeleton, RFml.slotsAt]
  | .slot n args, dep => by simp [elabR, skeleton, RFml.slotsAt, Input.fmlOK]
  | .not p, dep => by
    simp only [elabR, skeleton, RFml.slotsAt, Input.fmlOK] at *
    exact fmlOK_elabR I nL c p dep
  | .and p q, dep => by
    have hp := fmlOK_elabR I nL c p dep
    have hq := fmlOK_elabR I nL c q dep
    simp only [skeleton] at hp hq
    simp only [elabR, skeleton, RFml.slotsAt, Input.fmlOK, List.all_append, hp, hq]
    exact and4 _ _ _ _
  | .or p q, dep => by
    have hp := fmlOK_elabR I nL c p dep
    have hq := fmlOK_elabR I nL c q dep
    simp only [skeleton] at hp hq
    simp only [elabR, skeleton, RFml.slotsAt, Input.fmlOK, List.all_append, hp, hq]
    exact and4 _ _ _ _
  | .allQ κ p, dep => by
    have hk := fmlOK_elabR I nL c κ (dep + 1)
    have hp := fmlOK_elabR I nL c p (dep + 1)
    simp only [skeleton] at hk hp
    simp only [elabR, skeleton, RFml.slotsAt, Input.fmlOK, List.all_append, hk, hp]
    exact and4 _ _ _ _
  | .someQ κ p, dep => by
    have hk := fmlOK_elabR I nL c κ (dep + 1)
    have hp := fmlOK_elabR I nL c p (dep + 1)
    simp only [skeleton] at hk hp
    simp only [elabR, skeleton, RFml.slotsAt, Input.fmlOK, List.all_append, hk, hp]
    exact and4 _ _ _ _

/-- The elaborated formula is in scope only if its skeleton is. -/
theorem skeleton_of_elabR {I : Input} {nL dep : Nat} {c : Nat → List Tm → Fml} {φ : RFml}
    (h : I.fmlOK nL dep (elabR c φ) = true) : I.fmlOK nL dep (skeleton φ) = true := by
  rw [fmlOK_elabR] at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- **Validity of a request on an input.**  Consults no catalogue. -/
def requestValid (I : Input) (r : Request) : Bool :=
  I.checkWF && (argNeeds I 0 r.presup ++ argNeeds I 0 r.body).isEmpty && I.checkQ r.skeleton

/-- A need that concerns a supplied meaning (a missing supply, an arity mismatch, or a defect of the
supply on this input). -/
def PNeed.concernsSupply : PNeed → Bool
  | .meaning _ _ => true
  | .arity _ _ _ => true
  | .edgeNotInOrg _ _ _ => true
  | .gateDesc _ _ => true
  | .edgeNotAdmitted _ _ _ => true
  | .vacuousLink _ => true
  | .inputMalformed => false
  | .syn _ => false

theorem problems_concernSupply (I : Input) (name : Nat) (s : Supply) :
    ∀ m ∈ s.problems I name, m.concernsSupply = true := by
  intro m hm
  cases s with
  | table bs => simp [Supply.problems] at hm
  | link edges ℓ dm =>
    simp only [Supply.problems, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hm
    rcases hm with ⟨e, -, hm⟩ | hm
    · rcases hm with (hm | hm) | ⟨d, -, rfl⟩
      · split at hm
        · cases hm
        · simp only [List.mem_singleton] at hm; subst hm; rfl
      · split at hm
        · cases hm
        · simp only [List.mem_singleton] at hm; subst hm; rfl
      · rfl
    · split at hm
      · simp only [List.mem_singleton] at hm; subst hm; rfl
      · cases hm

/-- Every need of a request formula concerns a supplied meaning. -/
theorem rNeeds_concernSupply (S : Catalogue) (I : Input) :
    ∀ (φ : RFml), ∀ m ∈ rNeeds S I φ, m.concernsSupply = true
  | .base _, m, hm => by simp [rNeeds] at hm
  | .slot n args, m, hm => by
    simp only [rNeeds, slotNeed] at hm
    split at hm
    · simp only [List.mem_singleton] at hm; subst hm; rfl
    · rename_i s _
      rcases List.mem_append.mp hm with hm | hm
      · split at hm
        · cases hm
        · simp only [List.mem_singleton] at hm; subst hm; rfl
      · exact problems_concernSupply I n s m hm
  | .not p, m, hm => rNeeds_concernSupply S I p m hm
  | .and p q, m, hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact rNeeds_concernSupply S I p m hm
    · exact rNeeds_concernSupply S I q m hm
  | .or p q, m, hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact rNeeds_concernSupply S I p m hm
    · exact rNeeds_concernSupply S I q m hm
  | .allQ κ p, m, hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact rNeeds_concernSupply S I κ m hm
    · exact rNeeds_concernSupply S I p m hm
  | .someQ κ p, m, hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact rNeeds_concernSupply S I κ m hm
    · exact rNeeds_concernSupply S I p m hm

/-- With no need left, every slot occurrence has a supplied meaning. -/
theorem rNeeds_nil_supplied (S : Catalogue) (I : Input) :
    ∀ (φ : RFml) (dep : Nat), rNeeds S I φ = [] → ∀ o ∈ φ.slotsAt dep, (lookup S o.1).isSome = true
  | .base _, _, _, o, ho => by simp [RFml.slotsAt] at ho
  | .slot n args, dep, h, o, ho => by
    simp only [RFml.slotsAt, List.mem_singleton] at ho
    subst ho
    simp only [rNeeds, slotNeed] at h
    split at h
    · cases h
    · rename_i s hs; simp [hs]
  | .not p, dep, h, o, ho => rNeeds_nil_supplied S I p dep h o ho
  | .and p q, dep, h, o, ho => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    rcases List.mem_append.mp ho with ho | ho
    · exact rNeeds_nil_supplied S I p dep h1 o ho
    · exact rNeeds_nil_supplied S I q dep h2 o ho
  | .or p q, dep, h, o, ho => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    rcases List.mem_append.mp ho with ho | ho
    · exact rNeeds_nil_supplied S I p dep h1 o ho
    · exact rNeeds_nil_supplied S I q dep h2 o ho
  | .allQ κ p, dep, h, o, ho => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    rcases List.mem_append.mp ho with ho | ho
    · exact rNeeds_nil_supplied S I κ (dep + 1) h1 o ho
    · exact rNeeds_nil_supplied S I p (dep + 1) h2 o ho
  | .someQ κ p, dep, h, o, ho => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    rcases List.mem_append.mp ho with ho | ho
    · exact rNeeds_nil_supplied S I κ (dep + 1) h1 o ho
    · exact rNeeds_nil_supplied S I p (dep + 1) h2 o ho

theorem allNeeds_parts {S : Catalogue} {I : Input} {r : Request} (h : allNeeds S I r = []) :
    rNeeds S I r.presup = [] ∧ rNeeds S I r.body = [] ∧
      (argNeeds I 0 r.presup ++ argNeeds I 0 r.body) = [] := by
  unfold allNeeds at h
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
  obtain ⟨h3, h4⟩ := List.append_eq_nil_iff.mp h1
  exact ⟨h3, h4, h2⟩

/-- **A request that preparation admits is valid.** -/
theorem prepare_ready_valid {S : Catalogue} {I : Input} {r : Request} {q : Question}
    (h : prepare S I r = .ready q) : requestValid I r = true := by
  obtain ⟨hwf, -, -, hn, hq, -⟩ := (prepare_ready_iff S I r q).mp h
  obtain ⟨-, -, ha⟩ := allNeeds_parts hn
  simp only [Input.checkQ, Bool.and_eq_true] at hq
  simp only [requestValid, hwf, ha, List.isEmpty_nil, Request.skeleton, Input.checkQ, Bool.true_and,
    Bool.and_eq_true]
  exact ⟨skeleton_of_elabR hq.1, skeleton_of_elabR hq.2⟩

/-- **An invalid request is blocked by preparation**: refusing invalid requests refuses no request
that has a prepared meaning. -/
theorem prepare_blocked_of_invalid {S : Catalogue} {I : Input} {r : Request}
    (h : requestValid I r = false) : ∃ ns, prepare S I r = .blocked ns := by
  cases hp : prepare S I r with
  | blocked ns => exact ⟨ns, rfl⟩
  | ready q => rw [prepare_ready_valid hp] at h; cases h

/-- **On a valid request every reason preparation blocks concerns the supplied meanings**: either
every need listed concerns a slot's supply, or some slot occurrence has a supply whose compiled
formula is out of scope at the depth where the slot occurs. -/
theorem prepare_blocked_supply {S : Catalogue} {I : Input} {r : Request} {ns : List PNeed}
    (hv : requestValid I r = true) (h : prepare S I r = .blocked ns) :
    (∀ m ∈ ns, m.concernsSupply = true) ∨
      ∃ o ∈ r.presup.slotsAt 0 ++ r.body.slotsAt 0, ∃ s, lookup S o.1 = some s ∧
        I.fmlOK I.laws.length o.2.2 (s.compile I o.2.1) = false := by
  simp only [requestValid, Bool.and_eq_true, List.isEmpty_iff] at hv
  obtain ⟨⟨hwf, ha⟩, hsk⟩ := hv
  unfold prepare at h
  rw [if_pos hwf] at h
  by_cases hn : allNeeds S I r = []
  · rw [if_pos hn] at h
    obtain ⟨hp, hb, -⟩ := allNeeds_parts hn
    by_cases hq : I.checkQ (elabQ S I r) = true
    · rw [if_pos hq] at h; cases h
    · right
      simp only [Request.skeleton, Input.checkQ, Bool.and_eq_true] at hsk
      simp only [elabQ, Input.checkQ, Bool.and_eq_true, not_and_or] at hq
      rw [fmlOK_elabR, fmlOK_elabR] at hq
      simp only [hsk.1, hsk.2, Bool.true_and, List.all_eq_true, not_forall] at hq
      have pick : ∀ (φ : RFml), rNeeds S I φ = [] → ∀ o ∈ φ.slotsAt 0,
          I.fmlOK I.laws.length o.2.2 (cOf S I o.1 o.2.1) = false →
          ∃ s, lookup S o.1 = some s ∧ I.fmlOK I.laws.length o.2.2 (s.compile I o.2.1) = false := by
        intro φ hφ o ho hf
        have hs := rNeeds_nil_supplied S I φ 0 hφ o ho
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hs
        refine ⟨s, hs, ?_⟩
        simpa [cOf, hs] using hf
      rcases hq with ⟨o, ho, hf⟩ | ⟨o, ho, hf⟩
      · exact ⟨o, List.mem_append_left _ ho, pick _ hp o ho (by simpa using hf)⟩
      · exact ⟨o, List.mem_append_right _ ho, pick _ hb o ho (by simpa using hf)⟩
  · rw [if_neg hn] at h
    simp only [Result.blocked.injEq] at h
    subst h
    left
    intro m hm
    unfold allNeeds at hm
    rw [ha, List.append_nil] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact rNeeds_concernSupply S I _ m hm
    · exact rNeeds_concernSupply S I _ m hm

end Prep
