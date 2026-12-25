import CascadeMemory.Answer.Joint.AdequateAnswers

/-!
# Unsatisfiability as joint adequacy

A conjunctive normal form becomes a well-formed joint question (`ask_valid`) with one description, one candidate, and
one constraint that reads the variables as instances of one slot whose contract leaves it open.  The verdict that no
situation is admissible is adequate exactly when the form is unsatisfiable (`adequate_iff_unsat`).
-/

set_option autoImplicit false

namespace Cascade.Answer.JointAdequacy.Unsatisfiability
open Cascade.Answer.Readings _root_.Form.Joint _root_.Form.Joint.JInput _root_.Form.JointSlotsDemo

/-- Variable `k`: the slot `S` read at `k` copies of description `0`. -/
def var (k : ℕ) : JF := .slot "S" (List.replicate k 0)

/-- A form as a joint formula; the literal `(k, b)` says that variable `k` has the value `b`. -/
def formula (f : List (List (ℕ × Bool))) : JF :=
  f.foldr (fun c p => .and (c.foldr (fun l p => .or (if l.2 then var l.1 else .not (var l.1)) p) .ff) p) .tt

/-- The form as the one constraint, over a slot supplied as true and open by its contract; the question is trivial. -/
def ask (f : List (List (ℕ × Bool))) : JointAsk :=
  ⟨{ Jpack [formula f] with meanings := [⟨"S", .tt⟩], contracts := [⟨"S", .ff, .tt⟩] }, ⟨.tt, .tt⟩⟩

theorem formula_iff (J : JInput) {s : JSit} (hs : s.ref 0 = some 0) (σ : String → List ℕ → Prop)
    (f : List (List (ℕ × Bool))) :
    J.jholdsS s σ (formula f) ↔ ∀ c ∈ f, ∃ l ∈ c, (σ "S" (List.replicate l.1 0) ↔ l.2 = true) := by
  have hv (k : ℕ) : J.jholdsS s σ (var k) ↔ σ "S" (List.replicate k 0) := by
    have : (List.replicate k 0).mapM s.ref = some (List.replicate k 0) := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, List.mapM_cons, hs, ih]
    simp [var, jholdsS, this]
  have hc (c : List (ℕ × Bool)) :
      J.jholdsS s σ (c.foldr (fun l p => .or (if l.2 then var l.1 else .not (var l.1)) p) .ff) ↔
        ∃ l ∈ c, (σ "S" (List.replicate l.1 0) ↔ l.2 = true) := by
    induction c with
    | nil => simp [jholdsS]
    | cons l c ih => rcases l with ⟨k, _ | _⟩ <;> simp [jholdsS, ih, hv]
  induction f with
  | nil => simp [formula, jholdsS]
  | cons c f ih => rw [List.forall_mem_cons]; exact and_congr (hc c) ih

theorem ask_valid (f : List (List (ℕ × Bool))) : validateJoint (ask f) = none := by
  have h : (ask f).J.fmlOK (formula f) = true := by
    have ha (p q : JF) (hp : (ask f).J.fmlOK p = true) (hq : (ask f).J.fmlOK q = true) :
        (ask f).J.fmlOK (.and p q) = true ∧ (ask f).J.fmlOK (.or p q) = true := by
      simp_all [fmlOK, fmlChecks, JF.descs, JF.refsNamed, JF.typesOf, JF.members, JF.roles, JF.disputesOf]
      tauto
    have hv (l : ℕ × Bool) : (ask f).J.fmlOK (if l.2 then var l.1 else .not (var l.1)) = true := by
      rcases l with ⟨k, _ | _⟩ <;>
        simp [fmlOK, fmlChecks, JF.descs, JF.refsNamed, JF.typesOf, JF.members, JF.roles, JF.disputesOf,
          var, ask, Jpack]
    suffices H : ∀ g : List (List (ℕ × Bool)), (ask f).J.fmlOK (formula g) = true from H f
    intro g
    induction g with
    | nil => rfl
    | cons c g ih =>
      refine (ha _ _ ?_ ih).1
      induction c with
      | nil => rfl
      | cons l c ih => exact (ha _ _ (hv l) ih).2
  have hw : (ask f).J.wf = true := by
    simp only [wf, declsOK, declChecks, List.all_append, List.all_cons, Bool.and_eq_true, List.all_nil]
    and_intros <;> first | trivial | exact List.all_eq_true.2 fun c hc => List.mem_singleton.1 hc ▸ h
  simp only [validateJoint, hw]
  rfl

theorem adequate_iff_unsat (f : List (List (ℕ × Bool))) :
    JointAdequate (ask f) .noAdmissible ↔ ¬ ∃ v : ℕ → Bool, ∀ c ∈ f, ∃ l ∈ c, v l.1 = l.2 := by
  have href {s : JSit} (h : (ask f).J.Frame s) : s.ref 0 = some 0 := by
    simpa [ask, Jpack, candOf] using h.dom 0
  have hrel (M) : ((ask f).J.crSpace (ask f).q).Relative M := by
    rintro s - ⟨n, args⟩ - lo hi h
    by_cases hn : "S" = n
    · subst hn
      obtain ⟨rfl, rfl⟩ : Form.Lf.ff = lo ∧ Form.Lf.tt = hi := by
        simpa [ask, contractLf, contractOf, SF.inst] using h
      exact ⟨False.elim, fun _ => trivial⟩
    · simp [ask, contractLf, contractOf, hn] at h
  rw [jointAdequate_iff, SuppliedRelative, and_iff_right (hrel _)]
  constructor
  · rintro h ⟨v, hv⟩
    obtain ⟨s, hs⟩ : ∃ s, (ask f).J.Frame s := by
      have h := (Jpack []).slotAdequacy_sound (q := ⟨.tt, .tt⟩) (v := .determined .yes) (by decide)
      have hy : Ans.yes ∈ ((Jpack []).crSpace ⟨.tt, .tt⟩).field (Jpack []).slotSem := by
        rw [Space.verdict_determined_iff.1 (h.2.2.1 _ h.1)]; rfl
      obtain ⟨s, ⟨hs, -⟩, -⟩ := hy
      have hf := (Jpack []).potential_frame hs
      exact ⟨s, hf.dom, hf.exist, hf.comp, hf.rep, hf.typ⟩
    have hc : (ask f).J.ConsUnder s fun _ args => v args.length = true := fun c hc => by
      obtain rfl := List.mem_singleton.1 hc
      refine (formula_iff _ (href hs) _ f).2 fun c hc => (hv c hc).imp fun l hl => ⟨hl.1, ?_⟩
      simp [hl.2]
    have := Space.verdict_noAdmissible_iff.1 (h (fun _ _ args => v args.length = true) (hrel _))
    exact Set.eq_empty_iff_forall_notMem.1 this s ⟨⟨_, ((ask f).J.admUnder_frame s _).2 ⟨hs, hc⟩⟩, hc⟩
  · classical
    refine fun h M _ => Space.verdict_noAdmissible_iff.2 (Set.eq_empty_of_forall_notMem fun s ⟨hs, hc⟩ => h ?_)
    have := (formula_iff _ (href ((ask f).J.potential_frame hs)) _ f).1 (hc _ (List.mem_singleton_self _))
    exact ⟨fun k => decide (M s "S" (List.replicate k 0)), fun c hc => (this c hc).imp fun l hl =>
      ⟨hl.1, by rw [Bool.eq_iff_iff]; simpa using hl.2⟩⟩

end Cascade.Answer.JointAdequacy.Unsatisfiability
