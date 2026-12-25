import CascadeMemory.Answer.Polar.SeparatedPremises
import CascadeMemory.Inquiry.Locality.BlockAnswers
import CascadeMemory.Reference.Policies.ReportPolicies
import Inquiry.Evidence
import Organization.Atoms

/-!
# What withdrawing sources deletes

Putting sources on `record` leaves the same admissible interpretations as deleting exactly their reports
(`admissibleA_withdraw_iff`, `admissible_retract_iff`).  An input whose constraints and candidates alone leave no
interpretation has the verdict `noAdmissible` whatever is accepted besides and whichever sources are withdrawn
(`noAdmissible_of_constraints`).

On an input whose containment is acyclic, withdrawing sources that report nothing inside a separated block, so that
the outside becomes satisfiable, gives the answers of the block (`possible_retract_iff`).  In an example, withdrawing
a source with contradictory reports about another description settles the question if the report on the description
asked about has another source, and no withdrawal of sources gives that answer if it has the same one
(`Examples.remote_conflict`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open _root_.Inquiry Reference Reference.Policies Support.Separation Answer.Polar.SeparatedPremises

theorem admissibleA_withdraw_iff (A : Atoms) (I : InputA) (S : List ℕ) (W : World) :
    AdmissibleA A (S.foldr (fun s J => setPol J s .record) I) W ↔
      AdmissibleA A { I with reports := I.reports.filter (·.source ∉ S) } W := by
  have pol (t : ℕ) : (S.foldr (fun s J => setPol J s .record) I).policyOf t =
        if t ∈ S then .record else I.policyOf t := by
    induction S with
    | nil => simp
    | cons s S ih => rw [List.foldr_cons, policyOf_setPol, ih]; by_cases h : t = s <;> simp [h]
  have e : S.foldr (fun s J => setPol J s .record) I =
      { I with policy := (S.foldr (fun s J => setPol J s .record) I).policy } := by
    clear pol
    induction S with
    | nil => rfl
    | cons s S ih => rw [List.foldr_cons, ih]; rfl
  rw [e] at pol ⊢
  refine ⟨fun h => ⟨h.dom, h.exist, h.cons, fun r hr => ?_⟩, fun h => ⟨h.dom, h.exist, h.cons, fun r hr => ?_⟩⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hr
    have := h.rep r hr.1
    rwa [pol, if_neg hr.2] at this
  · rw [pol]
    split_ifs with hs
    · trivial
    · exact h.rep r (List.mem_filter.2 ⟨hr, by simpa using hs⟩)

theorem admissible_retract_iff (I : Input) (S : List ℕ) (W : World) :
    Admissible (S.foldr (fun s J => retractSource J s) I) W ↔
      Admissible { I with reports := I.reports.filter (·.source ∉ S) } W := by
  have e : (S.foldr (fun s J => retractSource J s) I).toA = S.foldr (fun s J => setPol J s .record) I.toA ∧
      (S.foldr (fun s J => retractSource J s) I).org = I.org := by
    induction S with
    | nil => exact ⟨rfl, rfl⟩
    | cons s S ih => exact ⟨by rw [List.foldr_cons, List.foldr_cons, ← ih.1]; rfl, ih.2⟩
  rw [Organization.Atoms.admissible_iff, Organization.Atoms.admissible_iff, e.1, e.2]
  exact admissibleA_withdraw_iff _ _ S W

theorem answerOf_retract (I : Input) (S : List ℕ) (q : Question) (W : World) :
    answerOf (S.foldr (fun s J => retractSource J s) I) q W = answerOf I q W := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    let J := S.foldr (fun s J => retractSource J s) I
    exact (_root_.Inquiry.Examples.answerOf_congr J (retractSource J s) rfl rfl rfl q W).trans ih

theorem noAdmissible_of_constraints {I : Input} (h : ¬ ∃ W, Admissible { I with reports := [] } W)
    (φs : List Fml) (S : List ℕ) (q : Question) :
    semanticAnswer (S.foldr (fun s J => retractSource J s) (condAll I φs)) q = .noAdmissible := by
  rw [semanticAnswer_noAdmissible_iff]
  rintro ⟨W, hW⟩
  have hW := (admissible_retract_iff _ S W).1 hW
  refine h ⟨W, hW.dom, hW.exist, fun c hc => ?_, by simp⟩
  let K : Input := { condAll I φs with reports := (condAll I φs).reports.filter (·.source ∉ S) }
  exact (fsem_congr { I with reports := [] } K rfl rfl W _ [] c).1 (hW.cons c (List.mem_append_left _ hc))

theorem possible_retract_iff {I : Input} {q : Question} {P : GV → Bool} {S : List ℕ}
    (hc : I.org.H.acyclicCheck = true) (hs : sepOK I q P = true)
    (hin : ∀ r ∈ I.reports, r.source ∈ S → inside P (I.reportG r) = false)
    (hout : OutsideSat (I.allVars2 q) I.gdom
      (({ I with reports := I.reports.filter (·.source ∉ S) } : Input).constraintsG2 q) P) (a : Ans) :
    PossibleAns (S.foldr (fun s J => retractSource J s) I) q a ↔
      a.code ∈ Locality.blockValues (I.allVars2 q) I.gdom (I.constraintsG2 q) P .ans := by
  let J : Input := { I with reports := I.reports.filter (·.source ∉ S) }
  have mem {c : G} : (c ∈ J.constraintsG2 q → c ∈ I.constraintsG2 q) ∧
      (c ∈ I.constraintsG2 q → inside P c = true → c ∈ J.constraintsG2 q) := by
    rw [show c ∈ J.constraintsG2 q ↔ _ from mem_constraintsG2 I I.constraints _ q c,
      show c ∈ I.constraintsG2 q ↔ _ from mem_constraintsG2 I I.constraints I.reports q c]
    refine ⟨.imp_right (.imp_right fun ⟨r, hr, e⟩ => ⟨r, (List.mem_filter.1 hr).1, e⟩),
      fun h hP => h.imp_right (.imp_right ?_)⟩
    rintro ⟨r, hr, rfl⟩
    exact ⟨r, List.mem_filter.2 ⟨hr, by simpa using fun h => absurd hP (by simp [hin r hr h])⟩, rfl⟩
  obtain ⟨hsep, hans⟩ := separated_of_sepOK I hs
  have hv : ∀ u ∈ J.allVars2 q, u ∈ I.allVars2 q := fun _ =>
    mem_allVars2 I I.constraints _ (fun _ h => h) fun _ h => (List.mem_filter.1 h).1
  rw [← Locality.values_eq_blockValues (fun c hc => hsep c (mem.1 hc)) (fun c hP => ⟨mem.1, fun h => mem.2 h hP⟩)
        hans hout]
  simp only [PossibleAns, admissible_retract_iff, answerOf_retract]
  refine Iff.trans ?_ (J.ground2_iff_semantic q _ hv hc a).symm |>.trans ?_
  · exact exists_congr fun W => and_congr_right fun _ => by
      rw [_root_.Inquiry.Examples.answerOf_congr I J rfl rfl rfl]
  · simp only [Sol, Set.mem_ofPred_eq, and_assoc]; rfl

namespace Examples

open _root_.Inquiry.Examples (O0)

/-- Source `0`, read strictly, says two opposite things of description `1`; source `s` reports on description `0`. -/
def conflict (s : ℕ) : Input where
  nDesc := 2
  cands := [[some 0], [some 1]]
  org := O0
  reports := [⟨s, 0, 0, true⟩, ⟨0, 1, 0, true⟩, ⟨0, 1, 0, false⟩]
  policy := [(0, .strict), (1, .strict)]
  constraints := []
  laws := []

theorem remote_conflict :
    let q : Question := ⟨.tt, .attrIs 0 (.d 0) true⟩
    (∀ s, semanticAnswer (conflict s) q = .noAdmissible) ∧
      semanticAnswer (retractSource (conflict 1) 0) q = .determined .yes ∧
      ∀ S : List ℕ, semanticAnswer (S.foldr (fun s J => retractSource J s) (conflict 0)) q ≠ .determined .yes := by
  intro q
  let w (v : Bool) : World := ⟨fun d => if d = 0 then some 0 else if d = 1 then some 1 else none,
        fun _ => true, fun _ _ => v⟩
  have dom (v : Bool) (d : ℕ) : (w v).ref d ∈ (conflict 0).candOf d := by
    rcases d with _ | _ | d <;> simp [w, conflict, Input.candOf]
  have bad (s : ℕ) (W : World) : ¬ Admissible (conflict s) W := fun h => by
    obtain ⟨b, hb, h1⟩ := h.rep ⟨0, 1, 0, true⟩ (by simp [conflict])
    obtain ⟨b', hb', h2⟩ := h.rep ⟨0, 1, 0, false⟩ (by simp [conflict])
    rw [hb] at hb'; cases hb'; rw [h1] at h2; cases h2
  refine ⟨fun s => (semanticAnswer_noAdmissible_iff _ q).2 fun ⟨W, h⟩ => bad s W h, ?_, fun S h => ?_⟩
  · refine (semanticAnswer_determined_iff _ q _).2 ⟨⟨w true, dom true, fun _ _ _ _ => rfl,
        by simp [conflict, retractSource],
      fun r hr => ?_⟩, fun W h => ?_⟩
    · simp only [conflict, retractSource, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [Input.policyOf, retractSource, conflict, reportHolds, w]
    · obtain ⟨b, hb, h1⟩ := h.rep ⟨1, 0, 0, true⟩ (by simp [conflict, retractSource])
      simp only [answerOf, q, fsem, Tm.eval, if_true]
      exact if_pos ⟨b, hb, h1⟩
  · rw [semanticAnswer_determined_iff] at h
    by_cases h0 : 0 ∈ S
    · have := h.2 (w false) ((admissible_retract_iff _ S _).2 ⟨dom false, fun _ _ _ _ => rfl, by simp [conflict],
        by simp [conflict, h0]⟩)
      rw [answerOf_retract] at this
      simp [answerOf, q, fsem, Tm.eval, w] at this
    · obtain ⟨W, hW⟩ := h.1
      have := (admissible_retract_iff _ S W).1 hW
      exact bad 0 W ⟨this.dom, this.exist, by simp [conflict], fun r hr => this.rep r (by simp_all [conflict])⟩

end Examples

end Cascade.Inquiry.Revision
