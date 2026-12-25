import CascadeMemory.Correspondence.Presentations.Transfer
import CascadeMemory.Reference.Designation.AttributionPreservation

/-!
# Splitting sources: clauses accepted one by one

A native policy attaches to a source, so a document whose clauses are accepted separately enters as several source
labels.  An input with listed reports and policies admits the worlds where each report holds under its own policy, if
reports of one source carry one policy (`withReports_admissible`).  With one label per clause of each document, the
translation `ledgerInput` of an entry ledger agrees with withdrawing documents and accepting clauses
(`ledgerInput_translation`): a withdrawal deletes all the document's labels.  Existence claims of both polarities are
an instance (`existence_translation`).  The input does not determine which labels a document holds
(`no_withdraw_document_on_input`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation

open Cascade.Reference
open Cascade.Withdrawal.Ledgers.EntryLedger (State Op act runOps status inForce fam)
open Cascade.Correspondence.Presentations.Transfer (HObs HStrong)

/-- The input `J` with exactly the listed reports, each source listed with the policy beside its report. -/
def withReports (J : InputA) (cs : List (Report × Policy)) : InputA :=
  { J with reports := cs.map Prod.fst, policy := cs.map fun c => (c.1.source, c.2) }

theorem withReports_admissible {A : Atoms} {J : InputA} {cs : List (Report × Policy)} {W : World}
    (h : ∀ c ∈ cs, ∀ c' ∈ cs, c.1.source = c'.1.source → c.2 = c'.2) :
    AdmissibleA A (withReports J cs) W ↔
      AdmissibleA A (withReports J []) W ∧ ∀ c ∈ cs, reportHolds W c.1 c.2 := by
  have hp : ∀ c ∈ cs, (withReports J cs).policyOf c.1.source = c.2 := by
    intro c hc
    unfold InputA.policyOf
    cases hf : (withReports J cs).policy.find? (fun p => p.1 == c.1.source) with
    | none => simpa using List.find?_eq_none.1 hf _ (List.mem_map_of_mem hc)
    | some p =>
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
      exact h c' hc' c hc (by simpa using List.find?_some hf)
  constructor
  · intro H
    exact ⟨⟨H.dom, H.exist, H.cons, by simp [withReports]⟩,
      fun c hc => hp c hc ▸ H.rep c.1 (List.mem_map_of_mem hc)⟩
  · rintro ⟨H, hr⟩
    refine ⟨H.dom, H.exist, H.cons, fun r hr' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr'
    exact (hp c hc).symm ▸ hr c hc

/-- Delete every report of the sources in `L`, with their policies. -/
def deleteSources (L : ℕ → Prop) [DecidablePred L] (I : InputA) : InputA :=
  { I with reports := I.reports.filter fun r => ¬ L r.source, policy := I.policy.filter fun e => ¬ L e.1 }

theorem deleteSources_withReports (L : ℕ → Prop) [DecidablePred L] (J : InputA)
    (cs : List (Report × Policy)) :
    deleteSources L (withReports J cs) = withReports J (cs.filter fun c => ¬ L c.1.source) := by
  simp only [deleteSources, withReports, List.filter_map]; rfl

/-- Edits of a native input: delete a source, or replace the policy listed for it. -/
inductive SourceEdit
  | delete (s : ℕ)
  | setPolicy (s : ℕ) (p : Policy)

def editInput (I : InputA) : SourceEdit → InputA
  | .delete s => deleteSources (· = s) I
  | .setPolicy s p => { I with policy := I.policy.map fun e => if e.1 = s then (s, p) else e }

theorem runOps_delete (I : InputA) (L : List ℕ) :
    runOps editInput I (L.map .delete) = deleteSources (· ∈ L) I := by
  induction L generalizing I with
  | nil => simp [runOps, deleteSources]
  | cons s L ih =>
    rw [List.map_cons, Withdrawal.Ledgers.EntryLedger.runOps_cons, ih]
    simp only [editInput, deleteSources, List.filter_filter, List.mem_cons, not_or, Bool.decide_and]
    congr 2 <;> funext <;> rw [Bool.and_comm]

section Ledger
variable {P D : Type*} [DecidableEq P] [DecidableEq D]
  (J : InputA) (form : P → Report) (pol : P → Policy) (lab : P → D → ℕ)

/-- A ledger as a native input: the clause `p` of document `d` is the report `form p` under the label
`lab p d`, with policy `pol p` if it is accepted and `record` if it is only recorded. -/
def ledgerInput (S : State P D) : InputA :=
  withReports J (S.map fun e => ({ form e.content with source := lab e.content e.doc },
    if status S e.content e.doc = .accepted then pol e.content else .record))

/-- Withdrawing a document deletes its label for every content; accepting a clause sets the policy of its
label. -/
noncomputable def splitEdits [Fintype P] : Op P D → List SourceEdit
  | .withdraw d => (Finset.univ.toList.map fun p => lab p d).map .delete
  | .accept p d => [.setPolicy (lab p d) (pol p)]

variable {J form pol lab}

theorem ledgerInput_translation [Fintype P] {A : Atoms} {ext : P → Set World}
    (hlab : Function.Injective2 lab)
    (hext : ∀ W, AdmissibleA A (withReports J []) W → ∀ p, reportHolds W (form p) (pol p) ↔ W ∈ ext p) :
    HObs (fun (S : State P D) W => AdmissibleA A (withReports J []) W ∧ W ∈ fam ext S)
        (AdmissibleA A) id id (ledgerInput J form pol lab) ∧
      HStrong act editInput (splitEdits pol lab) (ledgerInput J form pol lab) := by
  constructor
  · intro S W
    refine propext ((withReports_admissible ?_).trans (and_congr_right fun hW => ?_))
    · simp only [List.mem_map]
      rintro _ ⟨e, -, rfl⟩ _ ⟨e', -, rfl⟩ h
      obtain ⟨h1, h2⟩ := hlab h
      simp [h1, h2]
    · have hs : ∀ p s, reportHolds W { form p with source := s } (pol p) ↔ W ∈ ext p := fun p s => by
        rw [← hext W hW p]; cases pol p <;> rfl
      simp only [List.forall_mem_map, fam, Set.mem_iInter,
        Withdrawal.Ledgers.EntryLedger.mem_inForce_iff]
      constructor
      · rintro H p ⟨d, hd⟩
        have := H _ hd
        rw [if_pos (Withdrawal.Ledgers.EntryLedger.status_eq_accepted_iff.2 hd)] at this
        exact (hs _ _).1 this
      · intro H e _
        split_ifs with h
        · exact (hs _ _).2 (H _ ⟨_, Withdrawal.Ledgers.EntryLedger.status_eq_accepted_iff.1 h⟩)
        · trivial
  · rintro S (d | ⟨p, d⟩)
    · rw [splitEdits, runOps_delete, ledgerInput, ledgerInput, deleteSources_withReports,
        List.filter_map]
      have hL : ∀ e : Withdrawal.Ledgers.EntryLedger.Entry P D,
          lab e.content e.doc ∈ Finset.univ.toList.map (fun p => lab p d) ↔ e.doc = d := fun e => by
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ => (hlab h).2.symm, fun h => ⟨_, by rw [h]⟩⟩
      simp only [act, Withdrawal.Ledgers.EntryLedger.withdraw, Function.comp_def, hL]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have he : e.doc ≠ d := by simpa using (List.mem_filter.1 he).2
      have := Withdrawal.Ledgers.EntryLedger.status_withdraw d S e.content e.doc
      rw [if_neg he] at this
      exact congrArg (fun s => (_, if s = .accepted then pol e.content else .record)) this
    · have hst := Withdrawal.Ledgers.EntryLedger.status_act S (.accept p d)
      simp only [act, Withdrawal.Ledgers.EntryLedger.stepAt] at hst
      simp only [splitEdits, runOps, List.foldl, editInput, ledgerInput, withReports, act, hst,
        List.map_map]
      simp only [Withdrawal.Ledgers.EntryLedger.accept, Withdrawal.Ledgers.EntryLedger.acceptWhere,
        List.map_map]
      congr 1 <;> refine List.map_congr_left fun e he => ?_
      · simp only [Function.comp]; split_ifs <;> rfl
      · have hne : status S e.content e.doc ≠ .absent := by
          rw [Ne, Withdrawal.Ledgers.EntryLedger.status_eq_absent_iff, not_not]
          exact ⟨e.accepted, he⟩
        by_cases h : e.content = p ∧ e.doc = d
        · obtain ⟨rfl, rfl⟩ := h; simp [hne]
        · have : lab e.content e.doc ≠ lab p d := fun h' => h (hlab h')
          simp [h, this]

theorem existence_translation (A : Atoms) {lab : Fin 2 × Bool → D → ℕ} (hlab : Function.Injective2 lab) :
    let form : Fin 2 × Bool → Report := fun c => ⟨0, c.1, pres, c.2⟩
    let pol : Fin 2 × Bool → Policy := fun c => τ .accept c.2
    HObs (fun (S : State (Fin 2 × Bool) D) W => AdmissibleA A (coupled [] []) W ∧
          W ∈ fam (fun c => {W | W.ex (c.1 + 1) = c.2}) S)
        (AdmissibleA A) id id (ledgerInput (coupled [] []) form pol lab) ∧
      HStrong act editInput (splitEdits pol lab) (ledgerInput (coupled [] []) form pol lab) := by
  refine ledgerInput_translation hlab fun W hW ⟨k, v⟩ => ?_
  obtain ⟨h0, h1⟩ := coupled_of_admissible hW
  fin_cases k
  · exact split_source_faithful h0 .accept v
  · exact split_source_faithful h1 .accept v

end Ledger

theorem no_withdraw_document_on_input (A : Atoms) :
    ¬ ∃ F : InputA → ℕ → Set World, ∀ (I : InputA) (doc : ℕ → ℕ) (d : ℕ),
      F I d = {W | AdmissibleA A (deleteSources (doc · = d) I) W} := by
  rintro ⟨F, hF⟩
  let J : InputA := ⟨1, [[some 1]], [], [], [], []⟩
  let r (s a : ℕ) : Report × Policy := (⟨s, 0, a, true⟩, .strict)
  have h : {W | AdmissibleA A (withReports J [r 3 0]) W} = {W | AdmissibleA A (withReports J [r 2 1, r 3 0]) W} :=
    (hF (withReports J [r 1 0, r 2 1, r 3 0]) (fun s => if s = 3 then 1 else 0) 0).symm.trans
      (hF (withReports J [r 1 0, r 2 1, r 3 0]) (fun s => if s = 1 then 0 else 1) 0)
  let W : World := ⟨fun d => if d = 0 then some 1 else none, fun _ => true, fun a _ => a == 0⟩
  have hJ : AdmissibleA A (withReports J []) W := by
    refine ⟨fun d => ?_, fun _ _ _ _ => rfl, by simp [withReports, J], by simp [withReports]⟩
    by_cases hd : d = 0 <;> simp [withReports, J, InputA.candOf, W, hd]
  have h1 := h.subset ((withReports_admissible (by simp)).2 ⟨hJ, by simp [r, reportHolds, W]⟩)
  have h2 := ((withReports_admissible (by simp [r])).1 h1).2 (r 2 1) (by simp)
  simp [r, reportHolds, W] at h2

end Cascade.Reference.Designation
