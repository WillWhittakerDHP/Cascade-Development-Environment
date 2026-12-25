import Cascade.Answer.View
import Organization.Atoms

/-!
# Reducing an input before it is compiled

Let the constraints of an input divide into some that read only the descriptions in `S` and the attributes in `T`, and
some that read neither; let every report that is more than recorded lie on one side, its description in `S` exactly when
its attribute is in `T`; and let a question read only `S` and `T`.
Then the question can be put to the part of the input about `S`, provided the part about the other descriptions, an
input of its own, has an admissible interpretation; if it has none, neither has the whole (`semanticAnswer_part`).  The
constraints may be any formulas that do not read which bearers exist, and the reports may bind.  The attributes must be
divided too: where both sides read one attribute, both parts can be admissible and the whole not
(`parts_admissible_not_whole`).

A candidate added to a description that has one already therefore changes no answer to a question that reads neither the
description nor which bearers exist, if no constraint reads these and no report about the description is more than
recorded (`semanticAnswer_addCandidate`).
A formula of the mention fragment reads only the descriptions it mentions and the attributes it tests, so for such
constraints and questions the hypotheses are checked on the formulas (`readsOnly_of_qf`).
-/

set_option autoImplicit false

namespace Cascade.Answer.InputParts

open Cascade Reference

variable {A : Atoms} {I : InputA} {S : ℕ → Bool} {T : Set ℕ} {keep : Fml → Bool} {q : Question}

/-- Of an interpretation, the truth of `φ` reads only the referents of the descriptions in `S` and the attributes in
`T`; it does not read which bearers exist. -/
def ReadsOnly (A : Atoms) (I : InputA) (S T : Set ℕ) (φ : Fml) : Prop :=
  ∀ W W' : World, (∀ d ∈ S, W'.ref d = W.ref d) → (∀ a ∈ T, W'.val a = W.val a) →
    (fsemA A I.nDesc W' I.laws [] φ ↔ fsemA A I.nDesc W I.laws [] φ)

/-- The attributes that a formula tests. -/
def attrs : Fml → List ℕ
  | .not p => attrs p
  | .and p q | .or p q => attrs p ++ attrs q
  | .attrIs a _ _ => [a]
  | _ => []

theorem readsOnly_of_qf (A : Atoms) (I : InputA) {S T : Set ℕ} {φ : Fml} (h : qf φ = true) (hS : ∀ d ∈ men φ, d ∈ S)
    (hT : ∀ a ∈ attrs φ, a ∈ T) : ReadsOnly A I S T φ := by
  intro W W' hr hv
  induction φ with
  | not p ih => simp only [fsemA]; exact not_congr (ih h hS hT)
  | and p q ih1 ih2 | or p q ih1 ih2 =>
    simp only [qf, Bool.and_eq_true] at h
    simp only [men, attrs, List.mem_append] at hS hT
    simp only [fsemA, ih1 h.1 (fun d hd => hS d (.inl hd)) (fun d hd => hT d (.inl hd)),
      ih2 h.2 (fun d hd => hS d (.inr hd)) (fun d hd => hT d (.inr hd))]
  | attrIs a t v => cases t <;> simp_all [fsemA, qf, tmLit, men, tmDesc, Tm.eval, attrs]
  | coref t u => cases t <;> cases u <;> simp_all [fsemA, qf, tmLit, men, tmDesc, Tm.eval]
  | denotes t | refIs t _ | constituent _ t | member _ t | inComponent _ _ t | reaches t _ _ =>
    cases t <;> simp_all [fsemA, qf, tmLit, men, tmDesc, Tm.eval]
  | _ => simp_all [fsemA, qf]

/-- The part of `I` about the descriptions in `S`, with the constraints chosen by `keep`.  The other descriptions stay
declared and refer to nothing. -/
def part (I : InputA) (S : ℕ → Bool) (keep : Fml → Bool) : InputA :=
  { I with
    cands := (List.range I.nDesc).map fun d => if S d then I.cands.getD d [] else [none]
    reports := I.reports.filter (S ·.desc)
    constraints := I.constraints.filter keep }

theorem candOf_part (d : ℕ) : (part I S keep).candOf d = if S d then I.candOf d else [none] := by
  by_cases hd : d < I.nDesc <;> simp [InputA.candOf, part, hd, List.getD_eq_getElem?_getD]

theorem admissible_part {W : World} (hW : AdmissibleA A I W)
    (hc : ∀ c ∈ I.constraints, keep c = true → ReadsOnly A I {d | S d} T c) :
    AdmissibleA A (part I S keep) { W with ref := fun d => if S d then W.ref d else none } := by
  refine ⟨fun d => ?_, fun d b hd h => ?_, fun c h => ?_, fun r h => ?_⟩
  · rw [candOf_part]
    cases h : S d <;> simp [h, hW.dom d]
  · cases hS : S d <;> simp only [hS, Bool.false_eq_true, if_false, if_true] at h
    · cases h
    · exact hW.exist d b hd h
  · obtain ⟨h, hk⟩ := List.mem_filter.1 h
    exact (hc c h hk W ⟨fun d => if S d then W.ref d else none, W.ex, W.val⟩ (fun d hd => if_pos hd)
      fun _ _ => rfl).2 (hW.cons c h)
  · obtain ⟨h, hS⟩ := List.mem_filter.1 h
    have := hW.rep r h
    change reportHolds _ r (I.policyOf r.source)
    cases hp : I.policyOf r.source <;> simp_all [reportHolds]

theorem possible_part_iff (hq : ReadsOnly A I {d | S d} T q.presup ∧ ReadsOnly A I {d | S d} T q.body)
    (hin : ∀ c ∈ I.constraints, keep c = true → ReadsOnly A I {d | S d} T c)
    (hout : ∀ c ∈ I.constraints, keep c = false → ReadsOnly A I {d | S d}ᶜ Tᶜ c)
    (hr : ∀ r ∈ I.reports, I.policyOf r.source ≠ .record → (S r.desc = true ↔ r.attr ∈ T)) (a : Ans) :
    PossibleAnsA A I q a ↔
      PossibleAnsA A (part I S keep) q a ∧ ∃ W, AdmissibleA A (part I (!S ·) (!keep ·)) W := by
  classical
  have ans {W W' : World} (h : ∀ d, S d = true → W'.ref d = W.ref d) (hv : ∀ a ∈ T, W'.val a = W.val a) :
      answerOfA A I q W' = answerOfA A I q W := by
    simp only [answerOfA, hq.1 W W' h hv, hq.2 W W' h hv]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨⟨_, admissible_part hW hin, ans (fun d hd => if_pos hd) fun _ _ => rfl⟩, _,
      admissible_part (T := Tᶜ) hW fun c h hk => by simpa [Set.compl_def] using hout c h (by simpa using hk)⟩
  · rintro ⟨⟨V, hV, rfl⟩, U, hU⟩
    let W : World := ⟨fun d => if S d then V.ref d else U.ref d, fun _ => true,
      fun a => if a ∈ T then V.val a else U.val a⟩
    have hdV (d) (h : S d = true) : W.ref d = V.ref d := if_pos h
    have hdU (d) (h : ¬ S d = true) : W.ref d = U.ref d := if_neg h
    refine ⟨W, ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c h => ?_, fun r h => ?_⟩, ans hdV fun a ha => if_pos ha⟩
    · by_cases h : S d = true
      · simpa [hdV d h, candOf_part, h] using hV.dom d
      · simpa [hdU d h, candOf_part, h] using hU.dom d
    · cases hk : keep c
      · exact (hout c h hk U W hdU fun a ha => if_neg ha).2 (hU.cons c (List.mem_filter.2 ⟨h, by simp [hk]⟩))
      · exact (hin c h hk V W hdV fun a ha => if_pos ha).2 (hV.cons c (List.mem_filter.2 ⟨h, hk⟩))
    · by_cases hp : I.policyOf r.source = .record
      · rw [hp]; trivial
      have key {X : World} (h1 : W.ref r.desc = X.ref r.desc) (h2 : W.val r.attr = X.val r.attr)
          (h : reportHolds X r (I.policyOf r.source)) : reportHolds W r (I.policyOf r.source) := by
        cases hp : I.policyOf r.source <;> simp_all [reportHolds]
      by_cases hS : S r.desc = true
      · exact key (hdV _ hS) (if_pos ((hr r h hp).1 hS)) (hV.rep r (List.mem_filter.2 ⟨h, hS⟩))
      · exact key (hdU _ hS) (if_neg fun e => hS ((hr r h hp).2 e))
          (hU.rep r (List.mem_filter.2 ⟨h, by simpa using hS⟩))

open Classical in
theorem semanticAnswer_part (hq : ReadsOnly A I {d | S d} T q.presup ∧ ReadsOnly A I {d | S d} T q.body)
    (hin : ∀ c ∈ I.constraints, keep c = true → ReadsOnly A I {d | S d} T c)
    (hout : ∀ c ∈ I.constraints, keep c = false → ReadsOnly A I {d | S d}ᶜ Tᶜ c)
    (hr : ∀ r ∈ I.reports, I.policyOf r.source ≠ .record → (S r.desc = true ↔ r.attr ∈ T)) :
    semanticAnswerA A I q = if ∃ W, AdmissibleA A (part I (!S ·) (!keep ·)) W then
      semanticAnswerA A (part I S keep) q else .noAdmissible := by
  simp only [semanticAnswerA, possSemA, possible_part_iff hq hin hout hr]
  split_ifs with h
  · simp only [h, and_true]
  · simp only [h, and_false, decide_false]; rfl

theorem parts_admissible_not_whole (A : Atoms) : ∃ (I : InputA) (S : ℕ → Bool) (keep : Fml → Bool),
    I.reports = [] ∧
    (∀ c ∈ I.constraints, keep c = true → ReadsOnly A I {d | S d} .univ c) ∧
    (∀ c ∈ I.constraints, keep c = false → ReadsOnly A I {d | S d}ᶜ .univ c) ∧
    (∃ W, AdmissibleA A (part I S keep) W) ∧ (∃ W, AdmissibleA A (part I (!S ·) (!keep ·)) W) ∧
    ¬ ∃ W, AdmissibleA A I W := by
  refine ⟨⟨2, [[some 0], [some 0]], [], [], [.attrIs 0 (.d 0) true, .not (.attrIs 0 (.d 1) true)], []⟩,
    (· == 0), (fun c => match c with | .attrIs .. => true | _ => false), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hk
    simp at hc; rcases hc with rfl | rfl
    · exact readsOnly_of_qf _ _ rfl (by simp [men, tmDesc]) (by simp)
    · simp at hk
  · intro c hc hk
    simp at hc; rcases hc with rfl | rfl
    · simp at hk
    · exact readsOnly_of_qf _ _ rfl (by simp [men, tmDesc]) (by simp)
  · refine ⟨⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => true⟩, fun d => ?_, by simp, ?_,
      by simp [part]⟩
    · rw [candOf_part]; by_cases h : d = 0 <;> simp [h, InputA.candOf]
    · simp [part, fsemA, Tm.eval]
  · refine ⟨⟨fun d => if d = 1 then some 0 else none, fun _ => true, fun _ _ => false⟩, fun d => ?_, by simp, ?_,
      by simp [part]⟩
    · rw [candOf_part]; rcases d with _ | _ | d <;> simp [InputA.candOf]
    · simp [part, fsemA, Tm.eval]
  · rintro ⟨W, h⟩
    have h0 := h.dom 0
    have h1 := h.dom 1
    have h2 := h.cons _ (List.mem_cons_self)
    have h3 := h.cons (.not (.attrIs 0 (.d 1) true)) (by simp)
    simp [InputA.candOf] at h0 h1
    simp [fsemA, Tm.eval, h0, h1] at h2 h3
    simp_all

theorem semanticAnswer_addCandidate {d : ℕ} (o : Option ℕ) (hd : I.candOf d ≠ [])
    (hq : ReadsOnly A I {d}ᶜ .univ q.presup ∧ ReadsOnly A I {d}ᶜ .univ q.body)
    (hc : ∀ c ∈ I.constraints, ReadsOnly A I {d}ᶜ .univ c)
    (hr : ∀ r ∈ I.reports, r.desc = d → I.policyOf r.source = .record) :
    semanticAnswerA A (I.addCandidate d o) q = semanticAnswerA A I q := by
  have hS : {x | (x != d) = true} = ({d}ᶜ : Set ℕ) := by ext; simp
  have guard (J : InputA) (hJ : J.candOf d ≠ []) (hr : ∀ r ∈ J.reports, r.desc = d → J.policyOf r.source = .record) :
      ∃ W, AdmissibleA A (part J (fun x => !(x != d)) fun _ => !true) W := by
    obtain ⟨r, hr'⟩ := List.exists_mem_of_ne_nil _ hJ
    refine ⟨⟨fun x => if x = d then r else none, fun _ => true, fun _ _ => true⟩, fun x => ?_, fun _ _ _ _ => rfl,
      by simp [part], fun s hs => ?_⟩
    · rw [candOf_part]
      by_cases h : x = d <;> simp [h, hr']
    · simp only [part, List.mem_filter, Bool.not_eq_true', bne_eq_false_iff_eq] at hs
      change reportHolds _ s (J.policyOf s.source)
      rw [hr s hs.1 hs.2]; trivial
  have hd' : (I.addCandidate d o).candOf d ≠ [] :=
    let ⟨_, h⟩ := List.exists_mem_of_ne_nil _ hd
    List.ne_nil_of_mem (I.candOf_addCandidate_sup d d o _ h)
  have main (J : InputA) (hq : ReadsOnly A J {d}ᶜ .univ q.presup ∧ ReadsOnly A J {d}ᶜ .univ q.body)
      (hc : ∀ c ∈ J.constraints, ReadsOnly A J {d}ᶜ .univ c) (hJ : J.candOf d ≠ [])
      (hr : ∀ r ∈ J.reports, r.desc = d → J.policyOf r.source = .record) :
      semanticAnswerA A J q = semanticAnswerA A (part J (· != d) fun _ => true) q := by
    rw [semanticAnswer_part (S := (· != d)) (T := .univ) (keep := fun _ => true) (hS ▸ hq) (fun c h _ => hS ▸ hc c h)
      (by simp) (fun r h hp => by simpa using fun e => hp (hr r h e)), if_pos (guard J hJ hr)]
  rw [main (I.addCandidate d o) hq hc hd' hr, main I hq hc hd hr]
  congr 1
  simp only [part, InputA.addCandidate, InputA.mk.injEq, and_true, true_and]
  refine List.map_congr_left fun x _ => ?_
  by_cases h : x = d
  · simp [h]
  · simpa [h] using getD_modify_ne I.cands d x (· ++ [o]) (Ne.symm h) []

end Cascade.Answer.InputParts
