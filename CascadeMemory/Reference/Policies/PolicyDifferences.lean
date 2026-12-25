import Cascade.Examples.Supplied
import CascadeMemory.Reference.Policies.ReportPolicies
import Mathlib.Tactic.TFAE

/-!
# When two report policies differ

The families under `ifDenotes` and `strict`, for one source, differ iff some interpretation admitted under
`ifDenotes` lets a description the source reports on denote nothing (`ifDenotes_strict_tfae`); `record` and `ifDenotes`
differ iff some interpretation admitted under `record` lets such a description denote a bearer without the claimed value
(`record_ifDenotes_tfae`).  In both cases they differ iff some question has different possible answers.  A constraint
can make two policies coincide though *nothing* is a candidate (`ifDenotes_eq_strict_of_forced`).  All three policies
can differ although no reported description has both a bearer and nothing as candidates (`three_policies_differ`).
A policy governs all reports of its source: with two reports of one source no list of policies requires the second and
not the first, and with two source labels one does (`no_policy_splits_source`).
Conflicting reports that are not merely recorded force distinct bearers when nothing is on neither candidate list
(`conflict_distinct_bearers`); nothing on one list is enough for that to fail (`conflict_one_bearer`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Policies

variable {A : Atoms} {I : InputA} {s : ℕ}

theorem policies_tfae {p p' : Policy} (hle : Policy.rank p ≤ Policy.rank p') (Q : Report → Question)
    (hQ : ∀ W r, reportHolds W r p → (answerOfA A I (Q r) W = .no ↔ ¬ reportHolds W r p')) :
    [∀ W, AdmissibleA A (setPol I s p) W ↔ AdmissibleA A (setPol I s p') W,
      ∀ q a, PossibleAnsA A (setPol I s p) q a ↔ PossibleAnsA A (setPol I s p') q a,
      ∀ r ∈ I.reports, r.source = s → ¬ PossibleAnsA A (setPol I s p) (Q r) .no].TFAE := by
  have holds {p W} (h : AdmissibleA A (setPol I s p) W) {r} (hr : r ∈ I.reports) (hs : r.source = s) :
      reportHolds W r p := by simpa [policyOf_setPol, hs] using h.rep r hr
  tfae_have 1 → 2 := fun h q a => exists_congr fun W => and_congr_left fun _ => h W
  tfae_have 2 → 3 := fun h r hr hs hno => by
    obtain ⟨W, hW, ha⟩ := (h _ _).1 hno
    exact (hQ W r (reportHolds_mono hle (holds hW hr hs))).1 ha (holds hW hr hs)
  tfae_have 3 → 1 := fun h W => by
    refine ⟨fun hW => ⟨hW.dom, hW.exist, hW.cons, fun r hr => ?_⟩, admissible_setPol_mono hle⟩
    rw [policyOf_setPol]
    split_ifs with hs
    · by_contra hn
      exact h r hr hs ⟨W, hW, (hQ W r (holds hW hr hs)).2 hn⟩
    · simpa [policyOf_setPol, hs] using hW.rep r hr
  tfae_finish

theorem ifDenotes_strict_tfae :
    [∀ W, AdmissibleA A (setPol I s .ifDenotes) W ↔ AdmissibleA A (setPol I s .strict) W,
      ∀ q a, PossibleAnsA A (setPol I s .ifDenotes) q a ↔ PossibleAnsA A (setPol I s .strict) q a,
      ∀ r ∈ I.reports, r.source = s →
        ¬ PossibleAnsA A (setPol I s .ifDenotes) ⟨.tt, .denotes (.d r.desc)⟩ .no].TFAE :=
  policies_tfae (by decide) (fun r => ⟨.tt, .denotes (.d r.desc)⟩) fun W r h => by
    cases hd : W.ref r.desc <;> simp_all [answerOfA, fsemA, Tm.eval, reportHolds]

theorem ifDenotes_eq_strict_of_forced (A : Atoms) :
    let I : InputA := ⟨1, [[some 0, none]], [⟨0, 0, 0, true⟩], [], [.denotes (.d 0)], []⟩
    ∀ W, AdmissibleA A (setPol I 0 .ifDenotes) W ↔ AdmissibleA A (setPol I 0 .strict) W := by
  intro I
  refine (ifDenotes_strict_tfae.out 1 3).2 ?_
  rintro r hr - ⟨W, hW, h⟩
  have := hW.cons (.denotes (.d 0)) (by simp [setPol, I])
  simp only [I, List.mem_singleton] at hr
  subst hr
  simp_all [answerOfA, fsemA, Tm.eval]

theorem record_ifDenotes_tfae :
    [∀ W, AdmissibleA A (setPol I s .record) W ↔ AdmissibleA A (setPol I s .ifDenotes) W,
      ∀ q a, PossibleAnsA A (setPol I s .record) q a ↔ PossibleAnsA A (setPol I s .ifDenotes) q a,
      ∀ r ∈ I.reports, r.source = s →
        ¬ PossibleAnsA A (setPol I s .record) ⟨.denotes (.d r.desc), .attrIs r.attr (.d r.desc) r.claim⟩ .no].TFAE :=
  policies_tfae (by decide) (fun r => ⟨.denotes (.d r.desc), .attrIs r.attr (.d r.desc) r.claim⟩) fun W r _ => by
    cases hd : W.ref r.desc <;> simp [answerOfA, fsemA, Tm.eval, reportHolds, hd]

theorem three_policies_differ (A : Atoms) :
    let I : InputA := ⟨2, [[some 0], [none]], [⟨0, 0, 0, true⟩, ⟨0, 1, 0, true⟩], [], [], []⟩
    let q : Question := ⟨.tt, .attrIs 0 (.d 0) true⟩
    semanticAnswerA A (setPol I 0 .record) q = .underdetermined ⟨true, true, false⟩ ∧
      semanticAnswerA A (setPol I 0 .ifDenotes) q = .determined .yes ∧
      semanticAnswerA A (setPol I 0 .strict) q = .noAdmissible := by
  intro I q
  let V (v : Bool) : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => v⟩
  have adm {p v} (hv : ∀ r ∈ I.reports, reportHolds (V v) r p) : AdmissibleA A (setPol I 0 p) (V v) := by
    refine ⟨?_, fun _ _ _ _ => rfl, by simp [setPol, I], fun r hr => ?_⟩
    · rintro (_ | _ | d) <;> simp [setPol, I, InputA.candOf, V]
    · have : r.source = 0 := by simp [setPol, I] at hr; rcases hr with rfl | rfl <;> rfl
      simpa [policyOf_setPol, this] using hv r hr
  have ref {p W} (h : AdmissibleA A (setPol I 0 p) W) : W.ref 0 = some 0 ∧ W.ref 1 = none :=
    ⟨by simpa [setPol, I, InputA.candOf] using h.dom 0, by simpa [setPol, I, InputA.candOf] using h.dom 1⟩
  have ans {J v} : answerOfA A J q (V v) = if v then .yes else .no := by simp [answerOfA, fsemA, Tm.eval, q, V]
  refine ⟨?_, ?_, ?_⟩
  · rw [Examples.Supplied.verdict_of ⟨true, true, false⟩]; · rfl
    rintro (_ | _ | _)
    · exact iff_of_true rfl ⟨V true, adm fun _ _ => trivial, ans⟩
    · exact iff_of_true rfl ⟨V false, adm fun _ _ => trivial, ans⟩
    · exact iff_of_false (by simp [Poss.has]) fun ⟨W, _, h⟩ => by
        simp [answerOfA, fsemA, q] at h; split at h <;> cases h
  · rw [Examples.Supplied.verdict_of ⟨true, false, false⟩]; · rfl
    have h W (hW : AdmissibleA A (setPol I 0 .ifDenotes) W) : answerOfA A (setPol I 0 .ifDenotes) q W = .yes := by
      have := hW.rep ⟨0, 0, 0, true⟩ (by simp [setPol, I])
      simp_all [policyOf_setPol, reportHolds, answerOfA, fsemA, Tm.eval, q, ref hW]
    have hV : AdmissibleA A (setPol I 0 .ifDenotes) (V true) := adm fun r _ _ _ => by simp_all [I, V]; aesop
    intro a
    refine ⟨fun ha => ⟨_, hV, (h _ hV).trans ?_⟩, ?_⟩
    · cases a <;> simp_all [Poss.has]
    · rintro ⟨W, hW, rfl⟩; rw [h W hW]; rfl
  · rw [Examples.Supplied.verdict_of ⟨false, false, false⟩]; · rfl
    refine fun a => iff_of_false (by cases a <;> simp [Poss.has]) fun ⟨W, hW, _⟩ => ?_
    have := hW.rep ⟨0, 1, 0, true⟩ (by simp [setPol, I])
    simp [policyOf_setPol, reportHolds, ref hW] at this

theorem no_policy_splits_source (A : Atoms) :
    let I (π : List (ℕ × Policy)) : InputA := ⟨1, [[some 1]], [⟨0, 0, 0, true⟩, ⟨0, 0, 1, true⟩], π, [], []⟩
    let J : InputA := ⟨1, [[some 1]], [⟨0, 0, 0, true⟩, ⟨1, 0, 1, true⟩], [(1, .strict)], [], []⟩
    (¬ ∃ π, ∀ W, AdmissibleA A (I π) W ↔ AdmissibleA A (I []) W ∧ reportHolds W ⟨0, 0, 1, true⟩ .strict) ∧
      ∀ W, AdmissibleA A J W ↔ AdmissibleA A (I []) W ∧ reportHolds W ⟨0, 0, 1, true⟩ .strict := by
  intro I J
  refine ⟨?_, fun W => ⟨fun h => ⟨⟨h.dom, h.exist, by simp [I], by simp [I, InputA.policyOf, reportHolds]⟩, ?_⟩,
    fun ⟨h, h2⟩ => ⟨h.dom, h.exist, by simp [J], by simpa [J, InputA.policyOf, reportHolds] using h2⟩⟩⟩
  swap; · simpa [J, InputA.policyOf, reportHolds] using h.rep ⟨1, 0, 1, true⟩ (by simp [J])
  rintro ⟨π, h⟩
  let V (v : ℕ → Bool) : World := ⟨fun d => if d = 0 then some 1 else none, fun _ => true, fun a _ => v a⟩
  have dom v π : ∀ d, (V v).ref d ∈ (I π).candOf d := by rintro (_ | d) <;> simp [V, I, InputA.candOf]
  have h1 := ((h (V (· == 1))).2 ⟨⟨dom _ _, fun _ _ _ _ => rfl, by simp [I], by simp [I, InputA.policyOf, reportHolds]⟩,
    by simp [reportHolds, V]⟩).rep ⟨0, 0, 0, true⟩ (by simp [I])
  cases hp : (I π).policyOf 0 <;> simp [hp, reportHolds, V] at h1
  have h2 := ((h (V fun _ => false)).1 ⟨dom _ _, fun _ _ _ _ => rfl, by simp [I],
    by simp [I] at hp ⊢; simp [hp, reportHolds]⟩).2
  simp [reportHolds, V] at h2

theorem conflict_distinct_bearers {W : World} (hW : AdmissibleA A I W) {r t : Report} (hr : r ∈ I.reports)
    (ht : t ∈ I.reports) (hpr : I.policyOf r.source ≠ .record) (hpt : I.policyOf t.source ≠ .record)
    (ha : r.attr = t.attr) (hc : r.claim ≠ t.claim) (hnr : none ∉ I.candOf r.desc) (hnt : none ∉ I.candOf t.desc) :
    ∃ b₁ b₂, W.ref r.desc = some b₁ ∧ W.ref t.desc = some b₂ ∧ b₁ ≠ b₂ := by
  obtain ⟨b₁, h₁⟩ := Option.ne_none_iff_exists'.1 fun h => hnr (h ▸ hW.dom r.desc)
  obtain ⟨b₂, h₂⟩ := Option.ne_none_iff_exists'.1 fun h => hnt (h ▸ hW.dom t.desc)
  exact ⟨b₁, b₂, h₁, h₂, fun e =>
    conflict_forbids_coref hpr hpt (hW.rep r hr) (hW.rep t ht) ha hc ⟨b₁, h₁, e ▸ h₂⟩⟩

theorem conflict_one_bearer (A : Atoms) :
    let I : InputA := ⟨2, [[some 0, none], [some 1]], [⟨0, 0, 0, true⟩, ⟨0, 1, 0, false⟩], [(0, .ifDenotes)], [], []⟩
    ∃ W, AdmissibleA A I W ∧ W.ref 0 = none ∧ W.ref 1 = some 1 := by
  intro I
  refine ⟨⟨fun d => if d = 1 then some 1 else none, fun _ => true, fun _ _ => false⟩,
    ⟨?_, fun _ _ _ _ => rfl, by simp [I], fun r hr => ?_⟩, rfl, rfl⟩
  · rintro (_ | _ | d) <;> simp [I, InputA.candOf]
  · simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [I, InputA.policyOf, reportHolds]

end Cascade.Reference.Policies
