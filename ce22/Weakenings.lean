import ce22.RunSound
import Inquiry

/-!
# CE-22: hypotheses that downstream soundness theorems carry but do not need

Because `Cascade.Reference.run_sound` has *no* hypothesis (validation is internal to `run`), and
because the solving stage is sound from acyclicity alone (`CE22.runPolar_sound`), several users
carry obligations that their soundness conclusions do not need.
-/

namespace CE22
open Cascade Cascade.Reference

/-- `Cascade.Alternatives.runF_sound` without its hypothesis
`∀ O ∈ Os, (withOrg I O).checkWF = true ∧ (withOrg I O).checkQ q = true`.
The proof is the release proof with that hypothesis deleted. -/
theorem runF_sound_noWF (I : Input) (Os : List Org) (k : Nat) (q : Question) (budget : Option Nat)
    (hk : (Alternatives.blobsIn I q).all (· < k) = true)
    (hn : Os.all (fun O => decide (k ≤ O.n)) = true) {v : Verdict}
    (hv : Alternatives.runF I Os k q budget = .verdict v) :
    v = Alternatives.semanticAnswerF I Os q := by
  rw [Alternatives.runF, hk, hn] at hv
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hv
  have hall := Alternatives.combine_verdict_all hv
  have hrun : Os.map (fun O => Reference.run (Alternatives.withOrg I O) (.polar q) budget) =
      (Os.map (fun O => semanticAnswer (Alternatives.withOrg I O) q)).map Outcome.verdict := by
    rw [List.map_map]
    apply List.map_congr_left
    intro O hO
    obtain ⟨w, hw⟩ := hall _ (List.mem_map_of_mem hO)
    rw [hw, Reference.run_sound _ q budget w hw]
    rfl
  rw [hrun, Alternatives.combine_verdicts, Alternatives.foldr_semantic] at hv
  exact (Outcome.verdict.inj hv).symm

/-- The soundness half of `Inquiry.polarSolver_sound`, from acyclicity alone (the release states it
under `checkWF` and `checkQ`, which it needs only to pass through `Inquiry.run_eq_runPolar`). -/
theorem polarSolver_sound_acyclic (I : Input) (q : Question) (b : Option Nat)
    (hc : I.org.H.acyclicCheck = true) {v : Verdict}
    (h : (Reference.runPolar I q b).1 = .verdict v) : v = semanticAnswer I q :=
  runPolar_sound I q hc b v h

/-- `Inquiry.local_eq_semanticAnswer` with `I.checkWF = true` weakened to acyclicity.
The proof is the release proof, with the detour through `Inquiry.run_eq_runPolar` and
`Reference.run_sound` replaced by `CE22.runPolar_sound`. -/
theorem local_eq_semanticAnswer_acyclic (I : Input) (q : Question) (P : GV → Bool) (b : Option Nat)
    (hc : I.org.H.acyclicCheck = true) {v : Verdict}
    (h : Inquiry.localVerdict I q P b = some (.verdict v)) : v = semanticAnswer I q := by
  have hg := fun v' (e : (Reference.runPolar I Inquiry.guardQ b).1 = .verdict v') =>
    runPolar_sound I Inquiry.guardQ hc b v' e
  unfold Inquiry.localVerdict at h
  by_cases hs : Inquiry.sepOK I q P = true
  · rw [if_pos hs] at h
    generalize e : (Reference.runPolar I Inquiry.guardQ b).1 = g at h
    cases g with
    | verdict v0 =>
      simp only at h
      by_cases hv0 : v0 = .noAdmissible
      · rw [if_pos hv0] at h
        cases h
        have hn := (Inquiry.guard_noAdmissible_iff I).mp ((hg v0 e).symm.trans hv0)
        exact ((semanticAnswer_noAdmissible_iff I q).mpr hn).symm
      · rw [if_neg hv0] at h
        have hne : ∃ W, Admissible I W := by
          by_contra hn
          exact hv0 ((hg v0 e).trans ((Inquiry.guard_noAdmissible_iff I).mpr hn))
        generalize er : Inquiry.localRun I q P b = r at h
        cases r with
        | done F S ops mx =>
          simp only [Option.some.injEq, Outcome.verdict.injEq] at h
          subst h
          rw [semanticAnswer]
          congr 1
          have key := fun a =>
            (Inquiry.local_poss_iff I q P hc hs hne er a).trans (possSem_has I q a).symm
          have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
          simp only [Poss.has] at k1 k2 k3
          cases h' : Reference.possOf F S; cases h'' : possSem I q
          simp_all
        | exhausted i ops => simp at h
    | unsupported r => simp at h
    | exhausted k i => simp at h
  · rw [if_neg hs] at h; cases h

end CE22
