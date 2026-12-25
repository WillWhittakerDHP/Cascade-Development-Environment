import CascadeMemory.Reference.Identity.BearerCount
import CascadeMemory.Reference.Placement.ConservativeClause

/-!
# Counting existing bearers over the admissible interpretations

Whatever possible answer is asked for, the possible finite numbers of existing bearers are all those from some `k` on
(`card_existing_iff`).  In an admissible interpretation with finitely many existing bearers, at most as many are
referred to as exist (`card_referred_le`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.BearerCount

/-- `n` is the number of existing bearers in some admissible interpretation that gives `q` the answer `a`. -/
def PossibleExisting (A : Atoms) (I : InputA) (q : Question) (a : Ans) (n : ℕ) : Prop :=
  ∃ W, AdmissibleA A I W ∧ answerOfA A I q W = a ∧ {b | W.ex b = true}.Finite ∧ {b | W.ex b = true}.ncard = n

theorem card_existing_iff {A : Atoms} {I : InputA} {q : Question} {a : Ans} (h : PossibleAnsA A I q a) :
    ∃ k, ∀ n, PossibleExisting A I q a n ↔ k ≤ n := by
  classical
  have up n (hn : PossibleExisting A I q a n) : PossibleExisting A I q a (n + 1) := by
    obtain ⟨W, hW, ha, hf, rfl⟩ := hn
    obtain ⟨b, hb⟩ := (hf.union (Placement.tested I q).finite_toSet).exists_notMem
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hb
    obtain ⟨h1, h2⟩ := Placement.admissibleA_setEx (q := q) (ex := fun c => W.ex c || decide (c = b))
      (fun d c hc => by simp [Placement.EffectivePlacement.ref_ex hW.dom hW.exist hc])
      (fun c hc => by
        have : c ≠ b := fun e => hb.2 (e ▸ hc)
        simp [this]) hW
    have e : {c | (W.ex c || decide (c = b)) = true} = insert b {c | W.ex c = true} := by
      ext c; simp [or_comm]
    refine ⟨_, h1, h2.trans ha, ?_, ?_⟩
    · exact e ▸ hf.insert b
    · exact (congrArg Set.ncard e).trans (Set.ncard_insert_of_notMem hb.1 hf)
  have ne : ∃ n, PossibleExisting A I q a n := by
    obtain ⟨W, hW, ha⟩ := h
    obtain ⟨h1, h2⟩ := Placement.admissibleA_setEx (q := q)
      (ex := fun c => W.ex c && decide (c ∈ I.candBearers ++ Placement.tested I q))
      (fun d c hc => by simp [Placement.EffectivePlacement.ref_ex hW.dom hW.exist hc, hW.ref_mem_candBearers hc])
      (fun c hc => by simp [hc]) hW
    exact ⟨_, _, h1, h2.trans ha, (I.candBearers ++ Placement.tested I q).finite_toSet.subset fun c hc => by
      simp only [Set.mem_setOf_eq, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2, rfl⟩
  exact ⟨Nat.find ne, fun n => ⟨fun hn => Nat.find_min' ne hn,
    fun hn => Nat.le_induction (Nat.find_spec ne) (fun m _ => up m) n hn⟩⟩

theorem card_referred_le {A : Atoms} {I : InputA} {W : World} (hW : AdmissibleA A I W)
    (hf : {b | W.ex b = true}.Finite) :
    {b | ∃ d, W.ref d = some b}.ncard ≤ {b | W.ex b = true}.ncard :=
  Set.ncard_le_ncard (fun _ ⟨_, hd⟩ => Placement.EffectivePlacement.ref_ex hW.dom hW.exist hd) hf

end Cascade.Reference.Identity.BearerCount
