import CascadeMemory.Correspondence.Harel.CompletionOrganization
import CascadeMemory.Form.Pres.BoundedProfiles
import CascadeMemory.Reference.Supplier.ConstrainedIntervals

/-!
# Reference questions about the completions of a presentation

Each completion of a presentation supplies the structural relations (`Cascade.Form.Pres.completionAtoms`), and there is
no bound on its leaves.  A reference question about one completion is a question about a finite table
(`possibleAnsA_completionTable`), and about all of them a question about the tables of the completions of one bounded
size (`possibleAnsOver_completions_iff`), which is a finite search with computed tests.  The tables are in the
vocabulary of the evaluator of supplied tables (`completionTable_inVocabulary`).

When containment is sound and the known connections are resolved, two completions suffice for the answers whose
condition reads routes with one polarity (`possibleAnsOver_completions_ends`): the top if constraints and condition read
routes only positively, the bottom if only negatively.  So if the body reads routes only positively, and the
presupposition and the constraints do not read them, yes is possible iff it is at the top, no iff it is at the bottom,
and inapplicable iff it is at either.
-/

set_option autoImplicit false

namespace Cascade.Reference
open Language Language.Referential
open _root_.Form (Pres Comp)
open Cascade.Form.Pres (completionAtoms finComp exists_finComp)
open _root_.Form.LeafClaim (Claim PF Env holds_reach_names)
open Cascade.Form.LeafClaim.SmallCompletions (BoolOneSided size exists_small_completion)

variable {A U : Atoms} {I : InputA} {q : Cascade.Question} {a : Ans} {P : Pres} {G : Comp}

/-- The suppliers of the completions of a presentation. -/
def completions (P : Pres) : Set Atoms := completionAtoms P '' {G | P.Completes G}

theorem possibleAnsOver_completions_ends (hs : P.struct = true) (hr : P.resolved = true) :
    let conds := (translateQ I.laws q).condOf a :: I.constraints.map (translate I.laws)
    ((∀ φ ∈ conds, ∀ Y ℓ, .reaches Y ℓ ∉ φ.occ false) →
      (PossibleAnsOver (completions P) I q a ↔ PossibleAnsA (completionAtoms P P.top) I q a)) ∧
    ((∀ φ ∈ conds, ∀ Y ℓ, .reaches Y ℓ ∉ φ.occ true) →
      (PossibleAnsOver (completions P) I q a ↔ PossibleAnsA (completionAtoms P P.bot) I q a)) := by
  have hb := P.bot_completes hr
  have ht := P.nonempty_iff.1 ⟨_, hb⟩
  refine ⟨fun h => ⟨?_, fun h => ⟨_, ⟨_, P.top_completes ht.1 ht.2, rfl⟩, h⟩⟩,
    fun h => ⟨?_, fun h => ⟨_, ⟨_, hb, rfl⟩, h⟩⟩⟩
  all_goals
    rintro ⟨_, ⟨G, hG, rfl⟩, hA⟩
    refine PossibleAnsA.of_occ (fun φ hφ k => ?_) hA
    rcases k with X | X | ⟨X, c⟩ | ⟨Y, ℓ⟩
    iterate 3 exact ⟨fun _ _ => id, fun _ _ => id⟩
  · exact ⟨fun _ _ => P.ans_top hG, fun hr => absurd hr (h φ hφ Y ℓ)⟩
  · exact ⟨fun hr => absurd hr (h φ hφ Y ℓ), fun _ _ => Language.Completions.ans_of_ans_bot_struct hs hG⟩

/-- What a completion says at the keys that a question reads and the bearers it can be about. -/
def completionTable (P : Pres) (G : Comp) (I : InputA) (q : Cascade.Question) : AtomTable :=
  ⟨((relevantKeys I q).map Key.whole).sum + 1, (relevantKeys I q ×ˢ I.candBearers).filter fun e => match e.1 with
    | .constituent X | .member X => decide (X ∈ P.ups e.2)
    | .inComponent _ _ => false
    | .reaches Y ℓ => P.ansB G [e.2] [Y] ℓ⟩

theorem completionTable_inVocabulary : (completionTable P G I q).InVocabulary := fun _ he =>
  Nat.lt_succ_of_le (List.le_sum_of_mem
    (List.mem_map_of_mem (List.pair_mem_product.1 (List.mem_filter.1 he).1).1))

theorem possibleAnsA_completionTable (hG : P.Completes G) :
    PossibleAnsA (completionTable P G I q).toAtoms I q a ↔ PossibleAnsA (completionAtoms P G) I q a := by
  refine possibleAnsA_congr (fun k hk b hb => ?_) a
  simp only [completionTable, AtomTable.toAtoms, Atoms.holds_ofHolds, List.mem_filter]
  cases k <;> simp [Atoms.holds, completionAtoms, P.ansB_iff hG, hk, hb]

/-- Enough leaves, names included, for the routes that a question reads. -/
def referenceBound (P : Pres) (I : InputA) (q : Cascade.Question) : ℕ :=
  P.refs.sum + 1 + (((relevantKeys I q ×ˢ I.candBearers).map fun e => match e.1 with
    | .reaches _ ℓ => ℓ + 3
    | _ => 2).sum + 1 + P.refs.length + 2 * P.known.length)

theorem possibleAnsOver_completions_iff : PossibleAnsOver (completions P) I q a ↔
    ∃ o e, P.completesB (finComp (referenceBound P I q) o e) = true ∧
      PossibleAnsA (completionTable P (finComp (referenceBound P I q) o e) I q).toAtoms I q a := by
  constructor
  · rintro ⟨_, ⟨G, hG, rfl⟩, h⟩
    have claim (Q : List (Key × ℕ)) : ∃ φ : Claim, BoolOneSided 1 φ ∧
        size φ ≤ (Q.map fun e => match e.1 with | .reaches _ ℓ => ℓ + 3 | _ => 2).sum + 1 ∧
        ∀ G', Claim.holds P G' Env.empty φ ↔
          ∀ e ∈ Q, (completionAtoms P G').holds e.1 e.2 ↔ (completionAtoms P G).holds e.1 e.2 := by
      induction Q with
      | nil => exact ⟨.tt, trivial, by simp [size], fun _ => by simp [Claim.holds, PF.holds]⟩
      | cons e Q ih =>
        obtain ⟨φ, h1, h2, h3⟩ := ih
        obtain ⟨k, b⟩ := e
        rcases k with X | X | ⟨X, c⟩ | ⟨Y, ℓ⟩
        iterate 3 exact ⟨φ, h1, by simp only [List.map_cons, List.sum_cons]; omega, fun G' => by
          simpa [Atoms.holds, completionAtoms] using h3 G'⟩
        have hr (G') : Claim.holds P G' Env.empty (.reach (.names [b]) (.names [Y]) ℓ) ↔ P.Ans G' [b] [Y] ℓ :=
          holds_reach_names ..
        by_cases hA : P.Ans G [b] [Y] ℓ
        · refine ⟨.and (.reach (.names [b]) (.names [Y]) ℓ) φ, ⟨trivial, h1⟩, ?_, fun G' => ?_⟩
          · simp only [size, List.map_cons, List.sum_cons]; omega
          · rw [List.forall_mem_cons, ← h3 G']
            exact and_congr ((hr G').trans (by simp [Atoms.holds, completionAtoms, hA])) .rfl
        · refine ⟨.and (.not (.reach (.names [b]) (.names [Y]) ℓ)) φ, ⟨trivial, h1⟩, ?_, fun G' => ?_⟩
          · simp only [size, List.map_cons, List.sum_cons]; omega
          · rw [List.forall_mem_cons, ← h3 G']
            exact and_congr ((not_congr (hr G')).trans (by simp [Atoms.holds, completionAtoms, hA])) .rfl
    obtain ⟨φ, h1, h2, h3⟩ := claim (relevantKeys I q ×ˢ I.candBearers)
    obtain ⟨G', hG', hl, h'⟩ := exists_small_completion hG h1
    obtain ⟨o, e, hc, hd⟩ := exists_finComp hG' (N := referenceBound P I q) (by unfold referenceBound; omega)
    refine ⟨o, e, (P.completesB_iff _).2 hc, (possibleAnsA_completionTable hc).2 ((possibleAnsA_congr ?_ a).1 h)⟩
    intro k hk b hb
    rw [← (h3 G').1 (h'.2 ((h3 G).2 fun _ _ => .rfl)) (k, b) (List.pair_mem_product.2 ⟨hk, hb⟩)]
    cases k <;> simp [Atoms.holds, completionAtoms, _root_.Form.Pres.ans_iff_dist, hd]
  · rintro ⟨o, e, hc, h⟩
    have hc := (P.completesB_iff _).1 hc
    exact ⟨_, ⟨_, hc, rfl⟩, (possibleAnsA_completionTable hc).1 h⟩

end Cascade.Reference
