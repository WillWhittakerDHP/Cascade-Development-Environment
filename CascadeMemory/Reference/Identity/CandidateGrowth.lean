import CascadeMemory.Reference.BearerRenaming.Input
import Cascade.Alternatives
import Cascade.Reference.Supplier

/-!
# Whether a verdict survives listing more candidates

A verdict survives every addition of bearers to the candidate lists iff it survives one: to every list, the bearers
`0, …, m + n - 1`, where `n` is the number of descriptions and the structural facts, constraints, laws and question
treat all bearers from `m` on alike (`survives_growth_iff`).  The growth is by bearers only: the organization is
fixed, and no description gains the possibility of denoting nothing.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.CandidateGrowth
open BearerRenaming Alternatives

/-- `I` with the bearers `T d` added to the candidates of each declared description `d`. -/
def grow (I : InputA) (T : ℕ → List ℕ) : InputA :=
  { I with cands := (List.range I.nDesc).map fun d => I.candOf d ++ (T d).map some }

/-- The supplier, the constraints and laws of `I` and the question do not tell bearers from `m` on apart: a renaming
that fixes those below `m` changes none of them.  The candidate lists are not restricted. -/
def AlikeFrom (m : ℕ) (A : Atoms) (I : InputA) (q : Question) : Prop :=
  ∀ σ : Equiv.Perm ℕ, (∀ b < m, σ b = b) → Atoms.ren σ A = A ∧ I.constraints.map (Fml.ren σ) = I.constraints ∧
    I.laws.map (Law.ren σ) = I.laws ∧ Question.ren σ q = q

variable {A : Atoms} {I : InputA} {q : Question} {m : ℕ}

theorem candOf_grow (T : ℕ → List ℕ) (d : ℕ) :
    (grow I T).candOf d = if d < I.nDesc then I.candOf d ++ (T d).map some else [none] := by
  by_cases h : d < I.nDesc <;> simp [grow, InputA.candOf, h]

theorem exists_perm_lt (m : ℕ) (l : List ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ b < m, σ b = b) ∧ ∀ b ∈ l, σ b < m + l.length := by
  induction l with
  | nil => exact ⟨.refl _, by simp⟩
  | cons b l ih =>
    obtain ⟨σ, h, hl⟩ := ih
    by_cases hb : σ b < m + l.length
    · exact ⟨σ, h, by simpa using ⟨by omega, fun c hc => by have := hl c hc; omega⟩⟩
    · have key {c : ℕ} (hc : c < m + l.length) : Equiv.swap (σ b) (m + l.length) c = c :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      refine ⟨σ.trans (Equiv.swap (σ b) (m + l.length)), fun c hc => ?_, ?_⟩
      · simp [h c hc, key (show c < m + l.length by omega)]
      · simpa using fun c hc => by rw [key (hl c hc)]; have := hl c hc; omega

theorem possible_grow {T : ℕ → List ℕ} {a : Ans} (h : PossibleAnsA A I q a) : PossibleAnsA A (grow I T) q a := by
  obtain ⟨W, hW, ha⟩ := h
  refine ⟨W, ⟨fun d => ?_, hW.exist, hW.cons, hW.rep⟩, ha⟩
  have := hW.dom d
  rw [candOf_grow]
  split_ifs with hd
  · exact List.mem_append_left _ this
  · simpa [InputA.candOf, hd] using this

theorem possible_pool (hm : AlikeFrom m A I q) {T : ℕ → List ℕ} {a : Ans} (h : PossibleAnsA A (grow I T) q a) :
    PossibleAnsA A (grow I fun _ => List.range (m + I.nDesc)) q a := by
  obtain ⟨W, hW, ha⟩ := h
  obtain ⟨σ, hσ, hl⟩ := exists_perm_lt m ((List.range I.nDesc).map fun d => (W.ref d).getD 0)
  obtain ⟨hA, hc, hL, hq⟩ := hm σ hσ
  have hW' := (admissibleA_ren σ A _ W).2 hW
  have ha' := (answerOfA_ren σ A (grow I T) q W).trans ha
  obtain ⟨c, e⟩ : ∃ c, InputA.ren σ (grow I T) = { I with cands := c } :=
    ⟨_, by simp only [InputA.ren, grow, hc, hL]; rfl⟩
  rw [hA, e] at hW' ha'
  rw [hq] at ha'
  refine ⟨World.ren σ W, ⟨fun d => ?_, hW'.exist, hW'.cons, hW'.rep⟩, ha'⟩
  have := hW.dom d
  rw [candOf_grow] at this ⊢
  split_ifs at this ⊢ with hd
  · cases hr : W.ref d with
    | none => simpa [World.ren, hr] using this
    | some b =>
      have := hl b (List.mem_map.2 ⟨d, by simpa using hd, by simp [hr]⟩)
      simp only [List.length_map, List.length_range] at this
      simp [World.ren, hr, this]
  · simpa [World.ren] using this

theorem survives_growth_iff (hm : AlikeFrom m A I q) :
    (∀ T, semanticAnswerA A (grow I T) q = semanticAnswerA A I q) ↔
      semanticAnswerA A (grow I fun _ => List.range (m + I.nDesc)) q = semanticAnswerA A I q := by
  have key (J : InputA) : semanticAnswerA A J q = semanticAnswerA A I q ↔
      ∀ a, PossibleAnsA A J q a ↔ PossibleAnsA A I q a := by
    simp only [← possSemA_has]
    refine ⟨fun h a => ?_, fun h => congrArg Verdict.ofPoss ?_⟩
    · rw [← toPoss_ofPoss (possSemA A J q), ← toPoss_ofPoss (possSemA A I q)]
      exact iff_of_eq (congrArg (fun v => (toPoss v).has a = true) h)
    · have h1 := h .yes
      have h2 := h .no
      have h3 := h .inapplicable
      simp only [Poss.has, ← Bool.eq_iff_iff] at h1 h2 h3
      cases hJ : possSemA A J q; cases hI : possSemA A I q; simp_all
  exact ⟨fun h => h _, fun h T => (key _).2 fun a =>
    ⟨fun ha => ((key _).1 h a).1 (possible_pool hm ha), possible_grow⟩⟩

end Cascade.Reference.Identity.CandidateGrowth
