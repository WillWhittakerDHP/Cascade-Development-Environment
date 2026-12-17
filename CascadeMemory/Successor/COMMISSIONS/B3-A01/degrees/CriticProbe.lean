-- Independent critic probe for COMMISSIONS/B3-A01/degrees (first draft, commit 935a024). Kept as evidence; see CRITIC.md.
import Cascade.Reference
import Cascade.Reference.Varying
import Cascade.Reference.Consequences
import Cascade.Assembly
import COMMISSIONS.«B3-A01».degrees.Attribution
import COMMISSIONS.«B3-A01».degrees.StateOperations
import Cascade.Examples.Inference

open CascadeResearch.Degrees (twin)
open CascadeResearch.StateOps (mirrors)


open Cascade Cascade.Reference

namespace CriticProbe

-- (P1) law reading is evidence reading under a restricted transition relation: the "kind" is absorbable into step.
def post {X} (step : X → Set X) (Γ : Set X) : Set X := {y | ∃ x ∈ Γ, y ∈ step x}
theorem law_is_evidence_under_restricted_step {X} (step : X → Set X) (L Γ : Set X) :
    post step Γ ∩ L = post (fun x => step x ∩ L) Γ := by
  ext y; constructor
  · rintro ⟨⟨x, hx, hy⟩, hL⟩; exact ⟨x, hx, hy, hL⟩
  · rintro ⟨x, hx, hy, hL⟩; exact ⟨⟨x, hx, hy⟩, hL⟩

-- (P2) Organization varies within ONE admissible family of situations (Varying semantics),
-- and is constrained jointly with attributes by a constraint mentioning an atom.
def A0 : Atoms := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩
def A1 : Atoms := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun b Y ℓ => b = 0 ∧ Y = 7 ∧ ℓ = 1⟩
-- constraint: d0 reaches whole 7 within 1 step  iff  attribute 3 of d0 is true
def I : InputA := ⟨1, [[some 0]], [], [], [.or (.and (.reaches (.d 0) 7 1) (.attrIs 3 (.d 0) true))
   (.and (.not (.reaches (.d 0) 7 1)) (.attrIs 3 (.d 0) false))], []⟩
def q : Question := ⟨.tt, .reaches (.d 0) 7 1⟩

theorem adm1 : AdmissibleA A1 I (Cascade.Examples.Inference.wV true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; by_cases h : d = 0 <;> simp [Cascade.Examples.Inference.wV, InputA.candOf, I, h]
  · intro d b _ _; rfl
  · intro c hc; simp [I] at hc; subst hc; simp only [fsemA]; left; simp [Cascade.Examples.Inference.wV, A1, Tm.eval]
  · intro r hr; simp [I] at hr
theorem adm0 : AdmissibleA A0 I (Cascade.Examples.Inference.wV false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; by_cases h : d = 0 <;> simp [Cascade.Examples.Inference.wV, InputA.candOf, I, h]
  · intro d b _ _; rfl
  · intro c hc; simp [I] at hc; subst hc; simp only [fsemA]; right; simp [Cascade.Examples.Inference.wV, A0, Tm.eval]
  · intro r hr; simp [I] at hr
-- Both answers possible over the family {A0, A1}: organization open within one admissible family.
theorem org_open : PossibleAnsOver {A0, A1} I q .yes ∧ PossibleAnsOver {A0, A1} I q .no := by
  refine ⟨⟨A1, by simp, Cascade.Examples.Inference.wV true, adm1, ?_⟩, ⟨A0, by simp, Cascade.Examples.Inference.wV false, adm0, ?_⟩⟩
  · simp [answerOfA, q, fsemA, Cascade.Examples.Inference.wV, A1, Tm.eval]
  · simp [answerOfA, q, fsemA, Cascade.Examples.Inference.wV, A0, Tm.eval]
-- ... and the "observation of organization" (attr 3 reported) settles it: excluding the (A1, false) pairing.
theorem coupled : ¬ AdmissibleA A1 I (Cascade.Examples.Inference.wV false) := by
  intro h; have := h.cons _ (List.mem_singleton_self _); simp only [fsemA] at this; simp [Cascade.Examples.Inference.wV, A1, Tm.eval, I] at this

-- (P3) The coref separation at the verdict level for an actual input.
def J : InputA := ⟨2, [[some 0], [some 0, some 1]], [], [], [], []⟩
def qc : Question := ⟨.tt, .coref (.d 0) (.d 1)⟩
theorem admT (s : Nat) (hs : s < 2) : AdmissibleA A0 J (twin s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    by_cases h0 : d = 0
    · subst h0; simp [twin, InputA.candOf, J]
    by_cases h1 : d = 1
    · subst h1; rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [twin, InputA.candOf, J]
    · have : ¬ d < 2 := by omega
      simp [twin, InputA.candOf, J, h0, h1, this]
  · intro d b _ h
    simp only [twin] at h
    split_ifs at h with h0 h1
    · cases h; rfl
    · cases h; simp [twin, hs]
  · intro c hc; simp [J] at hc
  · intro r hr; simp [J] at hr
theorem coref_open : PossibleAnsA A0 J qc .yes ∧ PossibleAnsA A0 J qc .no := by
  refine ⟨⟨twin 0, admT 0 (by decide), ?_⟩, ⟨twin 1, admT 1 (by decide), ?_⟩⟩
  · simp [answerOfA, qc, fsemA, twin, Tm.eval]
  · simp [answerOfA, qc, fsemA, twin, Tm.eval]

-- (P4) the law reading is not vacuously "determined yes": nonempty.
theorem law_nonempty : (true, true) ∈ post (fun (_ : Bool × Bool) => Set.univ) (Set.univ ∩ mirrors) ∩ mirrors :=
  ⟨⟨(true,true), ⟨trivial, rfl⟩, trivial⟩, rfl⟩

end CriticProbe
