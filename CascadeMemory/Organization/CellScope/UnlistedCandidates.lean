import CascadeMemory.Organization.CellScope.ExactMarker
import CascadeMemory.Organization.CellScope.ReachedDescriptions

/-!
# Checking listing stability one unlisted candidate at a time

Listing the unlisted candidates singly does not in general decide listing stability, even with no
constraint, report, law or quantifier.  The body can couple two descriptions (`Counterexamples.coupled`), and
one description can pool several candidates, each of which keeps an answer possible until all are listed
(`Counterexamples.pooled`).  `listingStable_iff_singly` gives sufficient conditions, for questions reaching only
class blobs: every answer possible over `S` is given by an interpretation whose reached referents are
listed, which excludes pooling, and no two reached descriptions have distinct unlisted candidates, which
excludes coupling.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen
open Cascade.Examples.Supplied (world world_admissible)

/-- The verdict is the same over every listing extension that lists at most one more candidate. -/
def SinglyStable (S : Spec) (I : Input) (q : Question) : Prop :=
  ∀ S', Spec.ListingExtension S S' →
    (∃ c, ∀ b ∈ I.toA.candBearers, b ∈ S'.bs → b ∈ S.bs ∨ b = c) →
      semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q

theorem semanticAnswerA_eq_iff {A A' : Atoms} {I : InputA} {q : Question} :
    semanticAnswerA A I q = semanticAnswerA A' I q ↔
      ∀ a, PossibleAnsA A I q a ↔ PossibleAnsA A' I q a := by
  constructor
  · intro h
    have := Function.LeftInverse.injective Verdict.toPoss_ofPoss h
    simp only [possSemA, Poss.mk.injEq, decide_eq_decide] at this
    rintro (_ | _ | _)
    exacts [this.1, this.2.1, this.2.2]
  · intro h
    unfold semanticAnswerA possSemA
    congr 2 <;> exact decide_eq_decide.2 (h _)

theorem listingStable_iff_singly {S : Spec} {I : Input} {q : Question}
    (hk : ∀ p ∈ reached I.toA q, p.1.whole < S.classBlobBound)
    (hpool : ∀ a, PossibleAnsA S.org.atoms I.toA q a → ∃ W, AdmissibleA S.org.atoms I.toA W ∧
      answerOfA S.org.atoms I.toA q W = a ∧ ∀ p ∈ reached I.toA q, ∀ b, W.ref p.2 = some b → b ∈ S.bs)
    (hcouple : ∀ p ∈ reached I.toA q, ∀ p' ∈ reached I.toA q, p.2 ≠ p'.2 → ∀ b b',
      some b ∈ I.toA.candOf p.2 → some b' ∈ I.toA.candOf p'.2 → b ∉ S.bs → b' ∉ S.bs → b = b') :
    ListingStable S I q ↔ SinglyStable S I q := by
  refine ⟨fun h S' hS' _ => h S' hS', fun h S' hS' => ?_⟩
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine semanticAnswerA_eq_iff.2 fun a => ⟨?_, fun ha => ?_⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, ∀ p ∈ reached I.toA q, ∀ b, W.ref p.2 = some b → b ∉ S.bs → b = c := by
      by_cases hex : ∃ p ∈ reached I.toA q, ∃ b, W.ref p.2 = some b ∧ b ∉ S.bs
      · obtain ⟨p, hp, c, hpc, hcS⟩ := hex
        refine ⟨c, fun p' hp' b hb hbS => ?_⟩
        by_cases he : p'.2 = p.2
        · rw [he, hpc] at hb; exact (Option.some.inj hb).symm
        · exact hcouple p' hp' p hp he b c (hb ▸ hW.dom _) (hpc ▸ hW.dom _) hbS hcS
      · exact ⟨0, fun p hp b hb hbS => absurd ⟨p, hp, b, hb, hbS⟩ hex⟩
    have hE := extend_ext S [c] (assignOf S')
    have hv := h _ hE ⟨c, fun b _ hb => by
      simp only [extend, List.mem_append, List.mem_filter, List.mem_singleton] at hb
      exact hb.imp id (·.1)⟩
    rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq] at hv
    refine (semanticAnswerA_eq_iff.1 hv _).1 ?_
    have hag : AgreeReached S'.org.atoms (extend S [c] (assignOf S')).org.atoms W (reached I.toA q) := by
      intro p hp b hb
      by_cases hbS : b ∈ S.bs
      · exact (hS'.holds_agree (hk p hp) hbS).symm.trans (hE.holds_agree (hk p hp) hbS)
      obtain rfl := hc p hp b hb hbS
      refine holds_congr (S1 := extend S [b] (assignOf S')) hS'.np_eq hS'.ks_eq (hk p hp) ?_ ?_
      · by_cases hb' : b ∈ S'.bs <;> simp [extend, hbS, assignOf, hb']
      · intro hbE j _
        by_cases hb' : b ∈ S'.bs <;> simp_all [extend, assignOf]
    obtain ⟨hW', he⟩ := admissibleA_congr_reach hag hW
    exact ⟨W, hW', he.symm⟩
  · obtain ⟨W, hW, rfl, hl⟩ := hpool a ha
    obtain ⟨hW', he⟩ := admissibleA_congr_reach (A' := S'.org.atoms) (q := q)
      (fun p hp b hb => hS'.holds_agree (hk p hp) (hl p hp b hb)) hW
    exact ⟨W, hW', he.symm⟩

namespace Counterexamples

/-- `S` with `13` and `14` listed as gas too. -/
def S3 : Spec := ⟨1, [0], [10, 13, 14], fun k _ => k == 0⟩

theorem S3_ext : Spec.ListingExtension S S3 :=
  ⟨rfl, rfl, by decide, fun k b hb => by simp_all [S, S3]⟩

theorem gas_S3 {b : ℕ} (hb : b ∈ S3.bs) : S3.org.atoms.constituent 2 b :=
  (S3.constituent_classBlob_iff (by decide) b).2 ⟨hb, by simp [Spec.ClassPred, S3]⟩

/-- Two descriptions, with the unlisted candidates `13` and `14`. -/
def Itwo : Input := ⟨2, [[some 13], [some 14]], S.org, [], [], [], []⟩

/-- "Are both gas?" -/
def qBoth : Question := ⟨.tt, .and (.constituent 2 (.d 0)) (.constituent 2 (.d 1))⟩

theorem coupled : SinglyStable S Itwo qBoth ∧ ¬ ListingStable S Itwo qBoth := by
  have href {A : Atoms} {W : World} (hW : AdmissibleA A Itwo.toA W) :
      W.ref 0 = some 13 ∧ W.ref 1 = some 14 := by
    have h0 := hW.dom 0; have h1 := hW.dom 1
    simp_all [InputA.candOf, Itwo, Input.toA]
  have hex (A : Atoms) : ∃ W, AdmissibleA A Itwo.toA W :=
    ⟨world [some 13, some 14], world_admissible rfl rfl _ rfl (by decide)⟩
  have hno (S' : Spec) (h : 13 ∉ S'.bs ∨ 14 ∉ S'.bs) :
      semanticAnswer { Itwo with org := S'.org } qBoth = .determined .no := by
    rw [Organization.Atoms.semanticAnswer_eq]
    refine verdict_no (hex _) fun W hW => ⟨by simp [qBoth, fsemA], ?_⟩
    simp only [qBoth, fsemA, Tm.eval, (href hW).1, (href hW).2, Option.some.injEq, exists_eq_left']
    rintro ⟨h1, h2⟩
    exact h.elim (S'.unlisted_holds_nowhere · (.constituent 2) h1)
      (S'.unlisted_holds_nowhere · (.constituent 2) h2)
  constructor
  · rintro S' - ⟨c, hc⟩
    rw [hno S' ?_, hno S (by decide)]
    have h13 := hc 13 (by decide); have h14 := hc 14 (by decide)
    simp only [S, List.mem_singleton] at h13 h14
    by_contra! h
    have := h13 h.1; have := h14 h.2; omega
  · intro h
    have hyes : semanticAnswerA S3.org.atoms Itwo.toA qBoth = .determined .yes :=
      verdict_yes (hex _) fun W hW => by
        simp [qBoth, fsemA, Tm.eval, (href hW).1, (href hW).2, gas_S3 (b := 13) (by decide),
          gas_S3 (b := 14) (by decide)]
    have := h S3 S3_ext
    rw [hno S (by decide), Organization.Atoms.semanticAnswer_eq] at this
    cases hyes.symm.trans this

/-- One description, with the listed gas candidate `10` and the unlisted candidates `13` and `14`. -/
def Ipool : Input := ⟨1, [[some 10, some 13, some 14]], S.org, [], [], [], []⟩

theorem pooled : SinglyStable S Ipool qGas ∧ ¬ ListingStable S Ipool qGas := by
  have hadm (A : Atoms) (b : ℕ) (hb : some b ∈ [some 10, some 13, some 14]) :
      AdmissibleA A Ipool.toA (world [some b]) :=
    world_admissible rfl rfl _ rfl fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      exact hb
  have hans (A : Atoms) (b : ℕ) : (answerOfA A Ipool.toA qGas (world [some b]) = .yes ↔ A.constituent 2 b) ∧
      (answerOfA A Ipool.toA qGas (world [some b]) = .no ↔ ¬ A.constituent 2 b) := by
    by_cases h : A.constituent 2 b <;> simp [answerOfA, qGas, fsemA, Tm.eval, world, h]
  have href {A : Atoms} {W : World} (hW : AdmissibleA A Ipool.toA W) :
      W.ref 0 = some 10 ∨ W.ref 0 = some 13 ∨ W.ref 0 = some 14 := by
    simpa [InputA.candOf, Ipool, Input.toA] using hW.dom 0
  have hboth {S' : Spec} (hS' : S.ListingExtension S') (h : 13 ∉ S'.bs ∨ 14 ∉ S'.bs) (a : Ans) :
      PossibleAnsA S'.org.atoms Ipool.toA qGas a ↔ a ≠ .inapplicable := by
    constructor
    · rintro ⟨W, hW, rfl⟩
      rcases href hW with h | h | h <;> simp only [answerOfA, qGas, fsemA, Tm.eval, h] <;>
        split_ifs <;> simp_all
    · intro ha
      obtain ⟨u, hu, hu'⟩ : ∃ u, some u ∈ [some 10, some 13, some 14] ∧ u ∉ S'.bs :=
        h.elim (⟨13, by decide, ·⟩) (⟨14, by decide, ·⟩)
      cases a with
      | yes => exact ⟨_, hadm _ 10 (by decide), (hans _ _).1.2 (gas10 hS')⟩
      | no => exact ⟨_, hadm _ u hu, (hans _ _).2.2 (S'.unlisted_holds_nowhere hu' (.constituent 2))⟩
      | inapplicable => exact absurd rfl ha
  constructor
  · rintro S' hS' ⟨c, hc⟩
    rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
    refine semanticAnswerA_eq_iff.2 fun a => (hboth hS' ?_ a).trans (hboth (.refl S) (by decide) a).symm
    have h13 := hc 13 (by decide); have h14 := hc 14 (by decide)
    simp only [S, List.mem_singleton] at h13 h14
    by_contra! h
    have := h13 h.1; have := h14 h.2; omega
  · intro h
    have h := h S3 S3_ext
    rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq] at h
    obtain ⟨W, hW, hno⟩ := (semanticAnswerA_eq_iff.1 h .no).2 ((hboth (.refl S) (by decide) _).2 (by decide))
    have g10 := gas_S3 (b := 10) (by decide)
    have g13 := gas_S3 (b := 13) (by decide)
    have g14 := gas_S3 (b := 14) (by decide)
    rcases href hW with h | h | h <;> simp [answerOfA, qGas, fsemA, Tm.eval, h, g10, g13, g14] at hno

end Counterexamples
end Cascade.Organization.CellScope.Listing
