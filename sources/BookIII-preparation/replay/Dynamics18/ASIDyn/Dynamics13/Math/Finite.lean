import ASIDyn.Dynamics13.Math.Inquiry
import Mathlib.Data.Fintype.Basic

/-!
# ASIDyn.Dynamics13.Math.Finite — a computed verdict on an explicitly finite decidable case space

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 construction.

`verdict M o φ : Verdict` is computed by exhaustive search when

* **completeness**: the type `C` of alternatives is a `Fintype`, so the search visits every alternative.  The
  declared family is then exactly the alternatives of `C` passing `M.Adm`.  If the intended case space is larger
  than `C`, a correspondence (`Mixed.push`, `DeterminedTrue.pull`, … in file `Inquiry`) is needed first;
* **decision**: admissibility, the record and the question are decidable predicates on `C`.

`verdict_finding` says the computed tag is a correct proof-bearing `Finding`; `finding_iff_verdict` says it is the
only correct tag.  No general solver is claimed: an infinite case space, or an undecidable law, is outside this
file, and an interactive theorem application through the introduction rules of file `Inquiry` is the general route.
-/

set_option autoImplicit false

namespace ASIMath.Inquiry

universe u v w x y

section Finite
variable {C : Type u} [Fintype C] (M : Model C) (o : Obs C) (φ : C → Prop)
  [DecidablePred M.Adm] [DecidablePred o] [DecidablePred φ]

instance Model.fiber_decidable : DecidablePred (M.fiber o) :=
  fun c => inferInstanceAs (Decidable (M.Adm c ∧ o c))

omit [Fintype C] [DecidablePred M.Adm] [DecidablePred o] [DecidablePred φ] in
instance Obs.none_decidable : DecidablePred (Obs.none : Obs C) :=
  fun _ => inferInstanceAs (Decidable True)

omit [Fintype C] [DecidablePred M.Adm] [DecidablePred φ] in
instance Obs.and_decidable (o₂ : Obs C) [DecidablePred o₂] : DecidablePred (o.and o₂) :=
  fun c => inferInstanceAs (Decidable (o c ∧ o₂ c))

omit [Fintype C] [DecidablePred M.Adm] [DecidablePred o] [DecidablePred φ] in
instance Obs.reading_decidable {B : Type v} [DecidableEq B] (r : C → B) (b : B) :
    DecidablePred (Obs.reading r b) :=
  fun c => inferInstanceAs (Decidable (r c = b))

omit [Fintype C] [DecidablePred M.Adm] [DecidablePred o] [DecidablePred φ] in
instance Probe.reports_decidable {S : Type v} {T : Type w} {X : Type x} {R : Type y} [DecidableEq R]
    (P : Probe C S T X R) (r : R) : DecidablePred (P.reports r) :=
  fun c => inferInstanceAs (Decidable (P.resolve (P.quantity c) = r))

/-- **The computed verdict.** -/
def verdict : Verdict :=
  if ∃ c, M.fiber o c ∧ φ c then
    if ∃ c, M.fiber o c ∧ ¬ φ c then Verdict.mixed else Verdict.yes
  else
    if ∃ c, M.fiber o c ∧ ¬ φ c then Verdict.no else Verdict.impossible

/-- **Soundness of the computation**: the computed tag is a finding, with its inherited status as evidence. -/
theorem verdict_finding : Finding M o φ (verdict M o φ) := by
  unfold verdict
  by_cases hy : ∃ c, M.fiber o c ∧ φ c
  · by_cases hn : ∃ c, M.fiber o c ∧ ¬ φ c
    · simp only [hy, hn, ↓reduceIte]
      exact Finding.mixed ⟨hy, hn⟩
    · simp only [hy, hn, ↓reduceIte]
      obtain ⟨c, hc, _⟩ := hy
      exact Finding.yes ⟨⟨c, hc⟩, fun c hc => Decidable.byContradiction fun h => hn ⟨c, hc, h⟩⟩
  · by_cases hn : ∃ c, M.fiber o c ∧ ¬ φ c
    · simp only [hy, hn, ↓reduceIte]
      obtain ⟨c, hc, _⟩ := hn
      exact Finding.no ⟨⟨c, hc⟩, fun c hc h => hy ⟨c, hc, h⟩⟩
    · simp only [hy, hn, ↓reduceIte]
      refine Finding.impossible fun ⟨c, hc⟩ => ?_
      by_cases h : φ c
      · exact hy ⟨c, hc, h⟩
      · exact hn ⟨c, hc, h⟩

/-- **Completeness of the computation**: a tag is a finding exactly when it is the computed one. -/
theorem finding_iff_verdict (v : Verdict) : Finding M o φ v ↔ verdict M o φ = v :=
  ⟨fun h => (verdict_finding M o φ).unique h, fun h => h ▸ verdict_finding M o φ⟩

theorem impossible_iff_verdict : Impossible M o ↔ verdict M o φ = Verdict.impossible :=
  finding_impossible_iff.symm.trans (finding_iff_verdict M o φ _)

theorem determinedTrue_iff_verdict : DeterminedTrue M o φ ↔ verdict M o φ = Verdict.yes :=
  finding_yes_iff.symm.trans (finding_iff_verdict M o φ _)

theorem determinedFalse_iff_verdict : DeterminedFalse M o φ ↔ verdict M o φ = Verdict.no :=
  finding_no_iff.symm.trans (finding_iff_verdict M o φ _)

theorem mixed_iff_verdict : Mixed M o φ ↔ verdict M o φ = Verdict.mixed :=
  finding_mixed_iff.symm.trans (finding_iff_verdict M o φ _)

end Finite

section AtInstances
variable {T : Type w} {t : T} {V : Type u}

/-- Presents at a declared instant are compared by their presents. -/
instance At.decidableEq [DecidableEq V] : DecidableEq (At t V) := fun a b =>
  decidable_of_iff (a.present = b.present)
    ⟨fun h => by cases a; cases b; cases h; rfl, fun h => h ▸ rfl⟩

/-- A finite type of presents gives a finite type of presents at a declared instant. -/
instance At.fintype [Fintype V] : Fintype (At t V) :=
  Fintype.ofEquiv V ⟨At.mk, At.present, fun _ => rfl, fun _ => rfl⟩

end AtInstances

end ASIMath.Inquiry
