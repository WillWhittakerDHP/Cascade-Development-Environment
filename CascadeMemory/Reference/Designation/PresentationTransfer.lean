import CascadeMemory.Reference.Designation.AttributionPreservation
import CascadeMemory.Reference.Placement.EffectivePlacement
import CascadeMemory.Reference.Presentations.DependentCarrier
import Cascade.Reference.Evaluator

/-!
# Which presentations carry the native answers

A presentation reads each of its cases as a native interpretation, `π : C → World`.  On a given input its admitted
cases give the same answers as the native interpretations, to all polar questions taken together, exactly when every
admitted interpretation is matched by a case in reference, existence and the attributes of the bearers referred to
(`answers_eq_iff`).  The evaluator's verdict is then the verdict over the cases (`run_eq_presented`).

Three presentations match every admitted interpretation of every input:

* designation of a candidate that need not exist (`designation_covers`);
* a dependent carrier, in which only existing bearers have attribute coordinates (`dependent_covers`);
* relations, in which a description can designate any number of candidates and refers to one only if it is the only
  one designated and exists (`relational_covers`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation.PresentationTransfer

open Cascade.Answer Presentations.DependentCarrier

/-- Every interpretation admitted on the input is matched by a case, up to attributes of bearers not referred to. -/
def Covers {C : Type} (π : C → World) (A : Atoms) (I : InputA) : Prop :=
  ∀ W, AdmissibleA A I W → ∃ c, (π c).ref = W.ref ∧ (π c).ex = W.ex ∧
    ∀ a d b, W.ref d = some b → (π c).val a b = W.val a b

theorem admissible_answer_congr {A : Atoms} {I : InputA} {W W' : World} (hr : W'.ref = W.ref) (he : W'.ex = W.ex)
    (hv : ∀ a d b, W.ref d = some b → W'.val a b = W.val a b) :
    (AdmissibleA A I W' ↔ AdmissibleA A I W) ∧ ∀ q, answerOfA A I q W' = answerOfA A I q W := by
  have hf := fsemA_local (A := A) (nDesc := I.nDesc) (congrFun hr) he hv
  have hrep : ∀ (r : Report) (p : Policy), reportHolds W' r p ↔ reportHolds W r p := by
    rintro r (_ | _ | _)
    · rfl
    · simp only [reportHolds, hr]
      exact forall₂_congr fun b hb => by rw [hv _ _ _ hb]
    · refine exists_congr fun b => ?_
      rw [hr]
      exact and_congr_right fun hb => by rw [hv _ _ _ hb]
  refine ⟨⟨fun h => ⟨?_, ?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_, ?_⟩⟩, fun q => by unfold answerOfA; rw [hf, hf]⟩
  · exact hr ▸ h.dom
  · exact hr ▸ he ▸ h.exist
  · exact fun c hc => (hf _ _ _).1 (h.cons c hc)
  · exact fun r hc => (hrep _ _).1 (h.rep r hc)
  · exact hr ▸ h.dom
  · exact hr ▸ he ▸ h.exist
  · exact fun c hc => (hf _ _ _).2 (h.cons c hc)
  · exact fun r hc => (hrep _ _).2 (h.rep r hc)

variable {C : Type} {π : C → World} {A : Atoms} {I : InputA}

theorem answers_eq_iff :
    Field {c | AdmissibleA A I (π c)} (fun c q => answerOfA A I q (π c)) =
      Field {W | AdmissibleA A I W} (fun W q => answerOfA A I q W) ↔ Covers π A I := by
  constructor
  · intro h W hW
    obtain ⟨c, -, hc⟩ : (fun q => answerOfA A I q W) ∈
        Field {c | AdmissibleA A I (π c)} (fun c q => answerOfA A I q (π c)) := by rw [h]; exact ⟨W, hW, rfl⟩
    have key : ∀ φ, fsemA A I.nDesc (π c) I.laws [] φ ↔ fsemA A I.nDesc W I.laws [] φ := fun φ => by
      have := congrFun hc ⟨.tt, φ⟩
      simp only [answerOfA, fsemA, if_true] at this
      by_cases h1 : fsemA A I.nDesc (π c) I.laws [] φ <;> by_cases h2 : fsemA A I.nDesc W I.laws [] φ <;>
        simp_all
    have hr : (π c).ref = W.ref := funext fun d => Option.ext fun b => by
      simpa [fsemA, Tm.eval] using key (.refIs (.d d) b)
    refine ⟨c, hr, funext fun b => Bool.eq_iff_iff.2 (by simpa [fsemA] using key (.exists_ b)), fun a d b hb => ?_⟩
    simpa [fsemA, Tm.eval, hr, hb] using key (.attrIs a (.d d) (W.val a b))
  · intro h
    ext f
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨π c, hc, rfl⟩
    · rintro ⟨W, hW, rfl⟩
      obtain ⟨c, hr, he, hv⟩ := h W hW
      have hk := admissible_answer_congr (A := A) (I := I) hr he hv
      exact ⟨c, hk.1.2 hW, funext hk.2⟩

open Classical in
theorem run_eq_presented (h : Covers π A I) (D : Decider) (hD : D.Decides A) (q : Question)
    (hwf : Supplied.checkWF I D.wholes = true) (hq : Supplied.checkQ I D.wholes q = true) :
    let poss (a : Ans) := decide (a ∈ Field {c | AdmissibleA A I (π c)} fun c => answerOfA A I q (π c))
    Supplied.run I D (.polar q) none = .verdict (Verdict.ofPoss ⟨poss .yes, poss .no, poss .inapplicable⟩) := by
  have hp : ∀ a, a ∈ Field {c | AdmissibleA A I (π c)} (fun c => answerOfA A I q (π c)) ↔ PossibleAnsA A I q a := by
    intro a
    have := congrArg (fun F => a ∈ (fun f : Question → Ans => f q) '' F) (answers_eq_iff.2 h)
    simpa [Answer.Field, Set.image_image, PossibleAnsA] using this
  simp only [Supplied.run_eq_semanticAnswerA I D hD q hwf hq, semanticAnswerA, possSemA, hp]

theorem designation_covers (A : Atoms) (I : InputA) : Covers toWorld A I :=
  fun W hW => ⟨ofWorld W, by simp [toWorld_ofWorld hW]⟩

/-- An organization says what each description refers to and which bearers exist; only those have attributes. -/
abbrev bearerPres : Pres where
  R := Unit
  O := (ℕ → Option ℕ) × (ℕ → Bool)
  cand := fun _ => ()
  Coord := fun o => ℕ × {b // o.2 b = true}
  Val := fun _ _ => Bool

/-- A missing coordinate is read as `false`. -/
def ofDependent (x : bearerPres.Case) : World :=
  ⟨x.1.1, x.1.2, fun a b => if h : x.1.2 b = true then x.2 (a, ⟨b, h⟩) else false⟩

theorem dependent_covers (A : Atoms) (I : InputA) : Covers ofDependent A I :=
  fun W hW => ⟨⟨(W.ref, W.ex), fun p => W.val p.1 p.2.1⟩, rfl, rfl, fun a d b h => by
    simp [ofDependent, Placement.EffectivePlacement.ref_ex hW.dom hW.exist h]⟩

/-- A relational case: which candidates a description designates, which exist and which attributes they have. -/
structure RelCase where
  desig : ℕ → ℕ → Prop
  ex : ℕ → Prop
  has : ℕ → ℕ → Prop

open Classical in
/-- A description refers to the only candidate it designates, if that exists. -/
noncomputable def ofRelational (c : RelCase) : World :=
  ⟨fun d => if h : ∃ b, c.ex b ∧ ∀ b', c.desig d b' ↔ b' = b then some h.choose else none,
    fun b => decide (c.ex b), fun a b => decide (c.has a b)⟩

theorem relational_covers (A : Atoms) (I : InputA) : Covers ofRelational A I := by
  intro W hW
  refine ⟨⟨fun d b => W.ref d = some b, fun b => W.ex b = true, fun a b => W.val a b = true⟩,
    funext fun d => ?_, by simp [ofRelational], by simp [ofRelational]⟩
  simp only [ofRelational]
  split_ifs with h
  · exact ((h.choose_spec.2 _).2 rfl).symm
  · cases hd : W.ref d with
    | none => rfl
    | some b =>
      exact (h ⟨b, Placement.EffectivePlacement.ref_ex hW.dom hW.exist hd, fun b' => by simp [hd, eq_comm]⟩).elim

end Cascade.Reference.Designation.PresentationTransfer
