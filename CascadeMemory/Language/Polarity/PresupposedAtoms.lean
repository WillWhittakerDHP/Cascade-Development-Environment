import CascadeMemory.Language.Polarity.StrongKleene

/-!
# Strong Kleene truth when atoms have presuppositions

`D r es` is the presupposition of the symbol `r` at the tuple `es`: where it fails, the atom is neither true nor false.
Under an interpretation `I` the tuples known are those that hold with their presupposition (`strictExtent`), and the
tuples possible are also those without it (`tolerantExtent`).  A formula is defined at `I` when it is true or false in
the strong Kleene sense over these extents (`Defined`).

* If formulas `π r ts` express the presuppositions, two classical formulas express truth and non-falsity
  (`sat_gated`).  So the strong Kleene value of a sentence is the answer of a classical question
  (`presupposed_answer`), and definedness is truth of a classical sentence that is the same for all interpretations in
  which `π` expresses the presuppositions (`defined_iff`).
* Conversely, validity of a classical sentence `ψ` is definedness of one sentence: add a symbol `p` without arguments
  that presupposes itself, so that it is never false.  Then `ψ ∨ p` is defined in every interpretation iff `ψ` is true
  in every interpretation (`forall_sat_iff_forall_defined`).
* So a sentence can be defined in every interpretation although an atom of it is not (`defined_of_undefined_atom`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E : Type}

/-- The tuples of `r` that hold with their presupposition. -/
def strictExtent (I : Interp σ E) (D : σ.rel → List E → Prop) (r : σ.rel) (es : List E) : Prop := D r es ∧ I.holds r es

/-- The tuples of `r` that hold or lack their presupposition. -/
def tolerantExtent (I : Interp σ E) (D : σ.rel → List E → Prop) (r : σ.rel) (es : List E) : Prop :=
  D r es → I.holds r es

theorem strictExtent_le_tolerantExtent (I : Interp σ E) (D : σ.rel → List E → Prop) (r : σ.rel) (es : List E) :
    strictExtent I D r es → tolerantExtent I D r es := fun h _ => h.2

/-- The formula is true or false in the strong Kleene sense when atoms presuppose `D`. -/
def Defined (I : Interp σ E) (D : σ.rel → List E → Prop) (ρ : Assign E) (φ : Formula σ) : Prop :=
  splitSat I (tolerantExtent I D) (strictExtent I D) ρ φ → splitSat I (strictExtent I D) (tolerantExtent I D) ρ φ

/-- Every term has a value. -/
def Formula.allDenote : List Term → Formula σ
  | [] => .tt
  | t :: ts => .and (.eq t t) (allDenote ts)

theorem sat_allDenote {I : Interp σ E} {ρ : Assign E} : ∀ ts : List Term,
    sat I ρ (Formula.allDenote ts) ↔ ∃ es, Term.evalList I ρ ts = some es
  | [] => ⟨fun _ => ⟨[], rfl⟩, fun _ => trivial⟩
  | t :: ts => by
    simp only [Formula.allDenote, sat, sat_allDenote ts, Term.evalList]
    cases t.eval I ρ <;> cases Term.evalList I ρ ts <;> simp

/-- Each atom `r ts` is joined to its presupposition `π r ts`: by conjunction in a context of polarity `true`, by
implication, if the terms have values, in one of polarity `false`. -/
def Formula.gated (π : σ.rel → List Term → Formula σ) : Bool → Formula σ → Formula σ
  | _, .tt => .tt
  | _, .ff => .ff
  | b, .not φ => .not (φ.gated π !b)
  | b, .and φ ψ => .and (φ.gated π b) (ψ.gated π b)
  | b, .or φ ψ => .or (φ.gated π b) (ψ.gated π b)
  | true, .rel r ts => .and (π r ts) (.rel r ts)
  | false, .rel r ts => .and (Formula.allDenote ts) (.or (.not (π r ts)) (.rel r ts))
  | _, .eq t u => .eq t u
  | b, .ex x s φ => .ex x s (φ.gated π b)
  | b, .all x s φ => .all x s (φ.gated π b)

/-- The formulas `π r ts` express the presuppositions `D` in `I`. -/
def Expresses (π : σ.rel → List Term → Formula σ) (I : Interp σ E) (D : σ.rel → List E → Prop) : Prop :=
  ∀ (ρ : Assign E) r ts es, Term.evalList I ρ ts = some es → (sat I ρ (π r ts) ↔ D r es)

section Gated

variable {π : σ.rel → List Term → Formula σ} {I : Interp σ E} {D : σ.rel → List E → Prop}

theorem sat_gated (hπ : Expresses π I D) (φ : Formula σ) : ∀ ρ : Assign E,
    (sat I ρ (φ.gated π true) ↔ splitSat I (strictExtent I D) (tolerantExtent I D) ρ φ) ∧
      (sat I ρ (φ.gated π false) ↔ splitSat I (tolerantExtent I D) (strictExtent I D) ρ φ) := by
  induction φ with
  | tt | ff | eq => exact fun _ => ⟨Iff.rfl, Iff.rfl⟩
  | not φ ih => exact fun ρ => ⟨not_congr (ih ρ).2, not_congr (ih ρ).1⟩
  | and φ ψ ih ih' => exact fun ρ => ⟨and_congr (ih ρ).1 (ih' ρ).1, and_congr (ih ρ).2 (ih' ρ).2⟩
  | or φ ψ ih ih' => exact fun ρ => ⟨or_congr (ih ρ).1 (ih' ρ).1, or_congr (ih ρ).2 (ih' ρ).2⟩
  | rel r ts =>
    intro ρ
    simp only [Formula.gated, sat, splitSat, sat_allDenote, strictExtent, tolerantExtent]
    cases h : Term.evalList I ρ ts with
    | none => simp
    | some es => simp [hπ ρ r ts es h, imp_iff_not_or]
  | ex x s φ ih =>
    exact fun ρ => ⟨exists_congr fun e => and_congr_right fun _ => (ih _).1,
      exists_congr fun e => and_congr_right fun _ => (ih _).2⟩
  | all x s φ ih =>
    exact fun ρ => ⟨forall₂_congr fun e _ => (ih _).1, forall₂_congr fun e _ => (ih _).2⟩

theorem defined_iff (hπ : Expresses π I D) (φ : Formula σ) (ρ : Assign E) :
    Defined I D ρ φ ↔ sat I ρ (.or (φ.gated π true) (.not (φ.gated π false))) := by
  simp only [sat, sat_gated hπ, Defined]
  tauto

theorem presupposed_answer (hπ : Expresses π I D) (φ : Formula σ) :
    let q := readingsQuestion (φ.gated π true) (φ.gated π false)
    (q.answer I = .yes ↔ splitSat I (strictExtent I D) (tolerantExtent I D) Assign.empty φ) ∧
      (q.answer I = .no ↔ ¬ splitSat I (tolerantExtent I D) (strictExtent I D) Assign.empty φ) ∧
      (q.answer I = .inapplicable ↔ ¬ Defined I D Assign.empty φ) := by
  have h := sat_gated hπ φ Assign.empty
  rw [Defined, Classical.not_imp, ← h.1, ← h.2]
  exact readingsQuestion_answer (by rw [h.1, h.2]; exact splitSat_tolerant (strictExtent_le_tolerantExtent I D))

end Gated

/-! ## A symbol that presupposes itself -/

/-- The signature with a further symbol `none` without arguments. -/
def Signature.withOne (σ : Signature) : Signature := ⟨σ.sort, Option σ.rel, fun r => r.elim [] σ.arity⟩

/-- The further symbol. -/
def Signature.further (σ : Signature) : σ.withOne.rel := (none : Option σ.rel)

/-- The symbol `none` presupposes itself; the others have no presupposition. -/
def selfPresup (I : Interp σ.withOne E) : σ.withOne.rel → List E → Prop
  | none, es => I.holds none es
  | some _, _ => True

/-- The formula over the larger signature. -/
def Formula.lift : Formula σ → Formula σ.withOne := Formula.map (σ := σ.withOne) id some

theorem selfPresup_further (I : Interp σ.withOne E) (es : List E) : selfPresup I σ.further es ↔ I.holds σ.further es :=
  Iff.rfl

/-- The formulas for these presuppositions. -/
def selfPresupFormula : σ.withOne.rel → List Term → Formula σ.withOne
  | none, ts => .rel σ.further ts
  | some _, _ => .tt

theorem expresses_selfPresup (I : Interp σ.withOne E) : Expresses selfPresupFormula I (selfPresup I)
  | _, none, _, es, h => ⟨fun ⟨_, h', hr⟩ => Option.some.inj (h'.symm.trans h) ▸ hr, fun hr => ⟨es, h, hr⟩⟩
  | _, some _, _, _, _ => Iff.rfl

theorem sat_lift (I : Interp σ.withOne E) (φ : Formula σ) (ρ : Assign E) :
    sat I ρ φ.lift ↔ sat (⟨I.dom, I.const, fun r => I.holds (some r)⟩ : Interp σ E) ρ φ :=
  sat_map

theorem splitSat_lift (I : Interp σ.withOne E) (φ : Formula σ) (ρ : Assign E) :
    (splitSat I (strictExtent I (selfPresup I)) (tolerantExtent I (selfPresup I)) ρ φ.lift ↔ sat I ρ φ.lift) ∧
      (splitSat I (tolerantExtent I (selfPresup I)) (strictExtent I (selfPresup I)) ρ φ.lift ↔ sat I ρ φ.lift) := by
  have occ : ∀ (φ : Formula σ) (b : Bool), σ.further ∉ φ.lift.occ b := by
    intro φ
    induction φ with
    | tt | ff | eq => exact fun _ => List.not_mem_nil
    | not φ ih => exact fun b => ih !b
    | and φ ψ ih ih' | or φ ψ ih ih' => exact fun b h => (List.mem_append.1 h).elim (ih b) (ih' b)
    | rel r ts =>
      rintro (_ | _) h
      · exact List.not_mem_nil h
      · exact Option.some_ne_none r (List.mem_singleton.1 h).symm
    | ex x s φ ih | all x s φ ih => exact ih
  have ext {P N : σ.withOne.rel → List E → Prop} (hP : ∀ r es, P (some r) es ↔ I.holds (some r) es)
      (hN : ∀ r es, N (some r) es ↔ I.holds (some r) es) : splitSat I P N ρ φ.lift ↔ sat I ρ φ.lift := by
    rw [← splitSat_self (base := I) (J := I) rfl rfl]
    constructor <;> refine splitSat_mono (fun r hr es => ?_) fun r hr es => ?_ <;> cases r with
      | none => exact (occ φ _ hr).elim
      | some r => simp [hP, hN]
  exact ⟨ext (by simp [strictExtent, selfPresup]) (by simp [tolerantExtent, selfPresup]),
    ext (by simp [tolerantExtent, selfPresup]) (by simp [strictExtent, selfPresup])⟩

theorem defined_lift_or_iff (I : Interp σ.withOne E) (φ : Formula σ) (ρ : Assign E) :
    Defined I (selfPresup I) ρ (.or φ.lift (.rel σ.further [])) ↔ sat I ρ φ.lift ∨ I.holds σ.further [] := by
  simp only [Defined, splitSat, splitSat_lift]
  simp [Term.evalList, strictExtent, tolerantExtent, selfPresup_further]

theorem forall_sat_iff_forall_defined (φ : Formula σ) (ρ : Assign E) :
    (∀ I : Interp σ E, sat I ρ φ) ↔
      ∀ I : Interp σ.withOne E, Defined I (selfPresup I) ρ (.or φ.lift (.rel σ.further [])) :=
  ⟨fun h I => (defined_lift_or_iff I φ ρ).2 (.inl ((sat_lift I φ ρ).2 (h _))), fun h I =>
    (sat_lift _ φ ρ).1 (((defined_lift_or_iff ⟨I.dom, I.const, fun r es => Option.elim r False (I.holds · es)⟩ φ ρ).1
      (h _)).resolve_right id)⟩

theorem defined_of_undefined_atom (I : Interp σ.withOne E) (h : ¬ I.holds σ.further []) (ρ : Assign E) :
    Defined I (selfPresup I) ρ (.or .tt (.rel σ.further [])) ∧ ¬ Defined I (selfPresup I) ρ (.rel σ.further []) :=
  ⟨(defined_lift_or_iff I .tt ρ).2 (.inl trivial), by
    simp [Defined, splitSat, Term.evalList, strictExtent, tolerantExtent, selfPresup_further, h]⟩

end Cascade.Language
