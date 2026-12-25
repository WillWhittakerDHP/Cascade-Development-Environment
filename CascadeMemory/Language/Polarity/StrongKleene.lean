import CascadeMemory.Language.Preservation.PolarizedFormulas
import CascadeMemory.Language.Preservation.Reducts

/-!
# Strong Kleene truth over partial extents

Fix the domains and denotations of an interpretation, and for every relation symbol the tuples `lo` known to hold and
the tuples `up` that may hold.  `splitSat base P N` reads positive occurrences of symbols in `P` and negative ones in
`N`.  A formula is true in the strong Kleene sense when `splitSat base lo up` holds and false when `splitSat base up lo`
fails, so the strict reading ("true") and the tolerant one ("not false") exchange the two extents.

* Truth passes to larger `P` and smaller `N` (`splitSat_mono`).  So if `lo ≤ up`, no formula is both true and false
  (`splitSat_tolerant`), what is true holds in every member of the interval and what is false in none
  (`sat_of_splitSat`, `splitSat_of_sat`), and a formula in whose symbols no tuple is open is true or false
  (`splitSat_of_total`).
* If `lo ≤ up` and the formula is polarity-consistent, truth is truth in every member of the interval
  (`splitSat_iff_forall_interval`); `R(a) ∨ ¬ R(a)` holds in every member and is not true
  (`excluded_middle_not_splitSat`).
* With two symbols for each one, `(r, true)` for `P` and `(r, false)` for `N`, the reading is classical satisfaction of
  a formula in which the first occur only positively and the second only negatively (`sat_signed`), and these are all
  such formulas (`range_signed`).  So a class of formulas passes from one pair of extents to another iff the class of
  translations is carried (`splitSat_carries_iff`).  If `lo ≤ up`, the strong Kleene value of a sentence is the answer
  of a classical question (`kleene_answer`).
* For finite domains, every formula passes from one pair of extents to another iff a back-and-forth system carries
  positive atoms forward in the first extents and backward in the second (`splitSat_transfer_iff`).  With `(lo, up)` or
  `(up, lo)` on either side this characterizes the transfers between strict and tolerant readings.

An atom at a term without a value is false, as for `sat`, not undefined.
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E E' : Type} {base : Interp σ E} {base' : Interp σ E'}
  {P N P' N' lo up : σ.rel → List E → Prop} {ρ : Assign E}

/-- Satisfaction that reads positive occurrences of relation symbols in `P` and negative ones in `N`; the relations of
`base` are not used. -/
def splitSat (base : Interp σ E) : (P N : σ.rel → List E → Prop) → Assign E → Formula σ → Prop
  | _, _, _, .tt => True
  | _, _, _, .ff => False
  | P, N, ρ, .not φ => ¬ splitSat base N P ρ φ
  | P, N, ρ, .and φ ψ => splitSat base P N ρ φ ∧ splitSat base P N ρ ψ
  | P, N, ρ, .or φ ψ => splitSat base P N ρ φ ∨ splitSat base P N ρ ψ
  | P, _, ρ, .rel r ts => ∃ es, Term.evalList base ρ ts = some es ∧ P r es
  | _, _, ρ, .eq t u => ∃ e, t.eval base ρ = some e ∧ u.eval base ρ = some e
  | P, N, ρ, .ex x s φ => ∃ e ∈ base.dom s, splitSat base P N (update ρ x (some e)) φ
  | P, N, ρ, .all x s φ => ∀ e ∈ base.dom s, splitSat base P N (update ρ x (some e)) φ

theorem splitSat_self {J : Interp σ E} (hd : J.dom = base.dom) (hc : J.const = base.const) (φ : Formula σ) :
    ∀ ρ, splitSat base J.holds J.holds ρ φ ↔ sat J ρ φ := by
  induction φ with
  | tt | ff => exact fun _ => Iff.rfl
  | not φ ih => exact fun ρ => not_congr (ih ρ)
  | and φ ψ ih ih' => exact fun ρ => and_congr (ih ρ) (ih' ρ)
  | or φ ψ ih ih' => exact fun ρ => or_congr (ih ρ) (ih' ρ)
  | rel r ts => exact fun ρ => by simp only [splitSat, sat, evalList_congr hc]
  | eq t u => exact fun ρ => by simp only [splitSat, sat, eval_congr hc]
  | ex x s φ ih | all x s φ ih => exact fun ρ => by simp only [splitSat, sat, hd, ih]

theorem splitSat_mono {φ : Formula σ} : ∀ {P N P' N' : σ.rel → List E → Prop} {ρ : Assign E},
    (∀ r ∈ φ.occ true, ∀ es, P r es → P' r es) → (∀ r ∈ φ.occ false, ∀ es, N' r es → N r es) →
      splitSat base P N ρ φ → splitSat base P' N' ρ φ := by
  induction φ with
  | tt | ff | eq => exact fun _ _ h => h
  | not φ ih => exact fun h1 h2 h h' => h (ih h2 h1 h')
  | and φ ψ ih ih' =>
    intro _ _ _ _ _ h1 h2 h
    simp only [Formula.occ, List.mem_append, or_imp, forall_and] at h1 h2
    exact ⟨ih h1.1 h2.1 h.1, ih' h1.2 h2.2 h.2⟩
  | or φ ψ ih ih' =>
    intro _ _ _ _ _ h1 h2 h
    simp only [Formula.occ, List.mem_append, or_imp, forall_and] at h1 h2
    exact h.imp (ih h1.1 h2.1) (ih' h1.2 h2.2)
  | rel r ts => exact fun h1 _ ⟨es, he, h⟩ => ⟨es, he, h1 r (by simp [Formula.occ]) es h⟩
  | ex x s φ ih => exact fun h1 h2 ⟨e, he, h⟩ => ⟨e, he, ih h1 h2 h⟩
  | all x s φ ih => exact fun h1 h2 h e he => ih h1 h2 (h e he)

theorem splitSat_tolerant (hlu : ∀ r es, lo r es → up r es) {φ : Formula σ} (h : splitSat base lo up ρ φ) :
    splitSat base up lo ρ φ :=
  splitSat_mono (fun r _ => hlu r) (fun r _ => hlu r) h

theorem splitSat_of_total {φ : Formula σ} (h : ∀ b, ∀ r ∈ φ.occ b, ∀ es, up r es → lo r es)
    (hs : splitSat base up lo ρ φ) : splitSat base lo up ρ φ :=
  splitSat_mono (h true) (h false) hs

theorem sat_of_splitSat {J : Interp σ E} (hJ : J ∈ interval base lo up) {φ : Formula σ}
    (h : splitSat base lo up ρ φ) : sat J ρ φ :=
  (splitSat_self hJ.1 hJ.2.1 φ ρ).1 (splitSat_mono (fun r _ => hJ.2.2.1 r) (fun r _ => hJ.2.2.2 r) h)

theorem splitSat_of_sat {J : Interp σ E} (hJ : J ∈ interval base lo up) {φ : Formula σ} (h : sat J ρ φ) :
    splitSat base up lo ρ φ :=
  splitSat_mono (fun r _ => hJ.2.2.2 r) (fun r _ => hJ.2.2.1 r) ((splitSat_self hJ.1 hJ.2.1 φ ρ).2 h)

theorem splitSat_iff_forall_interval (hlu : ∀ r es, lo r es → up r es) {pol : σ.rel → Bool} {φ : Formula σ}
    (ho : φ.Oriented pol) : splitSat base lo up ρ φ ↔ ∀ J ∈ interval base lo up, sat J ρ φ := by
  refine ⟨fun h J hJ => sat_of_splitSat hJ h, fun h => ?_⟩
  have h' := (splitSat_self (base := base) (J := extreme base lo up fun r => !pol r) rfl rfl φ ρ).2
    (h (extreme base lo up fun r => !pol r) (extreme_mem hlu _))
  refine splitSat_mono (fun r hr es => ?_) (fun r hr es => ?_) h'
  · simp [extreme, ho.1 r hr]
  · simp [extreme, ho.2 r hr]

theorem excluded_middle_not_splitSat :
    let φ := Formula.or MixedPolarity.Ra (.not MixedPolarity.Ra)
    (∀ J ∈ interval MixedPolarity.base MixedPolarity.lo MixedPolarity.up, sat J Assign.empty φ) ∧
      ¬ splitSat MixedPolarity.base MixedPolarity.lo MixedPolarity.up Assign.empty φ := by
  refine ⟨fun J _ => em _, ?_⟩
  rintro (⟨_, _, h⟩ | h)
  exacts [h, h ⟨[false], rfl, trivial⟩]

/-! ## The classical translation -/

/-- Two symbols for each symbol of `σ`. -/
def Signature.signed (σ : Signature) : Signature := ⟨σ.sort, σ.rel × Bool, fun r => σ.arity r.1⟩

/-- The symbols `(r, true)` are read in `P`, the symbols `(r, false)` in `N`. -/
def signedInterp (base : Interp σ E) (P N : σ.rel → List E → Prop) : Interp σ.signed E :=
  ⟨base.dom, base.const, fun r es => if r.2 then P r.1 es else N r.1 es⟩

/-- Each occurrence of a symbol is marked with its polarity, in a context of polarity `b`. -/
def Formula.signed : Bool → Formula σ → Formula σ.signed
  | _, .tt => .tt
  | _, .ff => .ff
  | b, .not φ => .not (φ.signed !b)
  | b, .and φ ψ => .and (φ.signed b) (ψ.signed b)
  | b, .or φ ψ => .or (φ.signed b) (ψ.signed b)
  | b, .rel r ts => .rel (r, b) ts
  | _, .eq t u => .eq t u
  | b, .ex x s φ => .ex x s (φ.signed b)
  | b, .all x s φ => .all x s (φ.signed b)

theorem sat_signed (φ : Formula σ) : ∀ (P N : σ.rel → List E → Prop) (ρ : Assign E),
    (sat (signedInterp base P N) ρ (φ.signed true) ↔ splitSat base P N ρ φ) ∧
      (sat (signedInterp base P N) ρ (φ.signed false) ↔ splitSat base N P ρ φ) := by
  have he (P N) (ρ : Assign E) (t : Term) : t.eval (signedInterp base P N) ρ = t.eval base ρ := by cases t <;> rfl
  have hl (P N) (ρ : Assign E) (ts : List Term) :
      Term.evalList (signedInterp base P N) ρ ts = Term.evalList base ρ ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [Term.evalList, he, ih]
  induction φ with
  | tt | ff => exact fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩
  | not φ ih => exact fun P N ρ => ⟨not_congr (ih P N ρ).2, not_congr (ih P N ρ).1⟩
  | and φ ψ ih ih' =>
    exact fun P N ρ => ⟨and_congr (ih P N ρ).1 (ih' P N ρ).1, and_congr (ih P N ρ).2 (ih' P N ρ).2⟩
  | or φ ψ ih ih' =>
    exact fun P N ρ => ⟨or_congr (ih P N ρ).1 (ih' P N ρ).1, or_congr (ih P N ρ).2 (ih' P N ρ).2⟩
  | rel r ts =>
    intro P N ρ
    constructor <;> exact exists_congr fun es => and_congr_left fun _ => by rw [hl]
  | eq t u => exact fun P N ρ => by simp [Formula.signed, sat, splitSat, he]
  | ex x s φ ih =>
    exact fun P N ρ => ⟨exists_congr fun e => and_congr_right fun _ => (ih P N _).1,
      exists_congr fun e => and_congr_right fun _ => (ih P N _).2⟩
  | all x s φ ih =>
    exact fun P N ρ => ⟨forall₂_congr fun e _ => (ih P N _).1, forall₂_congr fun e _ => (ih P N _).2⟩

theorem signed_mem_polarized (φ : Formula σ) (b : Bool) :
    φ.signed b ∈ Polarized {r : σ.signed.rel | r.2 = b} {r | r.2 = !b} := by
  induction φ generalizing b with
  | tt | ff | eq => exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | not φ ih => exact not_mem_polarized.2 (by simpa using ih !b)
  | and φ ψ ih ih' => exact and_mem_polarized.2 ⟨ih b, ih' b⟩
  | or φ ψ ih ih' => exact and_mem_polarized (φ := φ.signed b) (ψ := ψ.signed b).2 ⟨ih b, ih' b⟩
  | rel r ts => exact ⟨fun q hq => by rw [List.mem_singleton.1 hq]; rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | ex x s φ ih | all x s φ ih => exact ih b

/-- The formula over `σ` obtained by forgetting the marks. -/
def Formula.unsigned : Formula σ.signed → Formula σ := Formula.map (τ := σ.signed) id Prod.fst

theorem signed_unsigned {ψ : Formula σ.signed} {b : Bool}
    (h : ψ ∈ Polarized {r : σ.signed.rel | r.2 = b} {r | r.2 = !b}) : ψ.unsigned.signed b = ψ := by
  induction ψ generalizing b with
  | tt | ff | eq => rfl
  | not φ ih => exact congrArg Formula.not (ih (by simpa using not_mem_polarized.1 h))
  | and φ ψ ih ih' => exact congrArg₂ Formula.and (ih (and_mem_polarized.1 h).1) (ih' (and_mem_polarized.1 h).2)
  | or φ ψ ih ih' =>
    have h := and_mem_polarized (φ := φ) (ψ := ψ).1 h
    exact congrArg₂ Formula.or (ih h.1) (ih' h.2)
  | rel r ts => exact congrArg (Formula.rel · ts) (Prod.ext rfl (h.1 r (List.mem_singleton_self r)).symm)
  | ex x s φ ih => exact congrArg (Formula.ex x s) (ih h)
  | all x s φ ih => exact congrArg (Formula.all x s) (ih h)

theorem range_signed :
    Set.range (Formula.signed (σ := σ) true) = Polarized {r : σ.signed.rel | r.2 = true} {r | r.2 = false} :=
  Set.Subset.antisymm (Set.range_subset_iff.2 fun φ => signed_mem_polarized φ true)
    fun _ h => ⟨_, signed_unsigned (b := true) h⟩

/-- The question whether `t` holds, on the presupposition that `t` holds or `n` fails.  With `t` for the truth of a
sentence and `n` for its not being false, it is presupposed that the sentence is true or false. -/
def readingsQuestion (t n : Formula σ) : Question σ := ⟨.or t (.not n), t⟩

theorem readingsQuestion_answer {t n : Formula σ} (h : sat base Assign.empty t → sat base Assign.empty n) :
    ((readingsQuestion t n).answer base = .yes ↔ sat base Assign.empty t) ∧
      ((readingsQuestion t n).answer base = .no ↔ ¬ sat base Assign.empty n) ∧
      ((readingsQuestion t n).answer base = .inapplicable ↔
        sat base Assign.empty n ∧ ¬ sat base Assign.empty t) := by
  rw [Question.answer_yes_iff, Question.answer_no_iff, Question.answer_inapplicable_iff]
  simp only [readingsQuestion, sat]
  tauto

theorem kleene_answer (hlu : ∀ r es, lo r es → up r es) (φ : Formula σ) :
    let q := readingsQuestion (φ.signed true) (φ.signed false)
    (q.answer (signedInterp base lo up) = .yes ↔ splitSat base lo up Assign.empty φ) ∧
      (q.answer (signedInterp base lo up) = .no ↔ ¬ splitSat base up lo Assign.empty φ) ∧
      (q.answer (signedInterp base lo up) = .inapplicable ↔
        splitSat base up lo Assign.empty φ ∧ ¬ splitSat base lo up Assign.empty φ) := by
  have h := sat_signed (base := base) φ lo up Assign.empty
  rw [← h.1, ← h.2]
  exact readingsQuestion_answer (by rw [h.1, h.2]; exact splitSat_tolerant hlu)

/-! ## Transfer between two pairs of extents -/

theorem splitSat_carries_iff {P' N' : σ.rel → List E' → Prop} {ρ' : Assign E'} {D : Set (Formula σ)} :
    (∀ φ ∈ D, splitSat base P N ρ φ → splitSat base' P' N' ρ' φ) ↔
      Carries (Formula.signed true '' D) (signedInterp base P N) ρ (signedInterp base' P' N') ρ' := by
  simp only [Carries, Set.forall_mem_image, sat_signed]

theorem splitSat_transfer_iff {P' N' : σ.rel → List E' → Prop} {ρ' : Assign E'} (hI : ∀ s, (base.dom s).Finite)
    (hJ : ∀ s, (base'.dom s).Finite) :
    (∀ φ, splitSat base P N ρ φ → splitSat base' P' N' ρ' φ) ↔
      ∃ Z, BackForth Set.univ Set.univ {r : σ.signed.rel | r.2 = true} {r | r.2 = false} (signedInterp base P N)
        (signedInterp base' P' N') Z ∧ Z ρ ρ' := by
  refine Iff.trans ?_ (carries_polarized_iff (I := signedInterp base P N) (J := signedInterp base' P' N') hI hJ)
  rw [← range_signed, ← Set.image_univ, ← splitSat_carries_iff]
  simp only [Set.mem_univ, true_imp_iff]

end Cascade.Language
