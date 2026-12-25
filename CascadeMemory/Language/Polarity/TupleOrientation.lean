import Cascade.Language.Implication

/-!
# Extremal decision by the polarity of tuples

The tuples that a formula reads positively, or negatively, are those its atoms can name when each quantified variable
ranges over its domain (`Formula.reads`); they depend only on the domains and the denotations.  A formula is carried
upward along the tuples it reads positively and downward along those it reads negatively (`sat_mono_of_reads`), also
when a symbol occurs with both polarities, as in `R(a) ∧ ¬ R(b)`.  A tuple is read with a polarity only if its symbol
occurs with it (`Formula.mem_occ_of_mem_reads`), so it is enough that the extents of the symbols grow or shrink
according to the polarities with which they occur (`sat_mono_of_occ`).

* Over an interval, possibility needs a search only over the sets of open tuples that are read with both polarities;
  every other tuple is set to the end that the formula favours (`interval_exists_iff_mixed`).  With `k` such tuples
  this takes `2 ^ k` evaluations, and one evaluation when there are none.
* Under implications one evaluation decides, if some set of tuples contains those read positively, omits those read
  negatively and is closed along the implications (`Implication.exists_iff_of_tuples`).

Necessity of `φ` is the impossibility of `¬ φ`, whose reads are those of `φ` exchanged.  The three answers of a
question are decided by the possibility of its three conditions (`Question.mem_field_iff_cond`).
-/

set_option autoImplicit false

namespace Cascade.Language

variable {σ : Signature} {E : Type}

/-- The tuples that the formula reads with polarity `b` (`true`: positively), over the domains and denotations of
`I`. -/
def Formula.reads (I : Interp σ E) : Bool → Formula σ → Assign E → Set (σ.rel × List E)
  | _, .tt, _ | _, .ff, _ | _, .eq _ _, _ => ∅
  | b, .not φ, ρ => Formula.reads I (!b) φ ρ
  | b, .and φ ψ, ρ | b, .or φ ψ, ρ => Formula.reads I b φ ρ ∪ Formula.reads I b ψ ρ
  | b, .rel r ts, ρ => {t | b = true ∧ t.1 = r ∧ Term.evalList I ρ ts = some t.2}
  | b, .ex x s φ, ρ | b, .all x s φ, ρ => {t | ∃ e ∈ I.dom s, t ∈ Formula.reads I b φ (Function.update ρ x (some e))}

theorem sat_mono_of_reads {B : Interp σ E} : ∀ {I J : Interp σ E}, I.dom = B.dom → I.const = B.const →
    J.dom = B.dom → J.const = B.const → ∀ (φ : Formula σ) (ρ : Assign E),
      (∀ t ∈ φ.reads B true ρ, I.holds t.1 t.2 → J.holds t.1 t.2) →
      (∀ t ∈ φ.reads B false ρ, J.holds t.1 t.2 → I.holds t.1 t.2) → sat I ρ φ → sat J ρ φ
  | _, _, _, _, _, _, .tt, _, _, _, h | _, _, _, _, _, _, .ff, _, _, _, h => h
  | _, _, hI, cI, hJ, cJ, .not φ, ρ, h1, h2, h => fun h' => h (sat_mono_of_reads hJ cJ hI cI φ ρ h2 h1 h')
  | _, _, hI, cI, hJ, cJ, .and φ ψ, ρ, h1, h2, h =>
    ⟨sat_mono_of_reads hI cI hJ cJ φ ρ (fun t ht => h1 t (.inl ht)) (fun t ht => h2 t (.inl ht)) h.1,
      sat_mono_of_reads hI cI hJ cJ ψ ρ (fun t ht => h1 t (.inr ht)) (fun t ht => h2 t (.inr ht)) h.2⟩
  | _, _, hI, cI, hJ, cJ, .or φ ψ, ρ, h1, h2, h =>
    h.imp (sat_mono_of_reads hI cI hJ cJ φ ρ (fun t ht => h1 t (.inl ht)) (fun t ht => h2 t (.inl ht)))
      (sat_mono_of_reads hI cI hJ cJ ψ ρ (fun t ht => h1 t (.inr ht)) (fun t ht => h2 t (.inr ht)))
  | _, _, _, cI, _, cJ, .rel r ts, ρ, h1, _, ⟨es, hes, h⟩ =>
    ⟨es, evalList_congr (cI.trans cJ.symm) ρ ts ▸ hes, h1 (r, es) ⟨rfl, rfl, evalList_congr cI ρ ts ▸ hes⟩ h⟩
  | _, _, _, cI, _, cJ, .eq t u, ρ, _, _, h => by simpa only [sat, eval_congr (cI.trans cJ.symm) ρ] using h
  | _, _, hI, cI, hJ, cJ, .ex _ _ φ, _, h1, h2, ⟨e, he, h⟩ =>
    ⟨e, hJ ▸ hI ▸ he, sat_mono_of_reads hI cI hJ cJ φ _ (fun t ht => h1 t ⟨e, hI ▸ he, ht⟩)
      (fun t ht => h2 t ⟨e, hI ▸ he, ht⟩) h⟩
  | _, _, hI, cI, hJ, cJ, .all _ _ φ, _, h1, h2, h => fun e he =>
    sat_mono_of_reads hI cI hJ cJ φ _ (fun t ht => h1 t ⟨e, hJ ▸ he, ht⟩) (fun t ht => h2 t ⟨e, hJ ▸ he, ht⟩)
      (h e (hI ▸ hJ ▸ he))

variable {base : Interp σ E} {lo up : σ.rel → List E → Prop}

/-- The member of the interval with the possible tuples that lie in `P`, and otherwise only the known ones. -/
def tupleExtreme (base : Interp σ E) (lo up : σ.rel → List E → Prop) (P : Set (σ.rel × List E)) : Interp σ E :=
  { base with holds := fun r es => lo r es ∨ (r, es) ∈ P ∧ up r es }

theorem interval_exists_iff_mixed (hlu : ∀ r es, lo r es → up r es) (φ : Formula σ) (ρ : Assign E) :
    (∃ J ∈ interval base lo up, sat J ρ φ) ↔
      ∃ S ⊆ {t | t ∈ φ.reads base true ρ ∩ φ.reads base false ρ ∧ up t.1 t.2 ∧ ¬ lo t.1 t.2},
        sat (tupleExtreme base lo up (φ.reads base true ρ \ φ.reads base false ρ ∪ S)) ρ φ := by
  constructor
  · rintro ⟨J, ⟨hd, hc, hlo, hup⟩, h⟩
    refine ⟨{t | t ∈ φ.reads base true ρ ∩ φ.reads base false ρ ∧ J.holds t.1 t.2 ∧ ¬ lo t.1 t.2},
      fun t ht => ⟨ht.1, hup _ _ ht.2.1, ht.2.2⟩, sat_mono_of_reads (J := tupleExtreme base lo up _) hd hc rfl rfl φ ρ
        (fun t ht hJ => ?_) ?_ h⟩
    · by_cases hl : lo t.1 t.2
      · exact .inl hl
      · by_cases hf : t ∈ φ.reads base false ρ
        exacts [.inr ⟨.inr ⟨⟨ht, hf⟩, hJ, hl⟩, hup _ _ hJ⟩, .inr ⟨.inl ⟨ht, hf⟩, hup _ _ hJ⟩]
    · rintro t hf (hl | ⟨⟨-, hn⟩ | ⟨-, hJ, -⟩, -⟩)
      exacts [hlo _ _ hl, (hn hf).elim, hJ]
  · rintro ⟨S, -, h⟩
    exact ⟨tupleExtreme base lo up _, ⟨rfl, rfl, fun _ _ => .inl, fun r es h => h.elim (hlu r es) (·.2)⟩, h⟩

theorem Implication.exists_iff_of_tuples {K : Set (Implication σ E)} (hg : Guard K lo up) {φ : Formula σ}
    {ρ : Assign E} {P : Set (σ.rel × List E)} (hK : ∀ i ∈ K, i.prem ∈ P → i.concl ∈ P)
    (hpos : φ.reads base true ρ ⊆ P) (hneg : Disjoint (φ.reads base false ρ) P) :
    (∃ J ∈ family base lo up K, sat J ρ φ) ↔
      sat (tupleExtreme base (closure K lo) (interior K up) P) ρ φ := by
  constructor
  · rintro ⟨J, ⟨⟨hd, hc, hlo, hup⟩, hJ⟩, h⟩
    refine sat_mono_of_reads (J := tupleExtreme base (closure K lo) (interior K up) P) hd hc rfl rfl φ ρ
      (fun t ht h => .inr ⟨hpos ht, le_interior hJ hup h⟩) ?_ h
    rintro t ht (h | ⟨h, -⟩)
    exacts [closure_le hJ hlo h, (Set.disjoint_left.1 hneg ht h).elim]
  · refine fun h => ⟨tupleExtreme base (closure K lo) (interior K up) P, ⟨⟨rfl, rfl, fun _ _ h => .inl (le_closure h),
      ?_⟩, ?_⟩, h⟩
    · rintro r es (h | ⟨-, h⟩)
      exacts [hg r es h, interior_le h]
    · rintro i hi (h | ⟨hP, h⟩)
      exacts [.inl (closure_closed i hi h), .inr ⟨hK i hi hP, interior_closed i hi h⟩]

theorem Formula.mem_occ_of_mem_reads {B : Interp σ E} {t : σ.rel × List E} :
    ∀ {b : Bool} {φ : Formula σ} {ρ : Assign E}, t ∈ φ.reads B b ρ → t.1 ∈ φ.occ b
  | _, .not φ, _, h => mem_occ_of_mem_reads (φ := φ) h
  | _, .and _ _, _, h | _, .or _ _, _, h =>
    List.mem_append.2 (h.imp mem_occ_of_mem_reads mem_occ_of_mem_reads)
  | _, .rel _ _, _, ⟨hb, hr, _⟩ => by simp [occ, hb, hr]
  | _, .ex _ _ φ, _, ⟨_, _, h⟩ | _, .all _ _ φ, _, ⟨_, _, h⟩ => mem_occ_of_mem_reads (φ := φ) h

theorem sat_mono_of_occ {I J : Interp σ E} (hd : I.dom = J.dom) (hc : I.const = J.const)
    (φ : Formula σ) (ρ : Assign E) (h1 : ∀ r ∈ φ.occ true, ∀ es, I.holds r es → J.holds r es)
    (h2 : ∀ r ∈ φ.occ false, ∀ es, J.holds r es → I.holds r es) : sat I ρ φ → sat J ρ φ :=
  sat_mono_of_reads hd hc rfl rfl φ ρ (fun t ht => h1 t.1 (Formula.mem_occ_of_mem_reads ht) t.2)
    fun t ht => h2 t.1 (Formula.mem_occ_of_mem_reads ht) t.2

/-- The condition under which a polar question has a given answer. -/
def Question.condOf (q : Question σ) : Ans → Formula σ
  | .yes => q.yesCond
  | .no => q.noCond
  | .inapplicable => q.inapCond

end Cascade.Language
