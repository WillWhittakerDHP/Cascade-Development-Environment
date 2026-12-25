import CascadeMemory.Language.Preservation.BoundedRounds

/-!
# Formulas of bounded depth in a given set of variables

`Polarized A B` contains the formulas whose positive occurrences are of symbols in `A` and whose negative occurrences
are of symbols in `B`; quantifiers and equality are unrestricted.  A set `W` of pairs `(x, s)` says which variables may
be quantified at which sorts; with `W = Set.univ` every variable may be at every sort.  `Bounded X W n A B` contains the
polarized formulas whose variables, free and bound, lie in `X`, whose quantifiers bind a variable `x` at a sort `s` only
for `(x, s)` in `W`, and are nested at most `n` deep.

`Survives X W A B I J n` says that `n` directed rounds are possible: each round gives a variable of `X` a new value, of
a sort that `W` allows, on one side and a partner on the other (`survives_succ`).  A pair of assignments that survives
`n` rounds carries these formulas over arbitrary domains (`Survives.carries`), and for finite domains the converse holds
(`carries_bounded_iff`).

Without a bound on depth, a back-and-forth system that uses the variables of `X` at the sorts in `W` carries the
formulas in the variables `X` with quantifiers from `W`, over arbitrary domains (`BackForth.carries`), and between
finite domains they are carried only by such systems (`carries_within_iff`).

If `X` is finite and finite sets `D` and `D'` contain the domains and the values given to the variables of `X`, there
are `((|D| + 1) * (|D'| + 1)) ^ |X|` positions.  That many rounds decide every number of rounds
(`survives_all_of_card`), and the formulas of that depth decide all formulas in the variables `X` with quantifiers from
`W` (`carries_within_of_bounded`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function BoundedRounds Dynamics.Bisimulation

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'} {X : Set ℕ} {W : Set (ℕ × σ.sort)}
  {A B : Set σ.rel} {ρ : Assign E} {ρ' : Assign E'}

/-- The formulas whose positive occurrences are of symbols in `A` and whose negative ones are of symbols in `B`. -/
def Polarized (A B : Set σ.rel) : Set (Formula σ) := {φ | (∀ r ∈ φ.occ true, r ∈ A) ∧ ∀ r ∈ φ.occ false, r ∈ B}

theorem not_mem_polarized {φ : Formula σ} : .not φ ∈ Polarized A B ↔ φ ∈ Polarized B A := and_comm

theorem and_mem_polarized {φ ψ : Formula σ} :
    .and φ ψ ∈ Polarized A B ↔ φ ∈ Polarized A B ∧ ψ ∈ Polarized A B := by
  simp only [Polarized, Formula.occ, List.mem_append, or_imp, forall_and, Set.mem_setOf_eq]
  tauto

/-- The term is a name or a variable of `X`. -/
def Term.Within (X : Set ℕ) : Term → Prop
  | .var x => x ∈ X
  | .const _ => True

theorem sat_eq_vars {x y : ℕ} : sat I ρ (.eq (.var x) (.var y)) ↔ ρ x ≠ none ∧ ρ x = ρ y := by
  constructor
  · rintro ⟨e, h1, h2⟩
    simp only [Term.eval] at h1 h2
    simp [h1, h2]
  · rintro ⟨h1, h2⟩
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h1
    exact ⟨e, he, h2.symm.trans he⟩

/-- Every variable of the formula, free or bound, lies in `X`, and `(x, s)` lies in `W` for each quantifier over `x`
at the sort `s`. -/
def Formula.Within (X : Set ℕ) (W : Set (ℕ × σ.sort)) : Formula σ → Prop
  | .tt | .ff => True
  | .not φ => Within X W φ
  | .and φ ψ | .or φ ψ => Within X W φ ∧ Within X W ψ
  | .rel _ ts => ∀ t ∈ ts, t.Within X
  | .eq t u => t.Within X ∧ u.Within X
  | .ex x s φ | .all x s φ => (x ∈ X ∧ (x, s) ∈ W) ∧ Within X W φ

/-- The polarized formulas with variables in `X` and quantifiers from `W`. -/
def WithinVars (X : Set ℕ) (W : Set (ℕ × σ.sort)) (A B : Set σ.rel) : Set (Formula σ) :=
  {φ | φ ∈ Polarized A B ∧ φ.Within X W}

/-- The polarized formulas with variables in `X`, quantifiers from `W` and quantifier depth at most `n`. -/
def Bounded (X : Set ℕ) (W : Set (ℕ × σ.sort)) (n : ℕ) (A B : Set σ.rel) : Set (Formula σ) :=
  {φ | φ ∈ WithinVars X W A B ∧ φ.depth ≤ n}

theorem Term.within_univ (t : Term) : t.Within Set.univ := by cases t <;> trivial

theorem Formula.within_univ (φ : Formula σ) : φ.Within Set.univ Set.univ := by
  induction φ with
  | tt | ff => trivial
  | not φ ih => exact ih
  | and φ ψ ih ih' | or φ ψ ih ih' => exact ⟨ih, ih'⟩
  | rel r ts => exact fun t _ => t.within_univ
  | eq t u => exact ⟨t.within_univ, u.within_univ⟩
  | ex x s φ ih | all x s φ ih => exact ⟨⟨trivial, trivial⟩, ih⟩

theorem withinVars_univ : WithinVars Set.univ Set.univ A B = Polarized A B :=
  Set.ext fun φ => and_iff_left φ.within_univ

theorem Formula.Within.mono {X' : Set ℕ} {W' : Set (ℕ × σ.sort)} (hX : X ⊆ X')
    (hW : ∀ x ∈ X, ∀ s, (x, s) ∈ W → (x, s) ∈ W') {φ : Formula σ} (h : φ.Within X W) : φ.Within X' W' := by
  have ht {t : Term} (h : t.Within X) : t.Within X' := by
    cases t with
    | var x => exact hX h
    | const c => trivial
  induction φ with
  | tt | ff => trivial
  | not φ ih => exact ih h
  | and φ ψ ih ih' | or φ ψ ih ih' => exact ⟨ih h.1, ih' h.2⟩
  | rel r ts => exact fun t hm => ht (h t hm)
  | eq t u => exact ⟨ht h.1, ht h.2⟩
  | ex x s φ ih | all x s φ ih => exact ⟨⟨hX h.1.1, hW x h.1.1 s h.1.2⟩, ih h.2⟩

/-- Atoms at terms within `X` pass: those of symbols in `A` forward, of `B` backward, equalities both ways. -/
structure AtomsPass (X : Set ℕ) (A B : Set σ.rel) (I : Interp σ E) (J : Interp σ E') (ρ : Assign E) (ρ' : Assign E') :
    Prop where
  pos : ∀ r ∈ A, ∀ ts : List Term, (∀ t ∈ ts, t.Within X) → sat I ρ (.rel r ts) → sat J ρ' (.rel r ts)
  neg : ∀ r ∈ B, ∀ ts : List Term, (∀ t ∈ ts, t.Within X) → sat J ρ' (.rel r ts) → sat I ρ (.rel r ts)
  eq : ∀ t u : Term, t.Within X → u.Within X → (sat I ρ (.eq t u) ↔ sat J ρ' (.eq t u))

/-- The literals of `lits A B` whose terms are names or variables of `X`. -/
def litsWithin (X : Set ℕ) (A B : Set σ.rel) : Set (Lit σ) := {l | l ∈ lits A B ∧ l.atom.Within X Set.univ}

theorem over_toModal_iff (φ : Formula σ) (b : Bool) : (toModal φ b).Over (litsWithin X A B) ((X ×ˢ Set.univ) ∩ W) ↔
    φ.Within X W ∧ (∀ r ∈ φ.occ b, r ∈ A) ∧ ∀ r ∈ φ.occ !b, r ∈ B := by
  induction φ generalizing b with
  | tt | ff => cases b <;> simp [toModal, PositiveModal.Formula.Over, Formula.occ, Formula.Within]
  | not φ ih => cases b <;> simp [toModal, ih, Formula.occ, Formula.Within]
  | rel r ts | eq t u =>
    cases b <;>
      simp [toModal, PositiveModal.Formula.Over, Formula.occ, Formula.Within, litsWithin, lits, Lit.atom, and_comm]
  | and φ ψ ih ih' | or φ ψ ih ih' =>
    cases b <;>
      simp only [toModal, PositiveModal.Formula.Over, Formula.occ, Formula.Within, ih, ih', List.mem_append, or_imp,
        forall_and] <;> tauto
  | ex x s φ ih | all x s φ ih =>
    cases b <;> simp [toModal, PositiveModal.Formula.Over, Formula.occ, Formula.Within, ih, and_assoc]

theorem over_iff_mem_withinVars {φ : Formula σ} :
    Over (litsWithin X A B) ((X ×ˢ Set.univ) ∩ W) φ ↔ φ ∈ WithinVars X W A B := by
  rw [Over, over_toModal_iff]
  exact and_comm

theorem atomsPass_iff :
    (∀ l ∈ litsWithin X A B, ρ ∈ val I l → ρ' ∈ val J l) ↔ AtomsPass X A B I J ρ ρ' := by
  constructor
  · intro h
    refine ⟨fun r hr ts ht hs => ?_, fun r hr ts ht hs => by_contra fun hn => ?_, fun t u ht hu =>
      ⟨fun hs => ?_, fun hs => by_contra fun hn => ?_⟩⟩
    · exact (h (.inl (r, ts), true) ⟨hr, ht⟩ (iff_of_true hs rfl)).2 rfl
    · exact Bool.false_ne_true ((h (.inl (r, ts), false) ⟨hr, ht⟩ (iff_of_false hn Bool.false_ne_true)).1 hs)
    · exact (h (.inr (t, u), true) ⟨trivial, ht, hu⟩ (iff_of_true hs rfl)).2 rfl
    · exact Bool.false_ne_true
        ((h (.inr (t, u), false) ⟨trivial, ht, hu⟩ (iff_of_false hn Bool.false_ne_true)).1 hs)
  · rintro h ⟨⟨r, ts⟩ | ⟨t, u⟩, _ | _⟩ ⟨h1, h2⟩ hs
    · exact iff_of_false (fun hs' => Bool.false_ne_true (hs.1 (h.neg r h1 ts h2 hs'))) Bool.false_ne_true
    · exact iff_of_true (h.pos r h1 ts h2 (hs.2 rfl)) rfl
    · exact iff_of_false (fun hs' => Bool.false_ne_true (hs.1 ((h.eq t u h2.1 h2.2).2 hs'))) Bool.false_ne_true
    · exact iff_of_true ((h.eq t u h2.1 h2.2).1 (hs.2 rfl)) rfl

/-- The pair of assignments survives `n` directed rounds, over the literals in the variables of `X` and with steps that
give a variable `x` of `X` a value of a sort `s` with `(x, s)` in `W`. -/
def Survives (X : Set ℕ) (W : Set (ℕ × σ.sort)) (A B : Set σ.rel) (I : Interp σ E) (J : Interp σ E') (n : ℕ)
    (ρ : Assign E) (ρ' : Assign E') : Prop :=
  PositiveModal.Rounds (litsWithin X A B) ((X ×ˢ Set.univ) ∩ W) (assignments I) (val I) (assignments J) (val J) n ρ ρ'

theorem survives_zero : Survives X W A B I J 0 ρ ρ' ↔ AtomsPass X A B I J ρ ρ' := atomsPass_iff

theorem survives_succ {n : ℕ} : Survives X W A B I J (n + 1) ρ ρ' ↔ AtomsPass X A B I J ρ ρ' ∧
    (∀ x ∈ X, ∀ s, (x, s) ∈ W → ∀ e ∈ I.dom s, ∃ e' ∈ J.dom s,
      Survives X W A B I J n (update ρ x (some e)) (update ρ' x (some e'))) ∧
    ∀ x ∈ X, ∀ s, (x, s) ∈ W → ∀ e' ∈ J.dom s, ∃ e ∈ I.dom s,
      Survives X W A B I J n (update ρ x (some e)) (update ρ' x (some e')) := by
  refine and_congr atomsPass_iff ?_
  simp only [Prod.forall, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, and_imp, forall_and, forall_step,
    exists_step, Survives]
  exact and_congr ⟨fun h x hx s => h x s hx, fun h x s hx => h x hx s⟩
    ⟨fun h x hx s => h x s hx, fun h x s hx => h x hx s⟩

/-- **A back-and-forth system** in which the variables of `X` are used, at the sorts that `W` allows: atoms pass, and an
element given to such a variable on either side has a partner on the other. -/
structure BackForth (X : Set ℕ) (W : Set (ℕ × σ.sort)) (A B : Set σ.rel) (I : Interp σ E) (J : Interp σ E')
    (Z : Assign E → Assign E' → Prop) : Prop where
  atoms {α α'} : Z α α' → AtomsPass X A B I J α α'
  forth {α α'} : Z α α' → ∀ x ∈ X, ∀ s, (x, s) ∈ W → ∀ e ∈ I.dom s,
    ∃ e' ∈ J.dom s, Z (update α x (some e)) (update α' x (some e'))
  back {α α'} : Z α α' → ∀ x ∈ X, ∀ s, (x, s) ∈ W → ∀ e' ∈ J.dom s,
    ∃ e ∈ I.dom s, Z (update α x (some e)) (update α' x (some e'))

theorem AtomsPass.swap (h : AtomsPass X A B I J ρ ρ') : AtomsPass X B A J I ρ' ρ :=
  ⟨h.neg, h.pos, fun t u ht hu => (h.eq t u ht hu).symm⟩

theorem AtomsPass.of_copies {Y : Set ℕ} {τ : Assign E} {τ' : Assign E'} (h : AtomsPass X A B I J ρ ρ')
    (hc : ∀ y ∈ Y, (τ y = none ∧ τ' y = none) ∨ ∃ x ∈ X, τ y = ρ x ∧ τ' y = ρ' x) : AtomsPass Y A B I J τ τ' := by
  have term {t : Term} (ht : t.Within Y) (hv : t.eval I τ ≠ none ∨ t.eval J τ' ≠ none) :
      ∃ u : Term, u.Within X ∧ u.eval I ρ = t.eval I τ ∧ u.eval J ρ' = t.eval J τ' := by
    cases t with
    | const c => exact ⟨.const c, trivial, rfl, rfl⟩
    | var y =>
      rcases hc y ht with ⟨h1, h2⟩ | ⟨x, hx, h1, h2⟩
      · exact (hv.elim (· h1) (· h2)).elim
      · exact ⟨.var x, hx, h1.symm, h2.symm⟩
  have terms : ∀ {ts : List Term}, (∀ t ∈ ts, t.Within Y) → (∀ t ∈ ts, t.eval I τ ≠ none ∨ t.eval J τ' ≠ none) →
      ∃ us : List Term, (∀ u ∈ us, u.Within X) ∧ Term.evalList I ρ us = Term.evalList I τ ts ∧
        Term.evalList J ρ' us = Term.evalList J τ' ts := by
    intro ts
    induction ts with
    | nil => exact fun _ _ => ⟨[], by simp, rfl, rfl⟩
    | cons t ts ih =>
      intro ht hv
      obtain ⟨u, h1, h2, h3⟩ := term (ht t (List.mem_cons_self ..)) (hv t (List.mem_cons_self ..))
      obtain ⟨us, h4, h5, h6⟩ := ih (fun u hu => ht u (List.mem_cons_of_mem _ hu))
        fun u hu => hv u (List.mem_cons_of_mem _ hu)
      exact ⟨u :: us, by simpa using ⟨h1, h4⟩, by simp only [Term.evalList, h2, h5],
        by simp only [Term.evalList, h3, h6]⟩
  refine ⟨fun r hr ts ht => ?_, fun r hr ts ht => ?_, fun t u ht hu => ?_⟩
  · rintro ⟨es, hes, hs⟩
    obtain ⟨us, h1, h2, h3⟩ := terms ht fun t hm => .inl (by obtain ⟨v, hv⟩ := eval_of_evalList hes hm; simp [hv])
    have := h.pos r hr us h1
    simp only [sat, h2, h3] at this
    exact this ⟨es, hes, hs⟩
  · rintro ⟨es, hes, hs⟩
    obtain ⟨us, h1, h2, h3⟩ := terms ht fun t hm => .inr (by obtain ⟨v, hv⟩ := eval_of_evalList hes hm; simp [hv])
    have := h.neg r hr us h1
    simp only [sat, h2, h3] at this
    exact this ⟨es, hes, hs⟩
  · have key (hv : t.eval I τ ≠ none ∨ t.eval J τ' ≠ none) (hv' : u.eval I τ ≠ none ∨ u.eval J τ' ≠ none) :
        sat I τ (.eq t u) ↔ sat J τ' (.eq t u) := by
      obtain ⟨t', h1, h2, h3⟩ := term ht hv
      obtain ⟨u', h4, h5, h6⟩ := term hu hv'
      have := h.eq t' u' h1 h4
      simpa only [sat, h2, h3, h5, h6] using this
    constructor
    · rintro ⟨e, he, he'⟩
      exact (key (.inl (by simp [he])) (.inl (by simp [he']))).1 ⟨e, he, he'⟩
    · rintro ⟨e, he, he'⟩
      exact (key (.inr (by simp [he])) (.inr (by simp [he']))).2 ⟨e, he, he'⟩

theorem Survives.atoms {n : ℕ} (h : Survives X W A B I J n ρ ρ') : AtomsPass X A B I J ρ ρ' :=
  atomsPass_iff.1 (PositiveModal.Rounds.lits h)

theorem Survives.of_succ : ∀ {n : ℕ} {ρ : Assign E} {ρ' : Assign E'},
    Survives X W A B I J (n + 1) ρ ρ' → Survives X W A B I J n ρ ρ'
  | 0, _, _, h => survives_zero.2 h.atoms
  | _ + 1, _, _, h =>
    let ⟨h0, h1, h2⟩ := survives_succ.1 h
    survives_succ.2 ⟨h0, fun x hx s hw e he => (h1 x hx s hw e he).imp fun _ h => ⟨h.1, h.2.of_succ⟩,
      fun x hx s hw e he => (h2 x hx s hw e he).imp fun _ h => ⟨h.1, h.2.of_succ⟩⟩

theorem survives_antitone : Antitone fun n => Survives X W A B I J n ρ ρ' :=
  antitone_nat_of_succ_le fun _ => Survives.of_succ

theorem Survives.swap : ∀ {n : ℕ} {ρ : Assign E} {ρ' : Assign E'},
    Survives X W A B I J n ρ ρ' → Survives X W B A J I n ρ' ρ
  | 0, _, _, h => survives_zero.2 h.atoms.swap
  | _ + 1, _, _, h =>
    let ⟨h0, h1, h2⟩ := survives_succ.1 h
    survives_succ.2 ⟨h0.swap, fun x hx s hw e he => (h2 x hx s hw e he).imp fun _ h => ⟨h.1, h.2.swap⟩,
      fun x hx s hw e he => (h1 x hx s hw e he).imp fun _ h => ⟨h.1, h.2.swap⟩⟩

theorem Survives.mono {W' : Set (ℕ × σ.sort)}
    (hW : ∀ x ∈ X, ∀ s, (x, s) ∈ W' → (I.dom s).Nonempty ∨ (J.dom s).Nonempty → (x, s) ∈ W) :
    ∀ {n : ℕ} {ρ : Assign E} {ρ' : Assign E'}, Survives X W A B I J n ρ ρ' → Survives X W' A B I J n ρ ρ'
  | 0, _, _, h => survives_zero.2 h.atoms
  | _ + 1, _, _, h =>
    let ⟨h0, h1, h2⟩ := survives_succ.1 h
    survives_succ.2 ⟨h0,
      fun x hx s hw e he => (h1 x hx s (hW x hx s hw (.inl ⟨e, he⟩)) e he).imp fun _ h => ⟨h.1, h.2.mono hW⟩,
      fun x hx s hw e he => (h2 x hx s (hW x hx s hw (.inr ⟨e, he⟩)) e he).imp fun _ h => ⟨h.1, h.2.mono hW⟩⟩

theorem BackForth.swap {Z : Assign E → Assign E' → Prop} (hZ : BackForth X W A B I J Z) :
    BackForth X W B A J I fun ρ' ρ => Z ρ ρ' :=
  ⟨fun h => (hZ.atoms h).swap, hZ.back, hZ.forth⟩

theorem BackForth.survives {Z : Assign E → Assign E' → Prop} (hZ : BackForth X W A B I J Z) :
    ∀ (n : ℕ) {ρ : Assign E} {ρ' : Assign E'}, Z ρ ρ' → Survives X W A B I J n ρ ρ'
  | 0, _, _, h => survives_zero.2 (hZ.atoms h)
  | n + 1, _, _, h => survives_succ.2 ⟨hZ.atoms h,
      fun x hx s hw e he => (hZ.forth h x hx s hw e he).imp fun _ h => ⟨h.1, hZ.survives n h.2⟩,
      fun x hx s hw e he => (hZ.back h x hx s hw e he).imp fun _ h => ⟨h.1, hZ.survives n h.2⟩⟩

theorem not_mem_bounded {n : ℕ} {φ : Formula σ} : .not φ ∈ Bounded X W n A B ↔ φ ∈ Bounded X W n B A :=
  and_congr_left fun _ => and_congr_left fun _ => not_mem_polarized

theorem and_mem_bounded {n : ℕ} {φ ψ : Formula σ} :
    .and φ ψ ∈ Bounded X W n A B ↔ φ ∈ Bounded X W n A B ∧ ψ ∈ Bounded X W n A B := by
  simp only [Bounded, WithinVars, Set.mem_setOf_eq, and_mem_polarized, Formula.Within, Formula.depth, max_le_iff]
  tauto

theorem Survives.carries {n : ℕ} (h : Survives X W A B I J n ρ ρ') : Carries (Bounded X W n A B) I ρ J ρ' :=
  fun φ hφ => by
    simpa [holds_toModal] using
      PositiveModal.Rounds.holds (over_iff_mem_withinVars.2 hφ.1) ((depth_toModal φ true).trans_le hφ.2) h

theorem carries_bounded_swap {n : ℕ} (h : Carries (Bounded X W n A B) I ρ J ρ') :
    Carries (Bounded X W n B A) J ρ' I ρ :=
  h.symm fun _ => not_mem_bounded.2

theorem atomsPass_of_carries {n : ℕ} (h : Carries (Bounded X W n A B) I ρ J ρ') : AtomsPass X A B I J ρ ρ' where
  pos r hr ts ht := h _ ⟨⟨⟨by simpa [Formula.occ] using hr, by simp [Formula.occ]⟩, ht⟩, Nat.zero_le _⟩
  neg r hr ts ht := carries_bounded_swap h _
    ⟨⟨⟨by simpa [Formula.occ] using hr, by simp [Formula.occ]⟩, ht⟩, Nat.zero_le _⟩
  eq t u ht hu := ⟨h _ ⟨⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, ht, hu⟩, Nat.zero_le _⟩,
    carries_bounded_swap h _ ⟨⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, ht, hu⟩, Nat.zero_le _⟩⟩

theorem exists_partner_bounded {n : ℕ} (hJ : ∀ s, (J.dom s).Finite) (h : Carries (Bounded X W (n + 1) A B) I ρ J ρ')
    {x : ℕ} (hx : x ∈ X) {s : σ.sort} (hw : (x, s) ∈ W) {e : E} (he : e ∈ I.dom s) :
    ∃ e' ∈ J.dom s, Carries (Bounded X W n A B) I (update ρ x (some e)) J (update ρ' x (some e')) := by
  by_contra hn
  push Not at hn
  obtain ⟨φ, hφ, hs, hns⟩ := exists_separating (C := Bounded X W n A B) (I := I) (J := J)
    ⟨⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, trivial⟩, Nat.zero_le _⟩
    (fun φ h ψ h' => and_mem_bounded.2 ⟨h, h'⟩)
    ((hJ s).image fun e' => update ρ' x (some e')) (by simpa using hn)
  obtain ⟨e', he', hs'⟩ := h (.ex x s φ) ⟨⟨hφ.1.1, ⟨hx, hw⟩, hφ.1.2⟩, Nat.succ_le_succ hφ.2⟩ ⟨e, he, hs⟩
  exact hns _ ⟨e', he', rfl⟩ hs'

theorem survives_of_carries (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite) :
    ∀ {n : ℕ} {ρ : Assign E} {ρ' : Assign E'}, Carries (Bounded X W n A B) I ρ J ρ' → Survives X W A B I J n ρ ρ'
  | 0, _, _, h => survives_zero.2 (atomsPass_of_carries h)
  | _ + 1, _, _, h => survives_succ.2 ⟨atomsPass_of_carries h,
      fun _ hx _ hw _ he => (exists_partner_bounded hJ h hx hw he).imp fun _ h => ⟨h.1, survives_of_carries hI hJ h.2⟩,
      fun _ hx _ hw _ he => (exists_partner_bounded hI (carries_bounded_swap h) hx hw he).imp fun _ h =>
        ⟨h.1, survives_of_carries hI hJ (carries_bounded_swap h.2)⟩⟩

theorem carries_bounded_iff (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite) {n : ℕ} :
    Carries (Bounded X W n A B) I ρ J ρ' ↔ Survives X W A B I J n ρ ρ' :=
  ⟨survives_of_carries hI hJ, Survives.carries⟩

/-! ## No bound on the depth -/

theorem carries_withinVars_iff_forall :
    Carries (WithinVars X W A B) I ρ J ρ' ↔ ∀ n, Carries (Bounded X W n A B) I ρ J ρ' :=
  ⟨fun h _ φ hφ => h φ hφ.1, fun h φ hφ => h φ.depth φ ⟨hφ, le_rfl⟩⟩

theorem BackForth.carries {Z : Assign E → Assign E' → Prop} (hZ : BackForth X W A B I J Z) (h : Z ρ ρ') :
    Carries (WithinVars X W A B) I ρ J ρ' :=
  carries_withinVars_iff_forall.2 fun n => (hZ.survives n h).carries

theorem survives_all_backForth (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite) :
    BackForth X W A B I J fun ρ ρ' => ∀ n, Survives X W A B I J n ρ ρ' := by
  have pick {F : Type} {D : Set F} (hD : D.Finite) {P : ℕ → F → Prop} (hP : ∀ f, Antitone fun n => P n f)
      (h : ∀ n, ∃ f ∈ D, P n f) : ∃ f ∈ D, ∀ n, P n f := by
    by_contra hn
    push Not at hn
    choose! m hm using hn
    obtain ⟨N, hN⟩ := (hD.image m).bddAbove
    obtain ⟨f, hf, hP'⟩ := h N
    exact hm f hf (hP f (hN ⟨f, hf, rfl⟩) hP')
  exact ⟨fun h => (h 0).atoms,
    fun h x hx s hw e he => pick (hJ s) (fun _ => survives_antitone) fun n =>
      (survives_succ.1 (h (n + 1))).2.1 x hx s hw e he,
    fun h x hx s hw e he => pick (hI s) (fun _ => survives_antitone) fun n =>
      (survives_succ.1 (h (n + 1))).2.2 x hx s hw e he⟩

theorem carries_within_iff (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite) :
    Carries (WithinVars X W A B) I ρ J ρ' ↔ ∃ Z, BackForth X W A B I J Z ∧ Z ρ ρ' := by
  exact ⟨fun h => ⟨_, survives_all_backForth hI hJ, fun n =>
    survives_of_carries hI hJ (carries_withinVars_iff_forall.1 h n)⟩, fun ⟨_, hZ, h⟩ => hZ.carries h⟩

/-! ## The number of positions bounds the depth -/

theorem Term.eval_congr_within {τ : Assign E} (h : ∀ x ∈ X, ρ x = τ x) {t : Term} (ht : t.Within X) :
    t.eval I ρ = t.eval I τ := by
  cases t with
  | var x => exact h x ht
  | const c => rfl

theorem Term.evalList_congr_within {τ : Assign E} (h : ∀ x ∈ X, ρ x = τ x) :
    ∀ {ts : List Term}, (∀ t ∈ ts, t.Within X) → Term.evalList I ρ ts = Term.evalList I τ ts
  | [], _ => rfl
  | t :: ts, ht => by
    rw [Term.evalList, Term.evalList, Term.eval_congr_within h (ht t (List.mem_cons_self ..)),
      Term.evalList_congr_within h fun u hu => ht u (List.mem_cons_of_mem _ hu)]

theorem AtomsPass.congr {τ : Assign E} {τ' : Assign E'} (h : ∀ x ∈ X, ρ x = τ x) (h' : ∀ x ∈ X, ρ' x = τ' x)
    (ha : AtomsPass X A B I J ρ ρ') : AtomsPass X A B I J τ τ' :=
  ha.of_copies fun y hy => .inr ⟨y, hy, (h y hy).symm, (h' y hy).symm⟩

theorem Survives.congr : ∀ {n : ℕ} {ρ τ : Assign E} {ρ' τ' : Assign E'}, (∀ x ∈ X, ρ x = τ x) →
    (∀ x ∈ X, ρ' x = τ' x) → Survives X W A B I J n ρ ρ' → Survives X W A B I J n τ τ'
  | 0, _, _, _, _, h, h', hs => survives_zero.2 (hs.atoms.congr h h')
  | n + 1, ρ, τ, ρ', τ', h, h', hs => by
    have up {F : Type} {α β : Assign F} (h : ∀ x ∈ X, α x = β x) (y : ℕ) (v : Option F) :
        ∀ x ∈ X, update α y v x = update β y v x := fun x hx => by
      by_cases hy : x = y
      · subst hy; simp
      · rw [update_of_ne hy, update_of_ne hy, h x hx]
    obtain ⟨h0, h1, h2⟩ := survives_succ.1 hs
    exact survives_succ.2 ⟨h0.congr h h',
      fun x hx s hw e he => (h1 x hx s hw e he).imp fun _ k => ⟨k.1, k.2.congr (up h _ _) (up h' _ _)⟩,
      fun x hx s hw e he => (h2 x hx s hw e he).imp fun _ k => ⟨k.1, k.2.congr (up h _ _) (up h' _ _)⟩⟩

theorem survives_all_of_card {D : Set E} {D' : Set E'} (hD : D.Finite) (hD' : D'.Finite) (hI : ∀ s, I.dom s ⊆ D)
    (hJ : ∀ s, J.dom s ⊆ D') (hX : X.Finite) (hρ : ∀ x ∈ X, ∀ e ∈ ρ x, e ∈ D) (hρ' : ∀ x ∈ X, ∀ e ∈ ρ' x, e ∈ D')
    {N : ℕ} (hN : ((D.ncard + 1) * (D'.ncard + 1)) ^ X.ncard ≤ N) (h : Survives X W A B I J N ρ ρ') (n : ℕ) :
    Survives X W A B I J n ρ ρ' := by
  classical
  have := hX.to_subtype
  have := hD.to_subtype
  have := hD'.to_subtype
  let ext {F : Type} {G : Set F} (p : X → Option G) : Assign F :=
    fun x => if hx : x ∈ X then (p ⟨x, hx⟩).map Subtype.val else none
  have ext_mem {F : Type} {G : Set F} (p : X → Option G) : ∀ x ∈ X, ∀ e ∈ ext p x, e ∈ G := fun x hx e he => by
    simp only [ext, hx, dif_pos, Option.mem_def, Option.map_eq_some_iff] at he
    obtain ⟨g, -, rfl⟩ := he
    exact g.2
  have lift {F : Type} {G : Set F} {τ : Assign F} (hτ : ∀ x ∈ X, ∀ e ∈ τ x, e ∈ G) :
      ∃ p : X → Option G, ∀ x ∈ X, τ x = ext p x := by
    have (x : X) : ∃ o : Option G, τ x = o.map Subtype.val := by
      cases hx : τ x with
      | none => exact ⟨none, rfl⟩
      | some e => exact ⟨some ⟨e, hτ x x.2 e hx⟩, rfl⟩
    choose p hp using this
    exact ⟨p, fun x hx => by simp only [ext, hx, dif_pos]; exact hp ⟨x, hx⟩⟩
  let S (n : ℕ) : Set (X → Option D × Option D') :=
    {p | Survives X W A B I J n (ext fun x => (p x).1) (ext fun x => (p x).2)}
  have pass {a b : ℕ} (hab : S a ⊆ S b) {τ : Assign E} {τ' : Assign E'} (hτ : ∀ x ∈ X, ∀ e ∈ τ x, e ∈ D)
      (hτ' : ∀ x ∈ X, ∀ e ∈ τ' x, e ∈ D') (hs : Survives X W A B I J a τ τ') : Survives X W A B I J b τ τ' := by
    obtain ⟨p, hp⟩ := lift hτ
    obtain ⟨p', hp'⟩ := lift hτ'
    have : (fun x => (p x, p' x)) ∈ S b := hab (hs.congr hp hp')
    exact Survives.congr (fun x hx => (hp x hx).symm) (fun x hx => (hp' x hx).symm) this
  have anti : Antitone S := antitone_nat_of_succ_le fun _ _ => Survives.of_succ
  have hcard : Nat.card (X → Option D × Option D') = ((D.ncard + 1) * (D'.ncard + 1)) ^ X.ncard := by
    rw [Nat.card_fun, Nat.card_prod, Finite.card_option, Finite.card_option]; rfl
  obtain ⟨m, hm, hS⟩ : ∃ m ≤ N, S m = S (m + 1) := by
    by_contra hn
    push Not at hn
    have key : ∀ m ≤ N + 1, (S m).ncard + m ≤ N := by
      intro m
      induction m with
      | zero => exact fun _ => (Set.ncard_le_card _).trans (hcard.trans_le hN)
      | succ m ih =>
        intro hm
        have : (S (m + 1)).ncard < (S m).ncard :=
          Set.ncard_lt_ncard ((anti m.le_succ).lt_of_ne (hn m (by omega)).symm)
        have := ih (by omega)
        omega
    have := key (N + 1) le_rfl
    omega
  have up {F : Type} {G : Set F} {τ : Assign F} (hτ : ∀ x ∈ X, ∀ e ∈ τ x, e ∈ G) (y : ℕ) {f : F} (hf : f ∈ G) :
      ∀ x ∈ X, ∀ e ∈ update τ y (some f) x, e ∈ G := fun x hx e he => by
    by_cases hy : x = y
    · subst hy
      obtain rfl : f = e := by simpa using he
      exact hf
    · exact hτ x hx e (by rwa [update_of_ne hy] at he)
  have step {a b : ℕ} (hab : S a ⊆ S b) : S (a + 1) ⊆ S (b + 1) := fun p hp =>
    have v := ext_mem fun x => (p x).1
    have v' := ext_mem fun x => (p x).2
    have ⟨h0, h1, h2⟩ := survives_succ.1 hp
    survives_succ.2 ⟨h0,
      fun x hx s hw e he => (h1 x hx s hw e he).imp fun _ k =>
        ⟨k.1, pass hab (up v x (hI s he)) (up v' x (hJ s k.1)) k.2⟩,
      fun x hx s hw e he => (h2 x hx s hw e he).imp fun _ k =>
        ⟨k.1, pass hab (up v x (hI s k.1)) (up v' x (hJ s he)) k.2⟩⟩
  have stable : ∀ k, S m ⊆ S (m + k) := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact hS.subset.trans (step ih)
  exact pass (((anti hm).trans (stable n)).trans (anti (Nat.le_add_left n m))) hρ hρ' h

theorem carries_within_of_bounded {D : Set E} {D' : Set E'} (hD : D.Finite) (hD' : D'.Finite)
    (hI : ∀ s, I.dom s ⊆ D) (hJ : ∀ s, J.dom s ⊆ D') (hX : X.Finite) (hρ : ∀ x ∈ X, ∀ e ∈ ρ x, e ∈ D)
    (hρ' : ∀ x ∈ X, ∀ e ∈ ρ' x, e ∈ D') {N : ℕ} (hN : ((D.ncard + 1) * (D'.ncard + 1)) ^ X.ncard ≤ N)
    (h : Carries (Bounded X W N A B) I ρ J ρ') : Carries (WithinVars X W A B) I ρ J ρ' :=
  carries_withinVars_iff_forall.2 fun n => (survives_all_of_card hD hD' hI hJ hX hρ hρ' hN
    (survives_of_carries (fun s => hD.subset (hI s)) (fun s => hD'.subset (hJ s)) h) n).carries

end Cascade.Language
