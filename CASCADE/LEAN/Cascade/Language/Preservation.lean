import Cascade.Language.Basic
import Cascade.Bracket

/-!
# Cascade.Language.Preservation — what transport between interpretations preserves

Which questions survive which identification of situations depends on the language.  Three maps
between interpretations are distinguished:

* an **isomorphism** (`Iso`): a bijection of elements carrying domains, denotations and relation
  extents exactly.  *Every* formula is preserved and reflected (`Iso.sat_iff`): renaming the
  elements of a situation changes no answer of any question (`Iso.answer_eq`).
* a **homomorphism** (`Hom`): a map of elements carrying domains, denotations and relation extents
  forward.  The positive existential formulas — built from atoms, equality, `and`, `or` and `ex`
  (`Formula.PosEx`) — are carried forward (`Hom.sat_of_posEx`).  This is the easy direction of the
  classical preservation theorem; the converse (every formula preserved by all homomorphisms is
  equivalent to a positive existential one) is not proved here.
* **homomorphic equivalence** (homomorphisms both ways): positive existential questions receive
  equal answers (`posEx_answer_eq_of_homEquiv`), even when the two situations are not isomorphic.

**Isolated additions.**  Adding to a sort with a nonempty domain an element that no constant denotes
and no relation holds of gives a homomorphically equivalent interpretation
(`Interp.addIsolated_homEquiv`), so no positive existential question sees it; a counting question
does (`isolated_addition_counted`).  Agreement on positive existential questions is therefore
strictly weaker than agreement on all questions.

**Extremal decision.**  If a family contains a member `B` that maps homomorphically into every
member, and a member `T` into which every member maps, then a positive existential sentence holds
throughout the family iff it holds in `B`, and somewhere in the family iff it holds in `T`
(`extremal_decision`).  The verdict of a positive existential question without presupposition is
computed from these two evaluations (`extremal_verdict`), whether the family is finite or not.
This is the bracket theorem (`Cascade.Bracket.decides`) for the **homomorphism preorder** `HomLE`,
along which every positive existential sentence is monotone (`posEx_mono`); its sharp form needs
`B` and `T` only homomorphically equivalent to a least and a greatest member
(`extremal_exists_iff`, `extremal_forall_iff`).
-/

namespace Cascade.Language

variable {σ : Signature} {E E' E'' : Type}

/-! ## Positive existential formulas -/

/-- Positive existential formulas: no negation and no universal quantifier. -/
def Formula.PosEx : Formula σ → Prop
  | .tt | .ff => True
  | .and φ ψ | .or φ ψ => Formula.PosEx φ ∧ Formula.PosEx ψ
  | .rel _ _ | .eq _ _ => True
  | .ex _ _ φ => Formula.PosEx φ
  | .not _ | .all _ _ _ => False

/-- The executable test for positive existential formulas. -/
def Formula.isPosEx : Formula σ → Bool
  | .tt | .ff => true
  | .and φ ψ | .or φ ψ => Formula.isPosEx φ && Formula.isPosEx ψ
  | .rel _ _ | .eq _ _ => true
  | .ex _ _ φ => Formula.isPosEx φ
  | .not _ | .all _ _ _ => false

theorem Formula.isPosEx_iff : ∀ φ : Formula σ, φ.isPosEx = true ↔ φ.PosEx
  | .tt | .ff | .rel _ _ | .eq _ _ => by simp [isPosEx, PosEx]
  | .not _ | .all _ _ _ => by simp [isPosEx, PosEx]
  | .and φ ψ | .or φ ψ => by simp [isPosEx, PosEx, isPosEx_iff φ, isPosEx_iff ψ]
  | .ex _ _ φ => by simp [isPosEx, PosEx, isPosEx_iff φ]

/-- A transported assignment. -/
def mapAssign (f : E → E') (ρ : Assign E) : Assign E' := fun x => (ρ x).map f

theorem mapAssign_update (f : E → E') (ρ : Assign E) (x : ℕ) (e : E) :
    mapAssign f (Function.update ρ x (some e)) = Function.update (mapAssign f ρ) x (some (f e)) := by
  funext y
  by_cases h : y = x
  · subst h; simp [mapAssign]
  · simp [mapAssign, Function.update_of_ne h]

@[simp] theorem mapAssign_empty (f : E → E') : mapAssign f (Assign.empty : Assign E) = Assign.empty := by
  funext x; rfl

/-! ## Homomorphisms -/

/-- **A homomorphism** of interpretations. -/
structure Hom (I : Interp σ E) (J : Interp σ E') where
  toFun : E → E'
  dom : ∀ s e, e ∈ I.dom s → toFun e ∈ J.dom s
  const : ∀ c e, I.const c = some e → J.const c = some (toFun e)
  holds : ∀ r es, I.holds r es → J.holds r (es.map toFun)

namespace Hom
variable {I : Interp σ E} {J : Interp σ E'}

theorem eval_some (h : Hom I J) {ρ : Assign E} {e : E} :
    ∀ {t : Term}, t.eval I ρ = some e → t.eval J (mapAssign h.toFun ρ) = some (h.toFun e)
  | .var x, ht => by
    show Option.map _ (ρ x) = _
    rw [show ρ x = some e from ht]; rfl
  | .const c, ht => h.const c e ht

theorem evalList_some (h : Hom I J) {ρ : Assign E} :
    ∀ {ts : List Term} {es : List E}, Term.evalList I ρ ts = some es →
      Term.evalList J (mapAssign h.toFun ρ) ts = some (es.map h.toFun)
  | ts, es, hts => by
    rw [evalList_eq_some_iff] at hts ⊢
    induction hts with
    | nil => exact List.Forall₂.nil
    | cons h1 _ ih => exact List.Forall₂.cons (h.eval_some h1) ih

/-- **Homomorphisms carry positive existential formulas forward.** -/
theorem sat_of_posEx (h : Hom I J) : ∀ (φ : Formula σ) (ρ : Assign E), φ.PosEx →
    sat I ρ φ → sat J (mapAssign h.toFun ρ) φ
  | .tt, _, _, _ => trivial
  | .ff, _, _, hs => hs.elim
  | .and φ ψ, ρ, ⟨p1, p2⟩, ⟨s1, s2⟩ => ⟨h.sat_of_posEx φ ρ p1 s1, h.sat_of_posEx ψ ρ p2 s2⟩
  | .or φ ψ, ρ, ⟨p1, p2⟩, hs => hs.elim (fun s => Or.inl (h.sat_of_posEx φ ρ p1 s))
      (fun s => Or.inr (h.sat_of_posEx ψ ρ p2 s))
  | .rel r ts, ρ, _, ⟨es, hes, hr⟩ => ⟨es.map h.toFun, h.evalList_some hes, h.holds r es hr⟩
  | .eq t u, ρ, _, ⟨e, ht, hu⟩ => ⟨h.toFun e, h.eval_some ht, h.eval_some hu⟩
  | .ex x s φ, ρ, p, ⟨e, he, hs⟩ => ⟨h.toFun e, h.dom s e he, by
      rw [← mapAssign_update]; exact h.sat_of_posEx φ _ p hs⟩
  | .not _, _, p, _ => p.elim
  | .all _ _ _, _, p, _ => p.elim

/-- Sentences: positive existential sentences true in `I` are true in `J`. -/
theorem sentence_of_posEx (h : Hom I J) {φ : Formula σ} (hφ : φ.PosEx)
    (hs : sat I Assign.empty φ) : sat J Assign.empty φ := by
  simpa using h.sat_of_posEx φ Assign.empty hφ hs

/-- The identity homomorphism. -/
def id (I : Interp σ E) : Hom I I := ⟨fun e => e, fun _ _ h => h, fun _ _ h => h, fun r es h => by
  simpa using h⟩

/-- Composition of homomorphisms. -/
def comp {K : Interp σ E''} (g : Hom J K) (f : Hom I J) : Hom I K where
  toFun := g.toFun ∘ f.toFun
  dom s e he := g.dom s _ (f.dom s e he)
  const c e he := g.const c _ (f.const c e he)
  holds r es he := by simpa [List.map_map] using g.holds r _ (f.holds r es he)

end Hom

/-- A positive existential polar question: presupposition and body are positive existential. -/
def Question.PosEx (q : Question σ) : Prop := q.presup.PosEx ∧ q.body.PosEx

/-- **Homomorphic equivalence** of two interpretations. -/
def HomEquiv (I : Interp σ E) (J : Interp σ E') : Prop := Nonempty (Hom I J) ∧ Nonempty (Hom J I)

theorem posEx_sat_iff_of_homEquiv {I : Interp σ E} {J : Interp σ E'} (h : HomEquiv I J)
    {φ : Formula σ} (hφ : φ.PosEx) : sat I Assign.empty φ ↔ sat J Assign.empty φ :=
  ⟨h.1.some.sentence_of_posEx hφ, h.2.some.sentence_of_posEx hφ⟩

/-- **Homomorphically equivalent interpretations answer positive existential questions alike.** -/
theorem posEx_answer_eq_of_homEquiv {I : Interp σ E} {J : Interp σ E'} (h : HomEquiv I J)
    {q : Question σ} (hq : q.PosEx) : q.answer I = q.answer J := by
  unfold Question.answer
  rw [posEx_sat_iff_of_homEquiv h hq.1, posEx_sat_iff_of_homEquiv h hq.2]

/-! ## Isomorphisms -/

/-- **An isomorphism** of interpretations: a bijection of elements carrying domains, denotations
and relation extents exactly. -/
structure Iso (I : Interp σ E) (J : Interp σ E') where
  equiv : E ≃ E'
  dom_iff : ∀ s e, equiv e ∈ J.dom s ↔ e ∈ I.dom s
  const_eq : ∀ c, J.const c = (I.const c).map equiv
  holds_iff : ∀ r es, J.holds r (es.map equiv) ↔ I.holds r es

namespace Iso
variable {I : Interp σ E} {J : Interp σ E'}

theorem eval_eq (h : Iso I J) (ρ : Assign E) : ∀ t : Term,
    t.eval J (mapAssign h.equiv ρ) = (t.eval I ρ).map h.equiv
  | .var _ => rfl
  | .const c => h.const_eq c

theorem evalList_eq (h : Iso I J) (ρ : Assign E) : ∀ ts : List Term,
    Term.evalList J (mapAssign h.equiv ρ) ts = (Term.evalList I ρ ts).map (List.map h.equiv)
  | [] => rfl
  | t :: ts => by
    simp only [Term.evalList, h.eval_eq ρ t, h.evalList_eq ρ ts]
    cases t.eval I ρ <;> cases Term.evalList I ρ ts <;> rfl

/-- **Isomorphisms preserve and reflect every formula.** -/
theorem sat_iff (h : Iso I J) : ∀ (φ : Formula σ) (ρ : Assign E),
    sat J (mapAssign h.equiv ρ) φ ↔ sat I ρ φ
  | .tt, _ | .ff, _ => Iff.rfl
  | .not φ, ρ => not_congr (h.sat_iff φ ρ)
  | .and φ ψ, ρ => and_congr (h.sat_iff φ ρ) (h.sat_iff ψ ρ)
  | .or φ ψ, ρ => or_congr (h.sat_iff φ ρ) (h.sat_iff ψ ρ)
  | .rel r ts, ρ => by
    simp only [sat, h.evalList_eq ρ ts]
    constructor
    · rintro ⟨es', hes', hr⟩
      cases hl : Term.evalList I ρ ts with
      | none => rw [hl] at hes'; cases hes'
      | some es =>
        rw [hl] at hes'; cases hes'
        exact ⟨es, rfl, (h.holds_iff r es).1 hr⟩
    · rintro ⟨es, hes, hr⟩
      exact ⟨es.map h.equiv, by rw [hes]; rfl, (h.holds_iff r es).2 hr⟩
  | .eq t u, ρ => by
    simp only [sat, h.eval_eq ρ t, h.eval_eq ρ u]
    constructor
    · rintro ⟨e', ht, hu⟩
      cases ht' : t.eval I ρ with
      | none => rw [ht'] at ht; cases ht
      | some a =>
        cases hu' : u.eval I ρ with
        | none => rw [hu'] at hu; cases hu
        | some b =>
          rw [ht'] at ht; rw [hu'] at hu
          simp only [Option.map_some, Option.some.injEq] at ht hu
          exact ⟨a, rfl, by rw [h.equiv.injective (ht.trans hu.symm)]⟩
    · rintro ⟨e, ht, hu⟩
      exact ⟨h.equiv e, by rw [ht]; rfl, by rw [hu]; rfl⟩
  | .ex x s φ, ρ => by
    simp only [sat]
    constructor
    · rintro ⟨e', he', hs⟩
      refine ⟨h.equiv.symm e', (h.dom_iff s _).1 (by simpa using he'), ?_⟩
      rw [← h.sat_iff φ, mapAssign_update]; simpa using hs
    · rintro ⟨e, he, hs⟩
      exact ⟨h.equiv e, (h.dom_iff s e).2 he, by rw [← mapAssign_update]; exact (h.sat_iff φ _).2 hs⟩
  | .all x s φ, ρ => by
    simp only [sat]
    constructor
    · intro hall e he
      have := hall (h.equiv e) ((h.dom_iff s e).2 he)
      rw [← mapAssign_update] at this; exact (h.sat_iff φ _).1 this
    · intro hall e' he'
      have := hall (h.equiv.symm e') ((h.dom_iff s _).1 (by simpa using he'))
      rw [← h.sat_iff φ, mapAssign_update] at this; simpa using this

/-- **Isomorphic interpretations answer every question alike.** -/
theorem answer_eq (h : Iso I J) (q : Question σ) : q.answer J = q.answer I := by
  unfold Question.answer
  have hp := h.sat_iff q.presup Assign.empty
  have hb := h.sat_iff q.body Assign.empty
  simp only [mapAssign_empty] at hp hb
  rw [hp, hb]

/-- An isomorphism gives homomorphisms both ways. -/
def toHom (h : Iso I J) : Hom I J where
  toFun := h.equiv
  dom s e he := (h.dom_iff s e).2 he
  const c e he := by rw [h.const_eq, he]; rfl
  holds r es he := (h.holds_iff r es).2 he

theorem homEquiv (h : Iso I J) : HomEquiv I J := by
  refine ⟨⟨h.toHom⟩, ⟨{ toFun := h.equiv.symm, dom := ?_, const := ?_, holds := ?_ }⟩⟩
  · intro s e he; rw [← h.dom_iff]; simpa using he
  · intro c e he
    rw [h.const_eq] at he
    cases hc : I.const c with
    | none => rw [hc] at he; cases he
    | some a => rw [hc] at he; simp only [Option.map_some, Option.some.injEq] at he; subst he; simp
  · intro r es he
    rw [← h.holds_iff]; simpa [List.map_map] using he

end Iso

/-! ## Isolated additions -/

/-- Add one element to sort `s₀` that no constant denotes and no relation holds of. -/
def Interp.addIsolated (I : Interp σ E) (s₀ : σ.sort) : Interp σ (Option E) where
  dom s := {x | (∃ e ∈ I.dom s, x = some e) ∨ (x = none ∧ s = s₀)}
  const c := (I.const c).map some
  holds r xs := ∃ es, xs = es.map some ∧ I.holds r es

/-- **An isolated addition to an inhabited sort is a homomorphic equivalence.** -/
theorem Interp.addIsolated_homEquiv (I : Interp σ E) (s₀ : σ.sort) {e₀ : E} (h₀ : e₀ ∈ I.dom s₀) :
    HomEquiv I (I.addIsolated s₀) := by
  refine ⟨⟨{ toFun := some, dom := ?_, const := ?_, holds := ?_ }⟩,
    ⟨{ toFun := fun x => x.getD e₀, dom := ?_, const := ?_, holds := ?_ }⟩⟩
  · intro s e he; exact Or.inl ⟨e, he, rfl⟩
  · intro c e he; simp [Interp.addIsolated, he]
  · intro r es he; exact ⟨es, rfl, he⟩
  · rintro s x (⟨e, he, rfl⟩ | ⟨rfl, rfl⟩)
    · exact he
    · exact h₀
  · intro c x hx
    simp only [Interp.addIsolated] at hx
    cases hc : I.const c with
    | none => rw [hc] at hx; cases hx
    | some a => rw [hc] at hx; simp only [Option.map_some, Option.some.injEq] at hx; subst hx; simp
  · rintro r xs ⟨es, rfl, he⟩
    simpa [List.map_map] using he

/-- The one-sort signature with no relation symbols. -/
def bareSig : Signature := ⟨Unit, Empty, Empty.elim⟩

/-- The interpretation with exactly one element. -/
def oneElement : Interp bareSig Unit := ⟨fun _ => Set.univ, fun _ => none, fun r => r.elim⟩

/-- "There are two distinct elements" — a counting sentence. -/
def twoDistinct : Formula bareSig := .ex 0 () (.ex 1 () (.not (.eq (.var 0) (.var 1))))

/-- **Counting sees an isolated addition**: the one-element interpretation and its isolated
extension are homomorphically equivalent, so they agree on every positive existential question, but
they disagree on "there are two distinct elements". -/
theorem isolated_addition_counted :
    HomEquiv oneElement (oneElement.addIsolated ()) ∧
      ¬ sat oneElement Assign.empty twoDistinct ∧
      sat (oneElement.addIsolated ()) Assign.empty twoDistinct := by
  refine ⟨Interp.addIsolated_homEquiv oneElement () (e₀ := ()) (Set.mem_univ _), ?_, ?_⟩
  · rintro ⟨a, -, b, -, hne⟩
    apply hne
    exact ⟨(), by simp [Term.eval, Function.update], by simp [Term.eval, Function.update]⟩
  · refine ⟨some (), Or.inl ⟨(), trivial, rfl⟩, none, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨e, h1, h2⟩
    simp [Term.eval, Function.update] at h1 h2
    rw [← h1] at h2; cases h2

/-! ## Extremal decision -/

/-- **The homomorphism preorder**: `I` lies below `J` when `I` maps homomorphically into `J`. -/
def HomLE (I J : Interp σ E) : Prop := Nonempty (Hom I J)

theorem HomLE.refl (I : Interp σ E) : HomLE I I := ⟨Hom.id I⟩

theorem HomLE.trans {I J K : Interp σ E} : HomLE I J → HomLE J K → HomLE I K :=
  fun ⟨f⟩ ⟨g⟩ => ⟨g.comp f⟩

/-- **Positive existential sentences are monotone along the homomorphism preorder.** -/
theorem posEx_mono {φ : Formula σ} (hφ : φ.PosEx) :
    Cascade.Bracket.Mono (HomLE (σ := σ) (E := E)) (fun I => sat I Assign.empty φ) :=
  fun _ _ ⟨h⟩ hs => h.sentence_of_posEx hφ hs

/-- **Extremal decision for positive existential sentences.**  If `B ∈ Γ` maps homomorphically
into every member and every member maps into `T ∈ Γ`, a positive existential sentence holds
throughout `Γ` iff it holds in `B`, and somewhere in `Γ` iff it holds in `T`.  The homomorphism
instance of `Cascade.Bracket.decides`. -/
theorem extremal_decision {Γ : Set (Interp σ E)} {B T : Interp σ E} (hB : B ∈ Γ) (hT : T ∈ Γ)
    (hbot : ∀ I ∈ Γ, Nonempty (Hom B I)) (htop : ∀ I ∈ Γ, Nonempty (Hom I T))
    {φ : Formula σ} (hφ : φ.PosEx) :
    ((∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat B Assign.empty φ) ∧
      ((∃ I ∈ Γ, sat I Assign.empty φ) ↔ sat T Assign.empty φ) :=
  let d := Cascade.Bracket.decides (le := HomLE) hB hT hbot htop (posEx_mono hφ)
  ⟨d.2.2, d.1⟩

/-- **Possibility at a top up to homomorphic equivalence**: if every member maps into `T` and `T`
maps into some member, a positive existential sentence holds somewhere in `Γ` iff it holds in `T`.
`T` need not be a member. -/
theorem extremal_exists_iff {Γ : Set (Interp σ E)} {T : Interp σ E}
    (hT : Cascade.Bracket.Tops HomLE Γ T) {φ : Formula σ} (hφ : φ.PosEx) :
    (∃ I ∈ Γ, sat I Assign.empty φ) ↔ sat T Assign.empty φ :=
  Cascade.Bracket.exists_iff hT (posEx_mono hφ)

/-- **Necessity at a bottom up to homomorphic equivalence**: if `B` maps into every member and some
member maps into `B`, a positive existential sentence holds throughout `Γ` iff it holds in `B`. -/
theorem extremal_forall_iff {Γ : Set (Interp σ E)} {B : Interp σ E}
    (hB : Cascade.Bracket.Bottoms HomLE Γ B) {φ : Formula σ} (hφ : φ.PosEx) :
    (∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat B Assign.empty φ :=
  Cascade.Bracket.forall_iff hB (posEx_mono hφ)

/-- In the homomorphism preorder, `T` tops `Γ` iff `T` is homomorphically equivalent to a member
into which every member maps. -/
theorem tops_homLE_iff {Γ : Set (Interp σ E)} {T : Interp σ E} :
    Cascade.Bracket.Tops HomLE Γ T ↔ ∃ I ∈ Γ, (∀ J ∈ Γ, HomLE J I) ∧ HomEquiv I T :=
  Cascade.Bracket.tops_iff_equiv (le := HomLE) fun _ _ _ h1 h2 => HomLE.trans h1 h2

/-- In the homomorphism preorder, `B` bottoms `Γ` iff `B` is homomorphically equivalent to a member
that maps into every member. -/
theorem bottoms_homLE_iff {Γ : Set (Interp σ E)} {B : Interp σ E} :
    Cascade.Bracket.Bottoms HomLE Γ B ↔ ∃ I ∈ Γ, (∀ J ∈ Γ, HomLE I J) ∧ HomEquiv I B :=
  Cascade.Bracket.bottoms_iff_equiv (le := HomLE) fun _ _ _ h1 h2 => HomLE.trans h1 h2

open Classical in
/-- **The verdict of a positive existential question from two evaluations.**  For a question
without presupposition whose body is positive existential, over a family with a bottom and a top
in the sense of `extremal_decision`, `yes` is possible iff the body holds in `T` and `no` is
possible iff it fails in `B`. -/
theorem extremal_verdict {Γ : Set (Interp σ E)} {B T : Interp σ E} (hB : B ∈ Γ) (hT : T ∈ Γ)
    (hbot : ∀ I ∈ Γ, Nonempty (Hom B I)) (htop : ∀ I ∈ Γ, Nonempty (Hom I T))
    {φ : Formula σ} (hφ : φ.PosEx) :
    (Question.mk .tt φ).verdict Γ =
      Cascade.Verdict.ofPoss ⟨decide (sat T Assign.empty φ), decide (¬ sat B Assign.empty φ), false⟩ := by
  obtain ⟨hall, hex⟩ := extremal_decision hB hT hbot htop hφ
  apply Question.verdict_eq_ofPoss
  intro a
  simp only [Question.field, Cascade.Answer.Field.mem_iff]
  cases a
  · simp only [Cascade.Poss.has, decide_eq_true_eq, Question.answer_yes_iff]
    rw [← hex]; simp [sat]
  · simp only [Cascade.Poss.has, decide_eq_true_eq, Question.answer_no_iff]
    rw [← hall]; simp [sat]
  · simp [Cascade.Poss.has, Question.answer_inapplicable_iff, sat]

end Cascade.Language
