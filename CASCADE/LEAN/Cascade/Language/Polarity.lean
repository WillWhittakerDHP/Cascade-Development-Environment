import Cascade.Language.Preservation
import Cascade.Bracket

/-!
# Cascade.Language.Polarity — interval supply and extremal decision by polarity

**Interval supply.**  Fix the domains and the denotations of an interpretation, and supply for
every relation symbol a lower extent (tuples known to hold) and an upper extent (tuples that may
hold).  The **interval family** `interval base lo up` contains every interpretation with those
domains and denotations whose extents lie between the bounds.  A tuple in the lower extent is
*known*, a tuple outside the upper extent is *known not to hold*, and a tuple between the two is
*open*: missing supply, which is neither a fact nor its negation.  Tuples vary independently in an
interval family; a correlation between them is not expressible by bounds (it needs a constraint or
a listed family).

**Polarity.**  A relation symbol occurs *positively* in a formula when it is under an even number
of negations, *negatively* under an odd number (`Formula.occ`).  If a formula is
**polarity-consistent** — no symbol occurs both ways (`Formula.PolarityConsistent`) — it is monotone
along the order that enlarges its positive symbols and shrinks its negative ones (`sat_polarity`).
Hence over an interval family:

* the formula holds in **some** member iff it holds in the member that takes the upper extent of its
  positive symbols and the lower extent of its negative symbols (`interval_exists_iff`);
* it holds in **every** member iff it holds in the opposite extreme (`interval_forall_iff`).

Both are the bracket theorem (`Cascade.Bracket.exists_iff`, `Cascade.Bracket.forall_iff`) for the
polarity order `PolLE pol`, along which an oriented formula is monotone (`oriented_mono`).  So a
question whose three answer conditions are polarity-consistent is decided exactly by at most
three evaluations (`interval_verdict`), however many open tuples there are.  The condition is
needed: for `R(a) ↔ R(b)` with both tuples open, the all-lower and all-upper interpretations both
satisfy it while a member of the family does not (`mixed_polarity_counterexample`).
-/

namespace Cascade.Language

variable {σ : Signature} {E : Type}

/-! ## Polarity of occurrences -/

/-- The relation symbols occurring with polarity `b` (`true`: positively). -/
def Formula.occ : Bool → Formula σ → List σ.rel
  | _, .tt | _, .ff | _, .eq _ _ => []
  | b, .not φ => Formula.occ (!b) φ
  | b, .and φ ψ | b, .or φ ψ => Formula.occ b φ ++ Formula.occ b ψ
  | b, .rel r _ => if b then [r] else []
  | b, .ex _ _ φ | b, .all _ _ φ => Formula.occ b φ

/-- `pol` orients the formula: positive occurrences have `pol = true`, negative ones `false`. -/
def Formula.Oriented (pol : σ.rel → Bool) (φ : Formula σ) : Prop :=
  (∀ r ∈ φ.occ true, pol r = true) ∧ (∀ r ∈ φ.occ false, pol r = false)

/-- No symbol occurs both positively and negatively. -/
def Formula.PolarityConsistent (φ : Formula σ) : Prop := ∀ r ∈ φ.occ true, r ∉ φ.occ false

/-- The orientation read off a formula. -/
def Formula.polOf [DecidableEq σ.rel] (φ : Formula σ) (r : σ.rel) : Bool := !decide (r ∈ φ.occ false)

theorem Formula.oriented_polOf [DecidableEq σ.rel] {φ : Formula σ} (h : φ.PolarityConsistent) :
    φ.Oriented φ.polOf :=
  ⟨fun r hr => by simp [Formula.polOf, h r hr], fun r hr => by simp [Formula.polOf, hr]⟩

/-! ## Monotonicity along an orientation -/

/-- `I ≤ J` along `pol`: same domains and denotations; `J` has more of every symbol with
`pol = true` and less of every symbol with `pol = false`. -/
structure PolLE (pol : σ.rel → Bool) (I J : Interp σ E) : Prop where
  dom : I.dom = J.dom
  const : I.const = J.const
  up : ∀ r, pol r = true → ∀ es, I.holds r es → J.holds r es
  down : ∀ r, pol r = false → ∀ es, J.holds r es → I.holds r es

theorem eval_congr {I J : Interp σ E} (h : I.const = J.const) (ρ : Assign E) (t : Term) :
    t.eval I ρ = t.eval J ρ := by cases t <;> simp [Term.eval, h]

theorem evalList_congr {I J : Interp σ E} (h : I.const = J.const) (ρ : Assign E) :
    ∀ ts : List Term, Term.evalList I ρ ts = Term.evalList J ρ ts
  | [] => rfl
  | t :: ts => by simp only [Term.evalList, eval_congr h ρ t, evalList_congr h ρ ts]

/-- **Monotonicity by polarity.**  If positive occurrences have `pol = b` and negative ones
`pol = !b`, the formula is carried from `I` to `J` (when `b`) or from `J` to `I` (when `!b`). -/
theorem sat_polarity (pol : σ.rel → Bool) {I J : Interp σ E} (h : PolLE pol I J) :
    ∀ (φ : Formula σ) (b : Bool) (ρ : Assign E),
      (∀ r ∈ φ.occ true, pol r = b) → (∀ r ∈ φ.occ false, pol r = !b) →
      (if b then (sat I ρ φ → sat J ρ φ) else (sat J ρ φ → sat I ρ φ))
  | .tt, b, _, _, _ => by cases b <;> simp [sat]
  | .ff, b, _, _, _ => by cases b <;> simp [sat]
  | .eq t u, b, ρ, _, _ => by
    cases b <;> simp [sat, eval_congr h.const ρ]
  | .not φ, b, ρ, h1, h2 => by
    have ih := sat_polarity pol h φ (!b) ρ (by simpa [Formula.occ] using h2)
      (by simpa [Formula.occ] using h1)
    cases b <;> simp only [Bool.not_false, Bool.not_true, ite_true] at ih ⊢ <;>
      intro hs hs' <;> exact hs (ih hs')
  | .and φ ψ, b, ρ, h1, h2 => by
    have i1 := sat_polarity pol h φ b ρ (fun r hr => h1 r (List.mem_append_left _ hr))
      (fun r hr => h2 r (List.mem_append_left _ hr))
    have i2 := sat_polarity pol h ψ b ρ (fun r hr => h1 r (List.mem_append_right _ hr))
      (fun r hr => h2 r (List.mem_append_right _ hr))
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] at i1 i2 ⊢ <;>
      exact fun ⟨a, c⟩ => ⟨i1 a, i2 c⟩
  | .or φ ψ, b, ρ, h1, h2 => by
    have i1 := sat_polarity pol h φ b ρ (fun r hr => h1 r (List.mem_append_left _ hr))
      (fun r hr => h2 r (List.mem_append_left _ hr))
    have i2 := sat_polarity pol h ψ b ρ (fun r hr => h1 r (List.mem_append_right _ hr))
      (fun r hr => h2 r (List.mem_append_right _ hr))
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] at i1 i2 ⊢ <;>
      exact fun hs => hs.elim (fun a => Or.inl (i1 a)) (fun c => Or.inr (i2 c))
  | .rel r ts, b, ρ, h1, _ => by
    have hr : pol r = b := h1 r (by simp [Formula.occ])
    cases b
    · simp only [ite_false, Bool.false_eq_true]
      rintro ⟨es, hes, hh⟩
      exact ⟨es, by rw [evalList_congr h.const]; exact hes, h.down r hr es hh⟩
    · simp only [ite_true]
      rintro ⟨es, hes, hh⟩
      exact ⟨es, by rw [← evalList_congr h.const]; exact hes, h.up r hr es hh⟩
  | .ex x s φ, b, ρ, h1, h2 => by
    have ih := fun ρ' => sat_polarity pol h φ b ρ' h1 h2
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, sat] at ih ⊢
    · rintro ⟨e, he, hs⟩; exact ⟨e, by rw [h.dom]; exact he, ih _ hs⟩
    · rintro ⟨e, he, hs⟩; exact ⟨e, by rw [← h.dom]; exact he, ih _ hs⟩
  | .all x s φ, b, ρ, h1, h2 => by
    have ih := fun ρ' => sat_polarity pol h φ b ρ' h1 h2
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, sat] at ih ⊢
    · intro hs e he; exact ih _ (hs e (by rw [← h.dom]; exact he))
    · intro hs e he; exact ih _ (hs e (by rw [h.dom]; exact he))

theorem sat_mono_of_oriented {pol : σ.rel → Bool} {I J : Interp σ E} (h : PolLE pol I J)
    {φ : Formula σ} (ho : φ.Oriented pol) {ρ : Assign E} : sat I ρ φ → sat J ρ φ := by
  simpa using sat_polarity pol h φ true ρ ho.1 (by simpa using ho.2)

/-! ## Interval families -/

/-- **The interval family**: fixed domains and denotations, extents between `lo` and `up`. -/
def interval (base : Interp σ E) (lo up : σ.rel → List E → Prop) : Set (Interp σ E) :=
  {J | J.dom = base.dom ∧ J.const = base.const ∧ (∀ r es, lo r es → J.holds r es) ∧
    (∀ r es, J.holds r es → up r es)}

/-- The extreme member taking the upper extent where `pol = true`, the lower one elsewhere. -/
def extreme (base : Interp σ E) (lo up : σ.rel → List E → Prop) (pol : σ.rel → Bool) : Interp σ E :=
  { base with holds := fun r es => if pol r then up r es else lo r es }

theorem extreme_mem {base : Interp σ E} {lo up : σ.rel → List E → Prop}
    (hlu : ∀ r es, lo r es → up r es) (pol : σ.rel → Bool) : extreme base lo up pol ∈ interval base lo up := by
  refine ⟨rfl, rfl, fun r es h => ?_, fun r es h => ?_⟩
  · simp only [extreme]; split <;> [exact hlu r es h; exact h]
  · simp only [extreme] at h; split at h <;> [exact h; exact hlu r es h]

theorem le_extreme {base : Interp σ E} {lo up : σ.rel → List E → Prop} {J : Interp σ E}
    (hJ : J ∈ interval base lo up) (pol : σ.rel → Bool) : PolLE pol J (extreme base lo up pol) where
  dom := hJ.1
  const := hJ.2.1
  up r hr es h := by simp only [extreme, hr, ite_true]; exact hJ.2.2.2 r es h
  down r hr es h := by simp only [extreme, hr] at h; exact hJ.2.2.1 r es (by simpa using h)

theorem extreme_le {base : Interp σ E} {lo up : σ.rel → List E → Prop} {J : Interp σ E}
    (hJ : J ∈ interval base lo up) (pol : σ.rel → Bool) :
    PolLE pol (extreme base lo up (fun r => !pol r)) J where
  dom := hJ.1.symm
  const := hJ.2.1.symm
  up r hr es h := by simp only [extreme, hr] at h; exact hJ.2.2.1 r es (by simpa using h)
  down r hr es h := by simp only [extreme, hr]; simpa using hJ.2.2.2 r es h

/-- A formula oriented by `pol` is monotone along `PolLE pol`, in the sense of
`Cascade.Bracket.Mono`. -/
theorem oriented_mono {pol : σ.rel → Bool} {φ : Formula σ} (ho : φ.Oriented pol) (ρ : Assign E) :
    Cascade.Bracket.Mono (PolLE pol) (fun J => sat J ρ φ) :=
  fun _ _ h hs => sat_mono_of_oriented h ho hs

/-- **Possibility over an interval family** is decided at one extreme: the extreme member tops the
family in the polarity order (`Cascade.Bracket.exists_iff`). -/
theorem interval_exists_iff {base : Interp σ E} {lo up : σ.rel → List E → Prop}
    (hlu : ∀ r es, lo r es → up r es) {pol : σ.rel → Bool} {φ : Formula σ} (ho : φ.Oriented pol)
    (ρ : Assign E) :
    (∃ J ∈ interval base lo up, sat J ρ φ) ↔ sat (extreme base lo up pol) ρ φ :=
  Cascade.Bracket.exists_iff
    (Cascade.Bracket.tops_of_mem (extreme_mem hlu pol) fun _ hJ => le_extreme hJ pol)
    (oriented_mono ho ρ)

/-- **Necessity over an interval family** is decided at the opposite extreme: that member bottoms
the family in the polarity order (`Cascade.Bracket.forall_iff`). -/
theorem interval_forall_iff {base : Interp σ E} {lo up : σ.rel → List E → Prop}
    (hlu : ∀ r es, lo r es → up r es) {pol : σ.rel → Bool} {φ : Formula σ} (ho : φ.Oriented pol)
    (ρ : Assign E) :
    (∀ J ∈ interval base lo up, sat J ρ φ) ↔ sat (extreme base lo up (fun r => !pol r)) ρ φ :=
  Cascade.Bracket.forall_iff
    (Cascade.Bracket.bottoms_of_mem (extreme_mem hlu _) fun _ hJ => extreme_le hJ pol)
    (oriented_mono ho ρ)

/-- The three answer conditions of a polar question, as formulas. -/
def Question.yesCond (q : Question σ) : Formula σ := .and q.presup q.body
def Question.noCond (q : Question σ) : Formula σ := .and q.presup (.not q.body)
def Question.inapCond (q : Question σ) : Formula σ := .not q.presup

theorem Question.answer_eq_iff_cond (q : Question σ) (J : Interp σ E) :
    (q.answer J = .yes ↔ sat J Assign.empty q.yesCond) ∧
    (q.answer J = .no ↔ sat J Assign.empty q.noCond) ∧
    (q.answer J = .inapplicable ↔ sat J Assign.empty q.inapCond) :=
  ⟨q.answer_yes_iff J, q.answer_no_iff J, q.answer_inapplicable_iff J⟩

/-- Membership of an answer in the field, through its condition. -/
theorem Question.mem_field_iff_cond (q : Question σ) (Γ : Set (Interp σ E)) :
    (.yes ∈ q.field Γ ↔ ∃ J ∈ Γ, sat J Assign.empty q.yesCond) ∧
    (.no ∈ q.field Γ ↔ ∃ J ∈ Γ, sat J Assign.empty q.noCond) ∧
    (.inapplicable ∈ q.field Γ ↔ ∃ J ∈ Γ, sat J Assign.empty q.inapCond) := by
  simp only [Question.field, Cascade.Answer.Field.mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;> apply exists_congr <;> intro J <;> apply and_congr_right <;> intro _
  · exact (q.answer_eq_iff_cond J).1
  · exact (q.answer_eq_iff_cond J).2.1
  · exact (q.answer_eq_iff_cond J).2.2

open Classical in
/-- **Exact verdict over an interval family from three extreme evaluations**, when each answer
condition is oriented by its own polarity. -/
theorem interval_verdict {base : Interp σ E} {lo up : σ.rel → List E → Prop}
    (hlu : ∀ r es, lo r es → up r es) (q : Question σ) {py pn pi : σ.rel → Bool}
    (hy : q.yesCond.Oriented py) (hn : q.noCond.Oriented pn) (hi : q.inapCond.Oriented pi) :
    q.verdict (interval base lo up) = Cascade.Verdict.ofPoss
      ⟨decide (sat (extreme base lo up py) Assign.empty q.yesCond),
       decide (sat (extreme base lo up pn) Assign.empty q.noCond),
       decide (sat (extreme base lo up pi) Assign.empty q.inapCond)⟩ := by
  apply Question.verdict_eq_ofPoss
  have hf := q.mem_field_iff_cond (interval base lo up)
  intro a; cases a
  · simp only [Cascade.Poss.has, decide_eq_true_eq]; rw [hf.1, interval_exists_iff hlu hy]
  · simp only [Cascade.Poss.has, decide_eq_true_eq]; rw [hf.2.1, interval_exists_iff hlu hn]
  · simp only [Cascade.Poss.has, decide_eq_true_eq]; rw [hf.2.2, interval_exists_iff hlu hi]

/-! ## The polarity condition is needed -/

namespace MixedPolarity

/-- One sort, one unary symbol. -/
def sig : Signature := ⟨Unit, Unit, fun _ => [()]⟩

/-- Constants `0 ↦ false`, `1 ↦ true`; both tuples open. -/
def base : Interp sig Bool := ⟨fun _ => Set.univ, fun c => if c = 0 then some false else
  if c = 1 then some true else none, fun _ _ => False⟩

def lo : sig.rel → List Bool → Prop := fun _ _ => False
def up : sig.rel → List Bool → Prop := fun _ _ => True

def Ra : Formula sig := .rel () [.const 0]
def Rb : Formula sig := .rel () [.const 1]

/-- `R(a) ↔ R(b)`. -/
def biconditional : Formula sig := .or (.and Ra Rb) (.and (.not Ra) (.not Rb))

theorem not_consistent : ¬ biconditional.PolarityConsistent := by
  intro h
  exact h () (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl)))
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.2 rfl)))

/-- **Mixed polarity defeats extremal evaluation**: the all-lower and the all-upper members both
satisfy `R(a) ↔ R(b)`, while the member in which only `R(b)` holds does not. -/
theorem mixed_polarity_counterexample :
    sat (extreme base lo up (fun _ => false)) Assign.empty biconditional ∧
      sat (extreme base lo up (fun _ => true)) Assign.empty biconditional ∧
      ∃ J ∈ interval base lo up, ¬ sat J Assign.empty biconditional := by
  refine ⟨Or.inr ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩, ⟨{ base with holds := fun _ es => es = [true] }, ⟨rfl, rfl,
    fun _ _ h => h.elim, fun _ _ _ => trivial⟩, ?_⟩⟩
  · rintro ⟨es, -, h⟩; simp [extreme, lo] at h
  · rintro ⟨es, -, h⟩; simp [extreme, lo] at h
  · exact ⟨[false], rfl, by simp [extreme, up]⟩
  · exact ⟨[true], rfl, by simp [extreme, up]⟩
  · rintro (⟨⟨es, hes, h⟩, -⟩ | ⟨-, h⟩)
    · simp [Term.evalList, Term.eval, base] at hes; subst hes; simp at h
    · exact h ⟨[true], rfl, rfl⟩

end MixedPolarity

end Cascade.Language
