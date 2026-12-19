import Reduce.Walk

/-!
# Reduce.Context — admitted premises that resolve edge conditions

A gated supplied edge carries its relation only where its gate holds (`Prep.Gate.Holds`).  The
*admitted premises* of an input — its world-restricting constraints and its reports under their
explicit policies — can settle some gates in **every admissible interpretation**.  Then:

* an edge whose gate is false in every admissible interpretation can never be used by a walk
  (it is deleted);
* an edge whose gate is true in every admissible interpretation is used exactly when its
  endpoints are (its gate is replaced by `always`, which can switch the whole link to the
  polynomial frontier construction);
* every other gate is kept **symbolic, unchanged**: nothing is decided from one selected world.

What counts as "settled" is deliberately syntactic and cheap (no inference engine):

* `litsOfFml` reads the top-level conjuncts of a constraint that are attribute literals about a
  *declared description* (`attrIs a (d i) v` or its negation);
* `litsOfReport` reads a report under its policy: `strict` gives the positive literal,
  `ifDenotes` gives the negative literal of the opposite value (if the description refers, the
  value is the reported one; if it does not refer, no attribute literal about it holds);
  `record` gives nothing.

`known_sound`: every extracted literal holds in every admissible interpretation.
`gEval3_sound`: Kleene three-valued evaluation against true literals is sound.
`gwalk_ctx_iff`: in every interpretation satisfying the literals, the gated walks over the
context-resolved edge list are exactly the gated walks over the unresolved list.

This is the deterministic analogue of context-specific edge deletion (Boutilier et al. 1996,
Def. 2.3): a context makes a dependency vacuous.  The analogue is adapted, not imported: the
theorem here is about `GWalk`, not about probabilistic independence.
-/

namespace Reduce
open Cascade Prep

/-! ## Literals known in every admissible interpretation -/

/-- An attribute literal about a declared description: `pos = true` means "`d` refers and
attribute `a` of its referent is `v`"; `pos = false` means the negation of that. -/
structure Lit where
  a : Nat
  d : Nat
  v : Bool
  pos : Bool
  deriving Repr, DecidableEq, Inhabited

def Lit.Holds (W : World) (l : Lit) : Prop :=
  match l.pos with
  | true => ∃ b, W.ref l.d = some b ∧ W.val l.a b = l.v
  | false => ¬ ∃ b, W.ref l.d = some b ∧ W.val l.a b = l.v

/-- Literal read off an attribute atom with a literal description term. -/
def litOfAtom (pos : Bool) : Fml → List Lit
  | .attrIs a t v =>
    match t with
    | .d d => [⟨a, d, v, pos⟩]
    | .v _ => []
  | _ => []

/-- Literals read off the top-level conjuncts of a constraint. -/
def litsOfFml : Fml → List Lit
  | .and p q => litsOfFml p ++ litsOfFml q
  | .attrIs a t v => litOfAtom true (.attrIs a t v)
  | .not p => litOfAtom false p
  | _ => []

/-- Literals a report contributes under its source's policy. -/
def litsOfReport (I : Input) (r : Report) : List Lit :=
  match I.policyOf r.source with
  | .strict => [⟨r.attr, r.desc, r.claim, true⟩]
  | .ifDenotes => [⟨r.attr, r.desc, !r.claim, false⟩]
  | .record => []

/-- **The admitted literals of an input** (constraints, then reports). -/
def known (I : Input) : List Lit :=
  I.constraints.flatMap litsOfFml ++ I.reports.flatMap (litsOfReport I)

theorem litOfAtom_sound (I : Input) (W : World) (L : List Law) (env : List Nat) (pos : Bool)
    (φ : Fml) (h : fsem I W L env φ ↔ pos = true) : ∀ l ∈ litOfAtom pos φ, l.Holds W := by
  intro l hl
  cases φ with
  | attrIs a t v =>
    cases t with
    | d d =>
      simp only [litOfAtom, List.mem_singleton] at hl
      subst hl
      rw [fsem] at h
      simp only [Tm.eval] at h
      cases pos with
      | true => simp only [Lit.Holds]; exact h.mpr rfl
      | false => simp only [Lit.Holds]; exact fun hx => absurd (h.mp hx) (by simp)
    | v k => simp [litOfAtom] at hl
  | _ => simp [litOfAtom] at hl

theorem litsOfFml_sound (I : Input) (W : World) (L : List Law) (env : List Nat) :
    ∀ φ : Fml, fsem I W L env φ → ∀ l ∈ litsOfFml φ, l.Holds W := by
  intro φ
  induction φ with
  | and p q ihp ihq =>
    intro h l hl
    rw [fsem_and] at h
    simp only [litsOfFml, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihp h.1 l hl
    · exact ihq h.2 l hl
  | attrIs a t v =>
    intro h l hl
    exact litOfAtom_sound I W L env true _ ⟨fun _ => rfl, fun _ => h⟩ l hl
  | not p _ =>
    intro h l hl
    rw [fsem_not] at h
    exact litOfAtom_sound I W L env false p ⟨fun hp => absurd hp h, fun e => by cases e⟩ l hl
  | _ => intro _ l hl; simp [litsOfFml] at hl

-- REUSE whole-goal probe: Reduce.litsOfReport_sound
set_option maxHeartbeats 80000 in
#time example (I : Input) (W : World) (r : Report)
    (h : reportHolds W r (I.policyOf r.source)) : ∀ l ∈ litsOfReport I r, l.Holds W := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Reduce.litsOfReport_sound
theorem litsOfReport_sound (I : Input) (W : World) (r : Report)
    (h : reportHolds W r (I.policyOf r.source)) : ∀ l ∈ litsOfReport I r, l.Holds W := by
  intro l hl
  unfold litsOfReport at hl
  cases hp : I.policyOf r.source with
  | record => rw [hp] at hl; simp at hl
  | strict =>
    rw [hp] at hl h
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [Lit.Holds]
    simpa [reportHolds] using h
  | ifDenotes =>
    rw [hp] at hl h
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [reportHolds] at h
    simp only [Lit.Holds]
    rintro ⟨b, hb, hv⟩
    have := h b hb
    rw [this] at hv
    cases hc : r.claim <;> simp [hc] at hv

/-- **Every admitted literal holds in every admissible interpretation.** -/
theorem known_sound {I : Input} {W : World} (hW : Admissible I W) : ∀ l ∈ known I, l.Holds W := by
  intro l hl
  simp only [known, List.mem_append, List.mem_flatMap] at hl
  rcases hl with ⟨c, hc, hl⟩ | ⟨r, hr, hl⟩
  · exact litsOfFml_sound I W I.laws [] c (hW.cons c hc) l hl
  · exact litsOfReport_sound I W r (hW.rep r hr) l hl

/-! ## Three-valued gate evaluation -/

/-- Value of the gate atom `attr a d v` settled by the literals, if any. -/
def litVal (K : List Lit) (a d : Nat) (v : Bool) : Option Bool :=
  if K.any (fun l => l.pos && l.a == a && l.d == d && l.v == v) then some true
  else if K.any (fun l => (!l.pos && l.a == a && l.d == d && l.v == v) ||
      (l.pos && l.a == a && l.d == d && l.v == !v)) then some false
  else none

def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def or3 : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Kleene evaluation of a gate against settled literals (`none` = not settled). -/
def gEval3 (K : List Lit) : Gate → Option Bool
  | .always => some true
  | .attr a d v => litVal K a d v
  | .not g => (gEval3 K g).map (!·)
  | .and g h => and3 (gEval3 K g) (gEval3 K h)
  | .or g h => or3 (gEval3 K g) (gEval3 K h)

/-- "A settled value is right": the predicate the soundness induction carries. -/
abbrev Settles (x : Option Bool) (P : Prop) : Prop := ∀ b, x = some b → (P ↔ b = true)

theorem settles_true {x : Option Bool} {P : Prop} (h : Settles x P) (hx : x = some true) : P :=
  (h true hx).mpr rfl

theorem settles_false {x : Option Bool} {P : Prop} (h : Settles x P) (hx : x = some false) :
    ¬ P := fun hp => by have := (h false hx).mp hp; cases this

-- REUSE whole-goal probe: Reduce.settles_and3
set_option maxHeartbeats 80000 in
#time example {x y : Option Bool} {P Q : Prop} (hx : Settles x P) (hy : Settles y Q) :
    Settles (and3 x y) (P ∧ Q) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Reduce.settles_and3
theorem settles_and3 {x y : Option Bool} {P Q : Prop} (hx : Settles x P) (hy : Settles y Q) :
    Settles (and3 x y) (P ∧ Q) := by
  intro b hb
  cases x with
  | none =>
    cases y with
    | none => simp [and3] at hb
    | some c =>
      cases c with
      | false =>
        simp only [and3, Option.some.injEq] at hb; subst hb
        simp only [Bool.false_eq_true, iff_false]; exact fun h => settles_false hy rfl h.2
      | true => simp [and3] at hb
  | some c =>
    cases c with
    | false =>
      simp only [and3, Option.some.injEq] at hb; subst hb
      simp only [Bool.false_eq_true, iff_false]; exact fun h => settles_false hx rfl h.1
    | true =>
      cases y with
      | none => simp [and3] at hb
      | some d =>
        cases d with
        | false =>
          simp only [and3, Option.some.injEq] at hb; subst hb
          simp only [Bool.false_eq_true, iff_false]; exact fun h => settles_false hy rfl h.2
        | true =>
          simp only [and3, Option.some.injEq] at hb; subst hb
          simp only [iff_true]; exact ⟨settles_true hx rfl, settles_true hy rfl⟩

theorem settles_or3 {x y : Option Bool} {P Q : Prop} (hx : Settles x P) (hy : Settles y Q) :
    Settles (or3 x y) (P ∨ Q) := by
  intro b hb
  cases x with
  | none =>
    cases y with
    | none => simp [or3] at hb
    | some c =>
      cases c with
      | true =>
        simp only [or3, Option.some.injEq] at hb; subst hb
        simp only [iff_true]; exact Or.inr (settles_true hy rfl)
      | false => simp [or3] at hb
  | some c =>
    cases c with
    | true =>
      simp only [or3, Option.some.injEq] at hb; subst hb
      simp only [iff_true]; exact Or.inl (settles_true hx rfl)
    | false =>
      cases y with
      | none => simp [or3] at hb
      | some d =>
        cases d with
        | true =>
          simp only [or3, Option.some.injEq] at hb; subst hb
          simp only [iff_true]; exact Or.inr (settles_true hy rfl)
        | false =>
          simp only [or3, Option.some.injEq] at hb; subst hb
          simp only [Bool.false_eq_true, iff_false]
          rintro (h | h)
          · exact settles_false hx rfl h
          · exact settles_false hy rfl h

theorem litVal_sound {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) (a d : Nat) (v : Bool) :
    Settles (litVal K a d v) (Gate.Holds W (.attr a d v)) := by
  intro b hb
  simp only [Gate.Holds]
  unfold litVal at hb
  split at hb
  · rename_i h1
    injection hb with hb; subst hb
    obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨⟨hp, ha⟩, hd⟩, hv⟩ := hm
    have := hK l hl
    unfold Lit.Holds at this
    rw [hp] at this
    simp only at this
    rw [ha, hd, hv] at this
    simp [this]
  · split at hb
    · rename_i _ h2
      injection hb with hb; subst hb
      obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp h2
      have hh := hK l hl
      unfold Lit.Holds at hh
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm
      simp only [Bool.false_eq_true, iff_false]
      rcases hm with ⟨⟨⟨hp, ha⟩, hd⟩, hv⟩ | ⟨⟨⟨hp, ha⟩, hd⟩, hv⟩
      · rw [hp] at hh; simp only at hh; rw [ha, hd, hv] at hh; exact hh
      · rw [hp] at hh; simp only at hh; rw [ha, hd, hv] at hh
        rintro ⟨c, hc, hcv⟩
        obtain ⟨c', hc', hcv'⟩ := hh
        rw [hc] at hc'; cases hc'
        rw [hcv] at hcv'
        cases v <;> simp at hcv'
    · cases hb

/-- **Three-valued evaluation is sound** against literals that hold. -/
theorem gEval3_sound {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) :
    ∀ g : Gate, Settles (gEval3 K g) (g.Holds W)
  | .always => by intro b hb; simp only [gEval3] at hb; cases hb; simp [Gate.Holds]
  | .attr a d v => litVal_sound hK a d v
  | .not g => by
    intro b hb
    simp only [gEval3] at hb
    have ih := gEval3_sound hK g
    cases hg : gEval3 K g with
    | none => rw [hg] at hb; cases hb
    | some c =>
      rw [hg] at hb
      simp only [Option.map] at hb
      injection hb with hb; subst hb
      have := ih c hg
      simp only [Gate.Holds, this]
      cases c <;> simp
  | .and g h => settles_and3 (gEval3_sound hK g) (gEval3_sound hK h)
  | .or g h => settles_or3 (gEval3_sound hK g) (gEval3_sound hK h)

/-! ## Context resolution of an edge list -/

/-- Resolve one supplied edge against the settled literals: delete it if its gate is settled
false, ungate it if settled true, keep it unchanged otherwise. -/
def ctxEdge (K : List Lit) (e : GEdge) : Option GEdge :=
  match gEval3 K e.gate with
  | some false => none
  | some true => some ⟨e.src, e.dst, .always⟩
  | none => some e

def ctxEdges (K : List Lit) (es : List GEdge) : List GEdge := es.filterMap (ctxEdge K)

-- REUSE whole-goal probe: Reduce.ctxEdge_some
set_option maxHeartbeats 80000 in
#time example {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) {e e' : GEdge}
    (h : ctxEdge K e = some e') : e'.src = e.src ∧ e'.dst = e.dst ∧ (e'.gate.Holds W ↔ e.gate.Holds W) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Reduce.ctxEdge_some
theorem ctxEdge_some {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) {e e' : GEdge}
    (h : ctxEdge K e = some e') : e'.src = e.src ∧ e'.dst = e.dst ∧ (e'.gate.Holds W ↔ e.gate.Holds W) := by
  unfold ctxEdge at h
  split at h
  · cases h
  · rename_i he
    injection h with h; subst h
    have := gEval3_sound hK e.gate true he
    exact ⟨rfl, rfl, by simp [Gate.Holds, this]⟩
  · injection h with h; subst h
    exact ⟨rfl, rfl, Iff.rfl⟩

theorem ctxEdge_of_holds {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) {e : GEdge}
    (hg : e.gate.Holds W) : ∃ e', ctxEdge K e = some e' := by
  unfold ctxEdge
  split
  · rename_i he
    have := gEval3_sound hK e.gate false he
    exact absurd (this.mp hg) (by simp)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **Context resolution preserves gated walks** in every interpretation satisfying the
settled literals (in particular in every admissible interpretation, by `known_sound`). -/
theorem gwalk_ctx_iff {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) {n : Nat}
    {es : List GEdge} {k : Nat} {a z : Fin n} :
    GWalk W n (ctxEdges K es) k a z ↔ GWalk W n es k a z := by
  constructor
  · intro h
    induction h with
    | nil a => exact GWalk.nil a
    | cons e' he' hs hd hg _ ih =>
      obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp he'
      obtain ⟨h1, h2, h3⟩ := ctxEdge_some hK hce
      exact GWalk.cons e he (by rw [← h1]; exact hs) (by rw [← h2]; exact hd) (h3.mp hg) ih
  · intro h
    induction h with
    | nil a => exact GWalk.nil a
    | cons e he hs hd hg _ ih =>
      obtain ⟨e', hce⟩ := ctxEdge_of_holds hK hg
      obtain ⟨h1, h2, h3⟩ := ctxEdge_some hK hce
      exact GWalk.cons e' (List.mem_filterMap.mpr ⟨e, he, hce⟩) (by rw [h1]; exact hs)
        (by rw [h2]; exact hd) (h3.mpr hg) ih

end Reduce
