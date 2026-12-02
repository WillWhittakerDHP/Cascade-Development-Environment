import Cascade
import ASIMath.Organized
import ASIMath.RMoore
import ASIMath.PresentConfig

/-!
# ASIMath.CoupledFormation — a coupled step is a jointly formed present; hiding and lifting

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-12 construction.  The read-only `Cascade` 3.0.0 reference (which imports Mathlib); generic (no physics).

## The connection this file makes

`ASIMath.Organized` forms a present of an organized whole at one instant: every member's law holds at
the SAME shared assignment and the responses balance (`OPres.Valid`).  `ASIMath.RMoore` has a
synchronous coupling `couple A B R` in which each member consumes the partner's *previous readout*
through a typed cross-read slot, an external input, and a joint admissibility `R`.  The missing job was
the correspondence between the two: what, in the organized-present vocabulary, is a coupled step?

**Answer (`valid_iff`).**  Let the organized whole `CoupledFormation.whole A B R` have two members
(`Bool`: `true` = A, `false` = B), installed data = the member's state, response = the member's next
state, exogenous reference = the pair of external inputs, and **shared assignment = the pair of
readouts**.  Member A's law at `(d, x, σ, v)` says: `A` admissible at `d`, `σ.1` is `A`'s readout of `d`,
and `A` steps `d → v` on `(x.1, σ.2)`; B's is symmetric.  The balance is the joint admissibility `R`
of the borne states *and* of the responses.  Then

    (present s x s').Valid ↔ (couple A B R).adm s ∧ (couple A B R).step s x s' ∧ (couple A B R).adm s'.

So a formed present of this whole is exactly an admissible edge of the coupled account: the
cross-read slots are *the shared assignment*, read by both members at one instant.

## What follows, and what does not

* **Completion of the shared assignment is unique** (`valid_sigma_eq`): the readouts are forced by the
  borne states.  There is no choice of σ to coordinate.  **Responses need not be unique** when the
  member steps are relations, and **may not exist**: an admissible borne condition with no admissible
  successor has *no* formed present (`no_formed_present_of_deadlock`, from `RMoore.not_total_couple`).
  Totality of the parts does not give existence of a formed present of the constrained whole.
* **Input-indexed change** (`Succ`).  Two valid presents are successive when the second's borne
  condition is the first's response.  The external input is the *index* of the change (consumed by the
  step and then replaced); this is **not** an `OEvent` of `ASIMath.Organized`, which keeps the
  exogenous reference.  Precisely: an `OEvent` between two presents forces equal inputs, so a change of
  input is never an `OEvent` (`succ_not_oevent_of_input_change`, which holds by the definition of `OEvent`
  whenever the inputs differ); this does **not** say that `Succ` and `OEvent` are disjoint relations — successive
  presents with equal inputs are not excluded by that lemma.  Reachability in the coupled account is
  exactly reachability along successive formed presents (`reach_iff_edges`).
* **The present readout does not determine the later behaviour** (`readout_not_determines_next`, which is
  plain non-injectivity of the readout in one supplied example, not a theorem about every coupling):
  two valid presents with the same shared assignment can have different next readouts.
* **Hiding and lifting through actual Cascade maps.**  A bisimulation between accounts, with every
  admissible target state hit (`Hits`), makes the *unlabelled* admissible step relations satisfy
  Cascade's `RoutesLift` (`bisim_routeLifting`), hence `Cascade.Coarsening.ReachExact`
  (`bisim_agree`).  For the hiding `abstrB`'s exact case (`RMoore.abstr_exact`) this gives
  `hidden_route_exact`: if A ignores the partner's readout, the partner can always accompany A
  (`RMoore.Ext`) and every admissible A-state has some admissible R-compatible partner state, then every
  route of A-state changes possible in the input-forgotten A is the A-projection of a route of the
  coupled account.  Equal present answers alone are not claimed to give this: the hypotheses are used.
* **Formation is existence of an admissible response** (`formed_iff_hasSucc`): the borne states that
  `PresentConfig.Formed` admits at an input `x` are exactly the admissible states having an admissible
  successor on `x` — deadlocked states are admissible in the supplied sense yet not formed.  "Compatible" here
  means only that an admissible response exists under the *supplied* member laws and joint admissibility `R`; it
  depends on the input and is not an independently derived physical compatibility.  Uniqueness of the shared
  assignment σ is not uniqueness of the response, and a deadlock (no formed present at an input) is not the
  absence of every admissible state.
* **Input-labelled histories** are not provided here: `bisim_routeLifting` lifts routes of the *unlabelled*
  admissible step relation (it forgets inputs).  Finite input histories that keep the selected inputs and the
  matching intermediate states, with chosen-start lifting and the prescribed-word condition, are
  `ASIMath.InputHistory` (downstream; this file does not import it).  No claim is made here about duration or
  a continuous path.
* **Operations at the formation level.**  Swapping the members (`valid_swap`) and the wired regrouping
  of three members as (pair, third) (`valid3_iff_nested`, over the ternary whole `whole3`, whose shared
  assignment is the triple of readouts) preserve formed presents, all consumed input slots and the full
  ternary admissibility, by `RMoore.couple_comm` and `RMoore.couple3_nested`.  Independence is
  `RMoore.couple_indep` and needs its `IgnoresY`/trivial-`R` hypotheses.  `RMoore.no_pairwise_factoring` proves only
  that one parity relation on three Booleans is not a conjunction of three pairwise relations (a scoped
  obstruction, consistent with the positive wire-aware regrouping `valid3_iff_nested`); it does not prohibit
  richer encodings.
* Not claimed: totality of a constrained couple from total parts; update-order change (the coupling is
  synchronous); that the borne states or the supplied `R` are physical; any temporal persistence law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

/-- Selector of a member's type: `true` ↦ `α`, `false` ↦ `β`. -/
def Sel (α β : Type) : Bool → Type
  | true => α
  | false => β

namespace CoupledFormation

variable {X₁ X₂ Y₁ Y₂ : Type}

/-- **The organized whole of a coupled pair.**  Members `true` (A) and `false` (B); data and responses
are member states; exogenous reference = the pair of external inputs; shared assignment = the pair of
readouts; the balance is the joint admissibility of the borne states and of the responses. -/
def whole (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop) : OWhole where
  B := Bool
  O := Unit
  mem := fun _ _ => True
  X := X₁ × X₂
  St := Sel A.S B.S
  S := Y₁ × Y₂
  V := Sel A.S B.S
  law := fun b d x σ v =>
    match b, d, v with
    | true, d, v => A.adm d ∧ σ.1 = A.out d ∧ A.step d (x.1, σ.2) v
    | false, d, v => B.adm d ∧ σ.2 = B.out d ∧ B.step d (x.2, σ.1) v
  bal := fun _ _ a r =>
    R (a true trivial) (a false trivial) ∧
    A.adm (r true trivial) ∧ B.adm (r false trivial) ∧ R (r true trivial) (r false trivial)

section
variable (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop)

/-- A pair of member states as a borne condition (or response family) of `whole`. -/
def asg (s : A.S × B.S) : ∀ b : Bool, True → Sel A.S B.S b
  | true, _ => s.1
  | false, _ => s.2

/-- The formed present of the coupled pair at borne states `s`, external input `x`, with response `s'`
and the shared assignment forced to be the readouts of `s`. -/
def present (s : A.S × B.S) (x : X₁ × X₂) (s' : A.S × B.S) : OPres (whole A B R) where
  G := ()
  x := x
  a := asg A B s
  σ := (A.out s.1, B.out s.2)
  r := asg A B s'

/-- **Formation = admissible coupled edge.**  A present of the coupled whole at readout shared
assignment is valid exactly when `s → s'` on `x` is an admissible step of `RMoore.couple`. -/
theorem valid_iff (s : A.S × B.S) (x : X₁ × X₂) (s' : A.S × B.S) :
    (present A B R s x s').Valid ↔
      (RMoore.couple A B R).adm s ∧ (RMoore.couple A B R).step s x s' ∧
        (RMoore.couple A B R).adm s' := by
  constructor
  · rintro ⟨hl, hr1, hr2, hr3, hr4⟩
    obtain ⟨ha, -, hsa⟩ := hl true trivial
    obtain ⟨hb, -, hsb⟩ := hl false trivial
    exact ⟨⟨ha, hb, hr1⟩, ⟨hsa, hsb⟩, ⟨hr2, hr3, hr4⟩⟩
  · rintro ⟨⟨ha, hb, hr⟩, ⟨hsa, hsb⟩, ⟨ha', hb', hr'⟩⟩
    refine ⟨fun b _ => ?_, hr, ha', hb', hr'⟩
    cases b
    · exact ⟨hb, rfl, hsb⟩
    · exact ⟨ha, rfl, hsa⟩

/-- Every valid present of the coupled whole is of this form, with the shared assignment forced to be
the readout pair of the borne states: **the completion of the shared assignment is unique**. -/
theorem valid_sigma_eq (p : OPres (whole A B R)) (h : p.Valid) :
    p.σ = (A.out (p.a true trivial), B.out (p.a false trivial)) := by
  obtain ⟨hl, -⟩ := h
  obtain ⟨-, h1, -⟩ := hl true trivial
  obtain ⟨-, h2, -⟩ := hl false trivial
  exact Prod.ext h1 h2

/-- A present with a valid shared assignment is determined by borne condition, input and responses. -/
theorem valid_unique_completion (p q : OPres (whole A B R)) (hp : p.Valid) (hq : q.Valid)
    (_hG : p.G = q.G) (_hx : p.x = q.x) (ha : p.a = q.a) : p.σ = q.σ := by
  rw [valid_sigma_eq A B R p hp, valid_sigma_eq A B R q hq, ha]

/-- The borne states of a present of `whole` as a pair. -/
def OPres.state (p : OPres (whole A B R)) : A.S × B.S := (p.a true trivial, p.a false trivial)

/-- The response states of a present of `whole` as a pair. -/
def OPres.next (p : OPres (whole A B R)) : A.S × B.S := (p.r true trivial, p.r false trivial)

theorem asg_state (p : OPres (whole A B R)) : asg A B (OPres.state A B R p) = p.a := by
  funext b h
  cases b <;> rfl

theorem asg_next (p : OPres (whole A B R)) : asg A B (OPres.next A B R p) = p.r := by
  funext b h
  cases b <;> rfl

/-- Every present of the coupled whole is `present s x s'` up to its shared assignment, which is the
readout pair when the present is valid. -/
theorem present_of_valid (p : OPres (whole A B R)) (h : p.Valid) :
    p = present A B R (OPres.state A B R p) p.x (OPres.next A B R p) := by
  cases p with
  | mk G x a σ r =>
    have hσ := valid_sigma_eq A B R ⟨G, x, a, σ, r⟩ h
    have hG : G = () := rfl
    subst hG
    simp only [present]
    have e1 : asg A B (OPres.state A B R ⟨(), x, a, σ, r⟩) = a := asg_state A B R ⟨(), x, a, σ, r⟩
    have e2 : asg A B (OPres.next A B R ⟨(), x, a, σ, r⟩) = r := asg_next A B R ⟨(), x, a, σ, r⟩
    rw [e1, e2]
    simp only [OPres.state] at hσ ⊢
    rw [← hσ]

/-! ## Zero realizations: a formed present need not exist -/

/-- An admissible borne condition of `whole actA inertB forbidExt` at which, for the input "drive to
extended", **no present is formed** (statement is for a `present` with forced readout σ; see `formed_iff_hasSucc` for `¬Formed`; totality of the members is a separate premise). -/
theorem no_formed_present_of_deadlock :
    (RMoore.couple RMoore.actA RMoore.inertB RMoore.forbidExt).adm (false, ()) ∧
    ∀ s' : Bool × Unit, ¬ (present RMoore.actA RMoore.inertB RMoore.forbidExt
        (false, ()) (true, ()) s').Valid := by
  refine ⟨⟨trivial, trivial, rfl⟩, fun s' hv => ?_⟩
  have h := (valid_iff RMoore.actA RMoore.inertB RMoore.forbidExt (false, ()) (true, ()) s').1 hv
  have hst : s'.1 = true := h.2.1.1
  exact absurd h.2.2.2.2 (by simp [RMoore.forbidExt, hst])

/-! ## Input-indexed change versus events -/

/-- **Successive formed presents.**  The second's borne condition is the first's response; the
external input of the second is arbitrary (the input indexes the change). -/
def Succ {A : RMoore (X₁ × Y₂) Y₁} {B : RMoore (X₂ × Y₁) Y₂} {R : A.S → B.S → Prop}
    (p q : OPres (whole A B R)) : Prop :=
  p.Valid ∧ q.Valid ∧ q.a = p.r

/-- Successive presents are exactly consecutive admissible coupled edges. -/
theorem succ_iff (s : A.S × B.S) (x : X₁ × X₂) (s' : A.S × B.S) (y : X₁ × X₂) (s'' : A.S × B.S) :
    Succ (present A B R s x s') (present A B R s' y s'') ↔
      ((RMoore.couple A B R).adm s ∧ (RMoore.couple A B R).step s x s' ∧
        (RMoore.couple A B R).adm s') ∧
      ((RMoore.couple A B R).adm s' ∧ (RMoore.couple A B R).step s' y s'' ∧
        (RMoore.couple A B R).adm s'') := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨(valid_iff A B R s x s').1 h1, (valid_iff A B R s' y s'').1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(valid_iff A B R s x s').2 h1, (valid_iff A B R s' y s'').2 h2, rfl⟩

/-- The edge relation of the coupled account: some input steps `s` to `s'` between admissible states. -/
def Edge (s s' : A.S × B.S) : Prop :=
  (RMoore.couple A B R).adm s ∧ ∃ x, (RMoore.couple A B R).step s x s' ∧
    (RMoore.couple A B R).adm s'

theorem edge_iff (s s' : A.S × B.S) :
    Edge A B R s s' ↔ ∃ x, (present A B R s x s').Valid := by
  constructor
  · rintro ⟨h0, x, h1, h2⟩
    exact ⟨x, (valid_iff A B R s x s').2 ⟨h0, h1, h2⟩⟩
  · rintro ⟨x, h⟩
    obtain ⟨h0, h1, h2⟩ := (valid_iff A B R s x s').1 h
    exact ⟨h0, x, h1, h2⟩

/-- **Reachability in the coupled account is reachability along successive formed presents.** -/
theorem reach_iff_edges (I : (RMoore.couple A B R).S → Prop) (s : (RMoore.couple A B R).S) :
    RMoore.Reach (RMoore.couple A B R) I s ↔
      ∃ s₀, I s₀ ∧ (RMoore.couple A B R).adm s₀ ∧ Relation.ReflTransGen (Edge A B R) s₀ s := by
  constructor
  · intro h
    induction h with
    | init hi ha => exact ⟨_, hi, ha, .refl⟩
    | @step s s' x hr hst ha' ih =>
        obtain ⟨s₀, hi, ha, hc⟩ := ih
        have hadm := RMoore.reach_adm hr
        exact ⟨s₀, hi, ha, .tail hc ⟨hadm, x, hst, ha'⟩⟩
  · rintro ⟨s₀, hi, ha, hc⟩
    induction hc with
    | refl => exact RMoore.Reach.init hi ha
    | tail _ he ih =>
        obtain ⟨-, x, hst, ha'⟩ := he
        exact RMoore.Reach.step x ih hst ha'

/-- A present change that replaces the external input is **not** an `OEvent`: events keep the
exogenous reference, successive coupled presents index the change by it.  (This holds by the definition of `OEvent` for any two presents whose inputs differ; it is not specific to coupling, and the lemma does not itself show such successive presents exist.) -/
theorem succ_not_oevent_of_input_change (al : Allowed (whole A B R))
    (p q : OPres (whole A B R)) (hne : p.x ≠ q.x) : ¬ OEvent al p q := by
  intro h
  exact hne h.2.2.1.symm

/-- **The present readout does not determine the later behaviour.**  Two valid presents with the
same shared assignment (same readouts) have, after the step, different readouts. -/
theorem readout_not_determines_next :
    ∃ (A : RMoore (Unit × Unit) Bool) (B : RMoore (Unit × Bool) Unit)
      (s t s' t' : A.S × B.S),
      (present A B (fun _ _ => True) s ((), ()) s').Valid ∧
      (present A B (fun _ _ => True) t ((), ()) t').Valid ∧
      (present A B (fun _ _ => True) s ((), ()) s').σ =
        (present A B (fun _ _ => True) t ((), ()) t').σ ∧
      (A.out s'.1 ≠ A.out t'.1) := by
  let A : RMoore (Unit × Unit) Bool :=
    ⟨Nat, fun _ => True, fun n _ n' => n' = n + 1, fun n => decide (2 ≤ n)⟩
  let B : RMoore (Unit × Bool) Unit := ⟨Unit, fun _ => True, fun _ _ _ => True, fun _ => ()⟩
  refine ⟨A, B, ((0 : Nat), ()), ((1 : Nat), ()), ((1 : Nat), ()), ((2 : Nat), ()), ?_, ?_, ?_, ?_⟩
  · exact (valid_iff A B _ _ _ _).2 ⟨⟨trivial, trivial, trivial⟩, ⟨rfl, trivial⟩, ⟨trivial, trivial, trivial⟩⟩
  · exact (valid_iff A B _ _ _ _).2 ⟨⟨trivial, trivial, trivial⟩, ⟨rfl, trivial⟩, ⟨trivial, trivial, trivial⟩⟩
  · rfl
  · decide

end

/-! ## Hiding and lifting through Cascade's `RoutesLift` -/

section Lifting
variable {X X' Y Y' : Type}

/-- The unlabelled step relation of an account on its admissible states. -/
def admRel (A : RMoore X Y) : {s : A.S // A.adm s} → {s : A.S // A.adm s} → Prop :=
  fun s s' => ∃ x, A.step s.1 x s'.1

/-- The state map restricted to admissible states, given that it preserves admissibility. -/
def admMap (A : RMoore X Y) (B : RMoore X' Y') (f : A.S → B.S) (h : ∀ s, A.adm s → B.adm (f s)) :
    {s : A.S // A.adm s} → {t : B.S // B.adm t} :=
  fun s => ⟨f s.1, h s.1 s.2⟩

/-- Every admissible target state is the image of an admissible source state. -/
def Hits (A : RMoore X Y) (B : RMoore X' Y') (f : A.S → B.S) : Prop :=
  ∀ t, B.adm t → ∃ s, A.adm s ∧ f s = t

/-- The pushforward along a bisimulation of the source's admissible step relation is the target's,
when every admissible target state is hit. -/
theorem push_admRel {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S}
    {hx : A.S → X → X'} {g : Y → Y'} (hb : RMoore.Bisim A B f hx g) (hh : Hits A B f)
    (a b : {t : B.S // B.adm t}) :
    Relation.Map (admRel A) (admMap A B f hb.1.1) (admMap A B f hb.1.1) a b ↔ admRel B a b := by
  constructor
  · rintro ⟨s, s', ⟨x, hst⟩, rfl, rfl⟩
    exact ⟨hx s.1 x, hb.1.2.1 s.1 x s'.1 s.2 hst s'.2⟩
  · rintro ⟨y, hst⟩
    obtain ⟨s, hs, hfs⟩ := hh a.1 a.2
    have hst' : B.step (f s) y b.1 := by rw [hfs]; exact hst
    obtain ⟨x, s', -, hA, hs', hfs'⟩ := hb.2 s hs y b.1 hst' b.2
    exact ⟨⟨s, hs⟩, ⟨s', hs'⟩, ⟨x, hA⟩, Subtype.ext hfs, Subtype.ext hfs'⟩

/-- **A bisimulation hitting every admissible target state lifts routes.**  Every route of the
target's admissible step relation (`List.IsChain`) is the image of a route of the source's. -/
theorem bisim_routeLifting {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S}
    {hx : A.S → X → X'} {g : Y → Y'} (hb : RMoore.Bisim A B f hx g) (hh : Hits A B f) :
    Cascade.Coarsening.RoutesLift (admMap A B f hb.1.1) (admRel A) := by
  have key : ∀ (ys : List {t : B.S // B.adm t}) (y0 : {t : B.S // B.adm t})
      (x0 : {s : A.S // A.adm s}), admMap A B f hb.1.1 x0 = y0 →
      List.IsChain (Relation.Map (admRel A) (admMap A B f hb.1.1) (admMap A B f hb.1.1))
        (y0 :: ys) →
      ∃ xs : List {s : A.S // A.adm s},
        (x0 :: xs).map (admMap A B f hb.1.1) = y0 :: ys ∧
        List.IsChain (admRel A) (x0 :: xs) := by
    intro ys
    induction ys with
    | nil =>
        intro y0 x0 hx0 _
        exact ⟨[], by simp [hx0], .singleton _⟩
    | cons y1 t ih =>
        intro y0 x0 hx0 hr
        obtain ⟨hp, hrest⟩ := List.isChain_cons_cons.1 hr
        have hB : admRel B y0 y1 := (push_admRel hb hh y0 y1).1 hp
        obtain ⟨y, hy⟩ := hB
        have hfx : B.step (f x0.1) y y1.1 := by
          have : f x0.1 = y0.1 := congrArg Subtype.val hx0
          rw [this]; exact hy
        obtain ⟨x, s', -, hA, hs', hfs'⟩ := hb.2 x0.1 x0.2 y y1.1 hfx y1.2
        obtain ⟨xs, hxs, hR⟩ := ih y1 ⟨s', hs'⟩ (Subtype.ext hfs') hrest
        refine ⟨⟨s', hs'⟩ :: xs, ?_, ?_⟩
        · simp only [List.map_cons] at hxs ⊢
          rw [hx0, hxs]
        · exact .cons_cons ⟨x, hA⟩ hR
  intro ys hys
  cases ys with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons y0 yt =>
      obtain ⟨s, hs, hfs⟩ := hh y0.1 y0.2
      obtain ⟨xs, hxs, hR⟩ := key yt y0 ⟨s, hs⟩ (Subtype.ext hfs) hys
      exact ⟨⟨s, hs⟩ :: xs, hxs, hR⟩

/-- Such a bisimulation makes the coarse closure agree with the pushed fine closure
(`Cascade.Coarsening.ReachExact`, V2 `Coarsening.Agree`). -/
theorem bisim_agree {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S}
    {hx : A.S → X → X'} {g : Y → Y'} (hb : RMoore.Bisim A B f hx g) (hh : Hits A B f) :
    Cascade.Coarsening.ReachExact (admMap A B f hb.1.1) (admRel A) :=
  Cascade.Coarsening.reachExact_of_routesLift (bisim_routeLifting hb hh)

end Lifting

/-! ## Hiding a member: exact route recovery -/

section Hiding
variable {X₁ X₂ Y₁ Y₂ : Type}

/-- **Exact hiding at a declared interface.**  If `A` ignores the partner's readout, the partner can
always accompany `A` at the fixed value `y₂` (`RMoore.Ext`), and every admissible `A`-state has some
admissible `R`-compatible partner state, then every route of admissible `A`-state changes in the
input-forgotten `A` is the `A`-projection of a route of the coupled account (Cascade `RoutesLift`).
All hypotheses are used; without `Ext` only soundness (`RMoore.abstrB_sound`) holds, and under feedback
the hiding is strictly lossy (`RMoore.abstrB_strict_loss`). -/
theorem hidden_route_exact (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
    (R : A.S → B.S → Prop) (y₂ : Y₂) (hA : RMoore.IgnoresY A) (hE : RMoore.Ext A B R y₂)
    (hC : ∀ a, A.adm a → ∃ b, B.adm b ∧ R a b) :
    Cascade.Coarsening.RoutesLift
      (admMap (RMoore.couple A B R) (RMoore.ign A y₂) Prod.fst
        (RMoore.abstr_exact A B R y₂ hA hE).1.1)
      (admRel (RMoore.couple A B R)) :=
  bisim_routeLifting (RMoore.abstr_exact A B R y₂ hA hE) (by
    intro a ha
    obtain ⟨b, hb, hr⟩ := hC a ha
    exact ⟨(a, b), ⟨ha, hb, hr⟩, rfl⟩)

end Hiding

/-! ## Formation-derived compatibility; swap; ternary wiring -/

section Operations
variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type}

/-- **Formation as admissible-response existence.**  A borne state is formed at input `x` iff it is admissible
and has an admissible successor on `x` (under the supplied member laws and `R`): the supplied admissibility alone does
not give formation.  This is existence of an admissible response, not an independent derivation of physical
compatibility. -/
theorem formed_iff_hasSucc (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
    (R : A.S → B.S → Prop) (s : A.S × B.S) (x : X₁ × X₂) :
    PresentConfig.Formed (W := whole A B R) x () (asg A B s) ↔
      (RMoore.couple A B R).adm s ∧
        ∃ s', (RMoore.couple A B R).step s x s' ∧ (RMoore.couple A B R).adm s' := by
  constructor
  · rintro ⟨σ, r, hv⟩
    have hp := present_of_valid A B R ⟨(), x, asg A B s, σ, r⟩ hv
    have hs : OPres.state A B R ⟨(), x, asg A B s, σ, r⟩ = s := rfl
    rw [hs] at hp
    rw [hp] at hv
    obtain ⟨h0, h1, h2⟩ := (valid_iff A B R s x _).1 hv
    exact ⟨h0, _, h1, h2⟩
  · rintro ⟨h0, s', h1, h2⟩
    exact ⟨_, _, (valid_iff A B R s x s').2 ⟨h0, h1, h2⟩⟩

/-- **Swap preserves formed presents** (all slots swapped with the members). -/
theorem valid_swap (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop)
    (s : A.S × B.S) (x : X₁ × X₂) (s' : A.S × B.S) :
    (present A B R s x s').Valid ↔
      (present B A (fun b a => R a b) s.swap x.swap s'.swap).Valid := by
  rw [valid_iff, valid_iff]
  constructor
  · intro h
    exact ⟨(RMoore.couple_comm A B R).fwd.1 s h.1,
      (RMoore.couple_comm A B R).fwd.2.1 s x s' h.1 h.2.1 h.2.2,
      (RMoore.couple_comm A B R).fwd.1 s' h.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(RMoore.couple_comm A B R).bwd.1 _ h1,
      (RMoore.couple_comm A B R).bwd.2.1 _ _ _ h1 h2 h3,
      (RMoore.couple_comm A B R).bwd.1 _ h3⟩

/-- Members of a ternary whole. -/
inductive M3 where
  | a | b | c

/-- Member state selector for three members. -/
def Sel3 (α β γ : Type) : M3 → Type
  | .a => α
  | .b => β
  | .c => γ

/-- **The organized whole of a ternary wiring**: shared assignment = triple of readouts; each member
reads the other two; the balance is the TERNARY joint admissibility of the borne states and of the
responses. -/
def whole3 (A : RMoore (X₁ × Y₂ × Y₃) Y₁) (B : RMoore (X₂ × Y₁ × Y₃) Y₂)
    (C : RMoore (X₃ × Y₁ × Y₂) Y₃) (R : A.S → B.S → C.S → Prop) : OWhole where
  B := M3
  O := Unit
  mem := fun _ _ => True
  X := X₁ × X₂ × X₃
  St := Sel3 A.S B.S C.S
  S := Y₁ × Y₂ × Y₃
  V := Sel3 A.S B.S C.S
  law := fun m d x σ v =>
    match m, d, v with
    | .a, d, v => A.adm d ∧ σ.1 = A.out d ∧ A.step d (x.1, σ.2.1, σ.2.2) v
    | .b, d, v => B.adm d ∧ σ.2.1 = B.out d ∧ B.step d (x.2.1, σ.1, σ.2.2) v
    | .c, d, v => C.adm d ∧ σ.2.2 = C.out d ∧ C.step d (x.2.2, σ.1, σ.2.1) v
  bal := fun _ _ a r =>
    R (a .a trivial) (a .b trivial) (a .c trivial) ∧
    A.adm (r .a trivial) ∧ B.adm (r .b trivial) ∧ C.adm (r .c trivial) ∧
    R (r .a trivial) (r .b trivial) (r .c trivial)

variable (A : RMoore (X₁ × Y₂ × Y₃) Y₁) (B : RMoore (X₂ × Y₁ × Y₃) Y₂)
  (C : RMoore (X₃ × Y₁ × Y₂) Y₃) (R : A.S → B.S → C.S → Prop)

/-- Triple of member states as a borne condition / response family. -/
def asg3 (s : A.S × B.S × C.S) : ∀ m : M3, True → Sel3 A.S B.S C.S m
  | .a, _ => s.1
  | .b, _ => s.2.1
  | .c, _ => s.2.2

/-- The formed ternary present with the shared assignment forced to the readout triple. -/
def present3 (s : A.S × B.S × C.S) (x : X₁ × X₂ × X₃) (s' : A.S × B.S × C.S) :
    OPres (whole3 A B C R) where
  G := ()
  x := x
  a := asg3 A B C s
  σ := (A.out s.1, B.out s.2.1, C.out s.2.2)
  r := asg3 A B C s'

/-- **Ternary formation = admissible ternary coupled edge.** -/
theorem valid3_iff (s : A.S × B.S × C.S) (x : X₁ × X₂ × X₃) (s' : A.S × B.S × C.S) :
    (present3 A B C R s x s').Valid ↔
      (RMoore.couple3 A B C R).adm s ∧ (RMoore.couple3 A B C R).step s x s' ∧
        (RMoore.couple3 A B C R).adm s' := by
  constructor
  · rintro ⟨hl, hr1, hr2, hr3, hr4, hr5⟩
    obtain ⟨ha, -, hsa⟩ := hl .a trivial
    obtain ⟨hb, -, hsb⟩ := hl .b trivial
    obtain ⟨hc, -, hsc⟩ := hl .c trivial
    exact ⟨⟨ha, hb, hc, hr1⟩, ⟨hsa, hsb, hsc⟩, ⟨hr2, hr3, hr4, hr5⟩⟩
  · rintro ⟨⟨ha, hb, hc, hr⟩, ⟨hsa, hsb, hsc⟩, ⟨ha', hb', hc', hr'⟩⟩
    refine ⟨fun m _ => ?_, hr, ha', hb', hc', hr'⟩
    cases m
    · exact ⟨ha, rfl, hsa⟩
    · exact ⟨hb, rfl, hsb⟩
    · exact ⟨hc, rfl, hsc⟩

/-- **The wired regrouping preserves formation.**  A formed ternary present is exactly an admissible
edge of the binary coupling of (pair, third), under the wiring record's fan-out and regrouped
admissibility (`RMoore.couple3_nested`); all consumed slots and the full ternary condition are kept. -/
theorem valid3_iff_nested (s : A.S × B.S × C.S) (x : X₁ × X₂ × X₃) (s' : A.S × B.S × C.S) :
    (present3 A B C R s x s').Valid ↔
      (RMoore.couple (RMoore.pairAB A B) (RMoore.kindC C)
          (fun (p : A.S × B.S) (c : C.S) => R p.1 p.2 c)).adm
        ((RMoore.couple3_nested A B C R).f s) ∧
      (RMoore.couple (RMoore.pairAB A B) (RMoore.kindC C)
          (fun (p : A.S × B.S) (c : C.S) => R p.1 p.2 c)).step
        ((RMoore.couple3_nested A B C R).f s) ((RMoore.couple3_nested A B C R).hx s x)
        ((RMoore.couple3_nested A B C R).f s') ∧
      (RMoore.couple (RMoore.pairAB A B) (RMoore.kindC C)
          (fun (p : A.S × B.S) (c : C.S) => R p.1 p.2 c)).adm
        ((RMoore.couple3_nested A B C R).f s') := by
  rw [valid3_iff]
  constructor
  · intro h
    exact ⟨(RMoore.couple3_nested A B C R).fwd.1 s h.1,
      (RMoore.couple3_nested A B C R).fwd.2.1 s x s' h.1 h.2.1 h.2.2,
      (RMoore.couple3_nested A B C R).fwd.1 s' h.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(RMoore.couple3_nested A B C R).bwd.1 _ h1,
      (RMoore.couple3_nested A B C R).bwd.2.1 _ _ _ h1 h2 h3,
      (RMoore.couple3_nested A B C R).bwd.1 _ h3⟩

end Operations

end CoupledFormation


end ASIMath
