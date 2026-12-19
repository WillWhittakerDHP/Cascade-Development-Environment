import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.II.Redescription
import CascadeGen9.Books.II.OrderUse
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Applicability

/-!
# Book II · Organizational subjects and routes across a projection-derived redescription (2March07)

STATUS: 2March07 Steward construction, proposed, **not seated**, not self-accepted. Additive: imports
Book II `Redescription` (2March05) and `OrderUse` (1March08) and the proposed Book I chapter
`Applicability` (2March07); none is modified. No location, orientation, physical direction, distance,
geometry, material interface, state or physical law enters. Links are ordered, uninterpreted relations
of one account. The vertex map `π` is a **declared** member-to-whole projection (each fine bearer goes to
the coarse bearer or whole it is merged into); it is a premise, not derived from evidence here.

## Question (B2-R38, with the B1-R29 use)

The relation between fine and coarse organizational accounts was **stipulated** (`R := ⊤`) in the 1March08
uses and derived only case-locally in `PorchColumn`. What does a relation **derived from a declared
structural projection** warrant, what does it not, and how do applicability, applicable answers and route
or mediator witnesses for a named organizational subject behave across it under merge, split or
disappearance of a named whole?

## The derived relation

`ProjStep π s s'`: between **distinct** coarse vertices, the coarse steps are exactly the projected fine
steps (`Relation.Map s π π`). `ProjRel π acc acc' w v := ProjStep π (acc w) (acc' v)`. This is the general
form of `Cases.PorchColumn.rel_iff_projection`. It says nothing on the diagonal.

## Results

1. **What the derived relation warrants** (§1). Step soundness (`stepSound_of_projStep`, the premise of
   `Redescription.every_reach_transfers` and `possible_reach_transfers`), step respect
   (`stepRespect_of_projStep`, the premise of the `OrderUse` projections), and directness at **some**
   representatives (`direct_iff_of_projStep`: a coarse step between distinct vertices iff
   `OrderUse.DirectRealized`). Hence the family transfer `every_reach_of_projRel` **calls**
   `Redescription.every_reach_transfers` with the step premise discharged by the relation itself. The
   relation is functional off the diagonal (`projStep_offdiag_unique`): one fine account has, up to
   coarse self-steps, one coarse partner; a coarse account may have many fine partners.
2. **What it does not warrant.** Length-zero reach after an endpoint merge is no information
   (`merged_endpoints_vacuous`); coarse self-steps are unconstrained, so the relation is one-to-many on
   them and a positive-length coarse self-route is undetermined (`Split.selfloop_undetermined`); a coarse
   route between distinct vertices need not lift into a related fine account (`Split.no_lift`: the
   `FiberConnected` premise of `Redescription.every_lift_across` is not supplied by the relation); chosen-
   endpoint directness is not warranted (`Merge.direct_some_not_chosen`); a fine internal step whose
   coarse self-step is absent breaks `Redescription.StepMaps`, so `Redescription.particular_transfers`
   cannot be called through the relation (`Split.projRel_not_stepMaps`); neither coverage follows. The
   relation relates link (or incidence) structure only: it carries no presence or membership information
   beyond what the projected steps show (`WholeGone.rel_all`).
3. **Stipulated rival** (`Merge.stipulated_breaks`): under `R := ⊤` a fine account whose projected step is
   absent from a coarse account is related to it; both coverages and the fine every-route premise hold,
   step soundness fails, and the coarse conclusion is false. The derived relation does not relate that pair.
4. **Regression on the 1March08 motivating family** (`WallCheck`, regression evidence, not fresh
   evaluation): under the derived relation `OrderUse.Wall`'s `open` is related to `link` and `split` is
   **not**, so `OrderUse.Wall.direct_unrealized` (coarse direct step unrealized in a *related* account)
   depends on the stipulated `Wall.R := ⊤` (`WallCheck.split_not_projRel`).
5. **Merge and an absent bearer, populated abstract family** (`Merge`). Fine bearers `z q p x`; the
   declared projection merges `q` and `p` into the coarse whole `W`. In `fC` the bearer `q` is **absent**
   (nameable at the fine grain, not present in that account; `present` is stipulated and checked
   well-formed against the links, `Merge.present_wf`); `fD` has exactly `fC`'s links with `q` **present
   and isolated**. The derived relation sends `fA`, `fC`, `fD` to `cA` (many-to-one) and `fB` to `cB`.
   * Every-account reach `z ⇝ x` transfers to `Z ⇝ X` through the derived relation
     (`Merge.reach_transfers`).
   * The mediator question "`q` lies on a route from `z` to `x`" is **inapplicable** in `fC` and **false**
     in `fD`: on `{fA, fC}` it is entailed among applicable accounts, while the link encoding (which reads
     an absent `q` as an isolated vertex) gives mixed answers; on `{fA, fD}` it is mixed among applicable
     accounts (`Merge.mediator_inapplicable_vs_false`). `fC` and `fD` have the same links.
   * At the coarse grain `q`'s only correspondent under the projection is the whole `W`. The fine question
     has **no partial reading** there because the co-partners of `cA` split on applicability, and among the
     applicable ones on the answer (`Merge.mediator_unreadable`, calling Book I
     `Applicability.not_partialReadable_of_app_split` and `partialReadable_iff`); the obstruction is the
     split, not a failure of naming.
   * The whole-level question survives: `W` mediates `Z ⇝ X` in the coarse account, and every fine partner
     has **some** member of `W` mediating, but no member of `W` mediates in every partner
     (`Merge.whole_mediates_no_common_member`): one witness per account, not one common witness.
6. **Split of a coarse bearer, a structurally different family** (`Split`): the coarse bearer `B` is
   refined into `b₁ b₂`; both fine accounts are related by the derived relation to both coarse accounts
   (which differ only by a self-step at `B`). The endpoint-merged fine question `b₁ ⇝ b₂` is mixed while its
   projection `B ⇝ B` (reflexive) is entailed (`Split.merge_reach_vacuous`).
7. **Membership, overlap and a whole that disappears, a third family** (`WholeGone`), on
   `Incidence.OrgAccount` membership. The derived relation is taken on the incidence graph
   (`OrgAccount.inc`) under the declared projection merging the fine wholes `Wa`, `Cv` into `K`. Presence of
   a whole is a **separate stipulated premise** (`wpres`), checked well formed against membership
   (`wpres_wf`) and shown independent of it (`presence_not_membership`: a present empty `Cv` in `hZ`, a
   present `Cv` holding `s` but not `i` in `hS`). `hU` (`Cv` absent) and `hZ` (`Cv` present and empty) have
   the **same** membership and incidence, and both are related to the one coarse account, as are all five
   fine accounts (`rel_all`): the derived relation cannot see the difference. "`i` is a member of `Cv`" and
   "`Cv` overlaps `Wa`" are inapplicable in `hU` and false in `hZ` (`membership_inapplicable_vs_false`,
   `overlap_inapplicable_vs_false`); the overlap question has no partial reading at the coarse grain
   (`overlap_unreadable`); the coarse membership of a member in `K` is the aggregate "some fine whole merged
   into `K` has it" in every partner (`membership_aggregates`).

**Pooled accounts.** Coexisting links are not pooled across accounts here; the existing controls are
`Redescription.Examples.legs_in_two_accounts` and `OrderUse.Wall.joins_not_coexisting`.

**Jointly read records.** No record read jointly under one convention enters these queries, so
`Readings.image_jointQ_comm` is not needed for them (Book I `Applicability` docstring).

**Physical wording.** The original challenge (a room, a wall surface, a cavity and cavity air) motivates
the shape of `Merge` only; the bearers here are abstract and no physical passage, dampness, voltage or
connection is inferred from a link or membership.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookII.Applicable

open Cascade.QuestionStatus CascadeGen9.BookI CascadeGen9.BookI.OneStep CascadeGen9.BookI.Summaries
  CascadeGen9.BookI.Correspondence CascadeGen9.BookI.Orders CascadeGen9.BookI.Applicability
  CascadeGen9.BookII.Redescription

universe u v w x

/-! ## §1 The projection-derived relation and what it warrants -/

section Derived

variable {V : Type u} {V' : Type v}

/-- **Projected steps.** Between distinct coarse vertices, the coarse steps are exactly the images of the
fine steps under the declared projection `π`. Nothing is said about coarse self-steps. -/
def ProjStep (π : V → V') (s : V → V → Prop) (s' : V' → V' → Prop) : Prop :=
  ∀ P Q, P ≠ Q → (s' P Q ↔ Relation.Map s π π P Q)

/-- **The derived relation warrants step soundness** (`Redescription.StepSound`). -/
theorem stepSound_of_projStep {π : V → V'} {s : V → V → Prop} {s' : V' → V' → Prop}
    (h : ProjStep π s s') : StepSound π s s' := by
  intro a b hab
  by_cases he : π a = π b
  · exact Or.inl he
  · exact Or.inr ((h _ _ he).mpr ⟨a, b, hab, rfl, rfl⟩)

/-- **The derived relation warrants step respect** (`OrderUse.StepRespect`, the same pattern). -/
theorem stepRespect_of_projStep {π : V → V'} {s : V → V → Prop} {s' : V' → V' → Prop}
    (h : ProjStep π s s') : OrderUse.StepRespect π s s' :=
  stepSound_of_projStep h

/-- **Directness at some representatives.** Between distinct coarse vertices a coarse step holds exactly
when some fine bearer projecting to the first has a direct step to some fine bearer projecting to the
second. -/
theorem direct_iff_of_projStep {π : V → V'} {s : V → V → Prop} {s' : V' → V' → Prop}
    (h : ProjStep π s s') {X Y : V'} (hXY : X ≠ Y) : s' X Y ↔ OrderUse.DirectRealized π s X Y :=
  (h X Y hXY).trans ⟨fun ⟨a, b, hab, ha, hb⟩ => ⟨a, b, ha, hb, hab⟩,
    fun ⟨a, b, ha, hb, hab⟩ => ⟨a, b, hab, ha, hb⟩⟩

/-- **Functional off the diagonal.** Two coarse step relations projected from one fine step relation
agree between distinct vertices. -/
theorem projStep_offdiag_unique {π : V → V'} {s : V → V → Prop} {s₁ s₂ : V' → V' → Prop}
    (h₁ : ProjStep π s s₁) (h₂ : ProjStep π s s₂) {X Y : V'} (hXY : X ≠ Y) : s₁ X Y ↔ s₂ X Y :=
  (h₁ X Y hXY).trans (h₂ X Y hXY).symm

end Derived

section Families

variable {σ : Type u} {τ : Type v} {V : Type w} {V' : Type x}

/-- The account relation **derived** from the declared projection. -/
def ProjRel (π : V → V') (acc : σ → V → V → Prop) (acc' : τ → V' → V' → Prop) : σ → τ → Prop :=
  fun w v => ProjStep π (acc w) (acc' v)

/-- **Every-account reach transfers through the derived relation.** Calls
`Redescription.every_reach_transfers` with the step-soundness premise supplied by the relation and the
common projection as every pair's vertex map. -/
theorem every_reach_of_projRel {π : V → V'} {acc : σ → V → V → Prop} {acc' : τ → V' → V' → Prop}
    {F : σ → Prop} {G : τ → Prop} {a b : V} (hcov : CoveredBy (ProjRel π acc acc') F G)
    (hG : ∃ v, G v) (h : EveryRoute F acc a b) :
    Entailed G (fun v => Relation.ReflTransGen (acc' v) (π a) (π b)) :=
  every_reach_transfers (π := fun _ _ => π) (fun _ _ _ _ hr => stepSound_of_projStep hr)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) hcov hG h

/-- **Length-zero reach after an endpoint merge carries no information**: when the declared projection
sends both endpoints to one coarse vertex, the projected reach holds in every account of every inhabited
coarse family, whatever the fine routes. -/
theorem merged_endpoints_vacuous {π : V → V'} {acc' : τ → V' → V' → Prop} {G : τ → Prop} {a b : V}
    (hab : π a = π b) (hG : ∃ v, G v) :
    Entailed G (fun v => Relation.ReflTransGen (acc' v) (π a) (π b)) :=
  ⟨hG, fun _ _ => hab ▸ .refl⟩

end Families

/-- No route into a vertex with no incoming step (pinned Mathlib `Relation.TransGen.tail'_iff`). -/
theorem not_route_of_no_in {B : Type u} {r : B → B → Prop} {a b : B} (h : ∀ m, ¬ r m b) :
    ¬ Route r a b := fun hr => by
  obtain ⟨m, -, hm⟩ := Relation.TransGen.tail'_iff.mp hr
  exact h m hm

/-! ## §2 Merge and disappearance of a named whole (populated abstract family) -/

namespace Merge

/-- Fine bearers. `q` and `p` are merged into the coarse whole `W`. -/
inductive N | z | q | p | x
  deriving DecidableEq

instance : Fintype N := Fintype.ofList [.z, .q, .p, .x] (by intro v; cases v <;> simp)

/-- Coarse bearers. -/
inductive NC | Z | W | X
  deriving DecidableEq

instance : Fintype NC := Fintype.ofList [.Z, .W, .X] (by intro v; cases v <;> simp)

/-- The declared projection (merge `q`, `p` into `W`). -/
def π : N → NC
  | .z => .Z | .q => .W | .p => .W | .x => .X

/-- Fine accounts. `fA`: `z → q → x` (`p` isolated). `fC`: `z → p → x`, `q` **absent**. `fD`: the same
links as `fC`, `q` **present** and isolated. `fB`: `z → q` only. -/
inductive FA | fA | fC | fD | fB
  deriving DecidableEq

/-- Fine link table. -/
def lkb : FA → N → N → Bool
  | .fA, .z, .q | .fA, .q, .x => true
  | .fC, .z, .p | .fC, .p, .x => true
  | .fD, .z, .p | .fD, .p, .x => true
  | .fB, .z, .q => true
  | _, _, _ => false

/-- Fine links. -/
abbrev lk (f : FA) (a b : N) : Prop := lkb f a b = true

/-- Presence (stipulated): `q` is absent in `fC` (nameable at this grain, not present); every other bearer
is present everywhere. Checked well-formed against the links by `present_wf`. -/
def present : FA → N → Prop
  | .fC, .q => False
  | _, _ => True

/-- **Presence is well formed**: every link joins present bearers. -/
theorem present_wf (f : FA) (a b : N) (h : lk f a b) : present f a ∧ present f b := by
  cases f <;> cases a <;> cases b <;> first | exact ⟨trivial, trivial⟩ | exact absurd h (by decide)

/-- Coarse accounts. `cA`: `Z → W → X`. `cB`: `Z → W` only. -/
inductive CA | cA | cB
  deriving DecidableEq

/-- Coarse link table. -/
def lkCb : CA → NC → NC → Bool
  | .cA, .Z, .W | .cA, .W, .X => true
  | .cB, .Z, .W => true
  | _, _, _ => false

/-- Coarse links. -/
abbrev lkC (c : CA) (P Q : NC) : Prop := lkCb c P Q = true

/-- The derived relation of this family. -/
abbrev R : FA → CA → Prop := ProjRel π lk lkC

/-- **The derived relation, computed.** `fA`, `fC`, `fD` go to `cA` (many-to-one); `fB` to `cB`. -/
theorem R_iff (f : FA) (c : CA) : R f c ↔ (f = .fB ↔ c = .cB) := by
  cases f <;> cases c <;> simp only [R, ProjRel, ProjStep, Relation.Map] <;> decide

/-- The fine family of the three `cA` partners. -/
def Fam : FA → Prop := fun f => f = .fA ∨ f = .fC ∨ f = .fD

theorem route_zx (f : FA) (hf : Fam f) : Route (lk f) .z .x := by
  rcases hf with rfl | rfl | rfl
  · exact .tail (.single (by decide : lk .fA .z .q)) (by decide : lk .fA .q .x)
  · exact .tail (.single (by decide : lk .fC .z .p)) (by decide : lk .fC .p .x)
  · exact .tail (.single (by decide : lk .fD .z .p)) (by decide : lk .fD .p .x)

/-- **Every-account reach transfers through the derived relation** (calls `every_reach_of_projRel`). -/
theorem reach_transfers :
    Entailed (fun c => c = CA.cA) (fun c => Relation.ReflTransGen (lkC c) NC.Z NC.X) :=
  every_reach_of_projRel (π := π) (acc := lk) (acc' := lkC) (F := Fam)
    (G := fun c => c = CA.cA) (a := N.z) (b := N.x)
    (fun c hc => ⟨FA.fA, Or.inl rfl, by subst hc; exact (R_iff FA.fA CA.cA).mpr (by decide)⟩)
    ⟨CA.cA, rfl⟩ ⟨⟨FA.fA, Or.inl rfl⟩, route_zx⟩

/-- **Stipulated rival.** Under `⊤`, `fA` is related to `cB`; both coverages and the fine every-route
premise hold on `{fA}` and `{cB}`, step soundness fails, and the coarse conclusion is false. The derived
relation does not relate `fA` to `cB`. -/
theorem stipulated_breaks :
    CoveredBy (fun (_ : FA) (_ : CA) => True) (fun f => f = .fA) (fun c => c = .cB) ∧
      Covers (fun (_ : FA) (_ : CA) => True) (fun f => f = .fA) (fun c => c = .cB) ∧
      EveryRoute (fun f => f = FA.fA) lk .z .x ∧
      ¬ StepSound π (lk .fA) (lkC .cB) ∧
      ¬ Entailed (fun c => c = CA.cB) (fun c => Relation.ReflTransGen (lkC c) NC.Z NC.X) ∧
      ¬ R .fA .cB := by
  refine ⟨fun _ _ => ⟨.fA, rfl, trivial⟩, fun _ _ => ⟨.cB, rfl, trivial⟩,
    ⟨⟨.fA, rfl⟩, fun f hf => route_zx f (Or.inl hf)⟩, ?_, ?_, ?_⟩
  · intro h
    rcases h .q .x (by decide) with he | hs
    · exact absurd he (by decide)
    · exact absurd hs (by decide)
  · rintro ⟨-, h⟩
    have hr := h .cB rfl
    rcases Relation.ReflTransGen.cases_tail hr with he | ⟨m, -, hm⟩
    · exact absurd he (by decide)
    · cases m <;> exact absurd hm (by decide)
  · rw [R_iff]; decide

/-- The mediator question: `m` lies on a route from `z` to `x`. -/
def via (m : N) (f : FA) : Prop := Route (lk f) .z m ∧ Route (lk f) m .x

theorem not_via_q_fC : ¬ via .q .fC :=
  fun h => not_route_of_no_in (fun m => by cases m <;> decide) h.1

theorem not_via_q_fD : ¬ via .q .fD :=
  fun h => not_route_of_no_in (fun m => by cases m <;> decide) h.1

theorem via_q_fA : via .q .fA :=
  ⟨.single (by decide), .single (by decide)⟩

/-- **Inapplicable versus false.** On `{fA, fC}` the question "`q` mediates" is entailed among the
applicable accounts (`q` is absent in `fC`), while the link encoding, which leaves an absent `q` as an
isolated vertex, answers "no" in `fC` and gives mixed answers. On `{fA, fD}` (`q` present in both, isolated
in `fD`) it is mixed among applicable accounts. `fC` and `fD` have the same links. -/
theorem mediator_inapplicable_vs_false :
    AppEntailed (fun f => f = .fA ∨ f = .fC) (fun f => present f .q) (via .q) ∧
      MixedAnswers (fun f => f = .fA ∨ f = .fC) (via .q) ∧
      MixedAnswers (fun f => f = .fA ∨ f = .fC) (totNo (fun f => present f .q) (via .q)) ∧
      AppMixed (fun f => f = .fA ∨ f = .fD) (fun f => present f .q) (via .q) ∧
      lk .fC = lk .fD := by
  refine ⟨⟨⟨.fA, Or.inl rfl, trivial⟩, ?_⟩, ⟨⟨.fA, Or.inl rfl, via_q_fA⟩,
      ⟨.fC, Or.inr rfl, not_via_q_fC⟩⟩, ?_,
    ⟨⟨FA.fA, ⟨Or.inl rfl, trivial⟩, via_q_fA⟩, ⟨FA.fD, ⟨Or.inr rfl, trivial⟩, not_via_q_fD⟩⟩, ?_⟩
  · rintro f ⟨rfl | rfl, hp⟩
    · exact via_q_fA
    · exact hp.elim
  · refine appEntailed_totNo_mixed ⟨⟨.fA, Or.inl rfl, trivial⟩, ?_⟩ ⟨.fC, Or.inr rfl, id⟩
    rintro f ⟨rfl | rfl, hp⟩
    · exact via_q_fA
    · exact hp.elim
  · funext a b; cases a <;> cases b <;> rfl

/-- **No partial reading at the coarse grain.** Over the derived relation, `cA`'s partners split on the
applicability of "`q` mediates" (`fA` versus `fC`), and, where it applies, on the answer (`fA` versus
`fD`). -/
theorem mediator_unreadable :
    ¬ PartialReadable R Fam (fun c => c = .cA) (fun f => present f .q) (via .q) ∧
      ¬ PartialReadable R (fun f => f = .fA ∨ f = .fD) (fun c => c = .cA)
        (fun f => present f .q) (via .q) := by
  have hA : R .fA .cA := (R_iff _ _).mpr (by decide)
  have hC : R .fC .cA := (R_iff _ _).mpr (by decide)
  have hD : R .fD .cA := (R_iff _ _).mpr (by decide)
  refine ⟨not_partialReadable_of_app_split (a₁ := .fA) (a₂ := .fC) (e := .cA) (Or.inl rfl)
    (Or.inr (Or.inl rfl)) rfl hA hC trivial id, ?_⟩
  rw [partialReadable_iff]
  rintro ⟨-, h⟩
  exact not_via_q_fD ((h .fA .fD .cA (Or.inl rfl) (Or.inr rfl) rfl hA hD trivial trivial).mp via_q_fA)

/-- **Whole-level mediation: one member per account, no common member.** In the coarse account the whole
`W` mediates `Z ⇝ X`; in every `cA` partner some present member of `W` mediates `z ⇝ x`; no member of `W`
mediates in every partner. -/
theorem whole_mediates_no_common_member :
    Entailed (fun c => c = CA.cA)
        (fun c => Route (lkC c) NC.Z NC.W ∧ Route (lkC c) NC.W NC.X) ∧
      Entailed Fam (fun f => ∃ m, π m = .W ∧ present f m ∧ via m f) ∧
      ¬ ∃ m, π m = .W ∧ Entailed Fam (fun f => present f m ∧ via m f) := by
  refine ⟨⟨⟨.cA, rfl⟩, fun c hc => by subst hc; exact ⟨.single (by decide), .single (by decide)⟩⟩,
    ⟨⟨.fA, Or.inl rfl⟩, ?_⟩, ?_⟩
  · rintro f (rfl | rfl | rfl)
    · exact ⟨.q, rfl, trivial, via_q_fA⟩
    · exact ⟨.p, rfl, trivial, .single (by decide), .single (by decide)⟩
    · exact ⟨.p, rfl, trivial, .single (by decide), .single (by decide)⟩
  · rintro ⟨m, hm, -, h⟩
    cases m
    · exact absurd hm (by decide)
    · exact (h .fC (Or.inr (Or.inl rfl))).1
    · exact not_route_of_no_in (fun m => by cases m <;> decide)
        (h .fA (Or.inl rfl)).2.1
    · exact absurd hm (by decide)

/-- **Directness at some representative, not at a chosen one.** In `fD` (related to `cA`) the coarse step
`W → X` is realized by `p → x`, while the present member `q` of `W` has no step to `x`. -/
theorem direct_some_not_chosen :
    R .fD .cA ∧ lkC .cA .W .X ∧ OrderUse.DirectRealized π (lk .fD) .W .X ∧ present .fD .q ∧
      ¬ lk .fD .q .x := by
  have hD : R .fD .cA := (R_iff _ _).mpr (by decide)
  exact ⟨hD, by decide, (direct_iff_of_projStep hD (by decide)).mp (by decide), trivial, by decide⟩

end Merge

/-! ## §3 Split of a coarse bearer (a structurally different family) -/

namespace Split

/-- Fine bearers: `b₁ b₂` refine the coarse bearer `B`. -/
inductive N | a | b₁ | b₂ | c
  deriving DecidableEq

instance : Fintype N := Fintype.ofList [.a, .b₁, .b₂, .c] (by intro v; cases v <;> simp)

/-- Coarse bearers. -/
inductive NC | A | B | C
  deriving DecidableEq

instance : Fintype NC := Fintype.ofList [.A, .B, .C] (by intro v; cases v <;> simp)

/-- The declared projection. -/
def π : N → NC
  | .a => .A | .b₁ => .B | .b₂ => .B | .c => .C

/-- Fine accounts. `g1`: `a → b₁`, `b₂ → c` (no internal step). `g2`: also `b₁ → b₂`. -/
inductive FA | g1 | g2
  deriving DecidableEq

def lkb : FA → N → N → Bool
  | _, .a, .b₁ | _, .b₂, .c => true
  | .g2, .b₁, .b₂ => true
  | _, _, _ => false

abbrev lk (f : FA) (u v : N) : Prop := lkb f u v = true

/-- Coarse accounts: `c0` has `A → B → C`; `c1` adds a self-step at `B`. -/
inductive CA | c0 | c1
  deriving DecidableEq

def lkCb : CA → NC → NC → Bool
  | _, .A, .B | _, .B, .C => true
  | .c1, .B, .B => true
  | _, _, _ => false

abbrev lkC (c : CA) (X Y : NC) : Prop := lkCb c X Y = true

abbrev R : FA → CA → Prop := ProjRel π lk lkC

/-- **Every pair is related**: the derived relation does not constrain coarse self-steps. -/
theorem rel_all (f : FA) (c : CA) : R f c := by
  cases f <;> cases c <;> simp only [R, ProjRel, ProjStep, Relation.Map] <;> decide

/-- **A positive-length coarse self-route is undetermined by the derived relation.** -/
theorem selfloop_undetermined :
    R .g1 .c0 ∧ R .g1 .c1 ∧ Route (lkC .c1) .B .B ∧ ¬ Route (lkC .c0) .B .B := by
  refine ⟨rel_all _ _, rel_all _ _, .single (by decide), fun h => ?_⟩
  obtain ⟨m, hr, hm⟩ := Relation.TransGen.tail'_iff.mp h
  cases m
  · rcases Relation.ReflTransGen.cases_tail hr with he | ⟨k, -, hk⟩
    · exact absurd he (by decide)
    · cases k <;> exact absurd hk (by decide)
  all_goals exact absurd hm (by decide)

/-- **No lift without a same-account fiber connection.** The coarse route `A ⇝ C` holds in `c0`, `g1` is
related to `c0` by the derived relation, and `g1` has no fine route `a ⇝ c` (the fiber `{b₁, b₂}` of `B`
is not connected in `g1`). -/
theorem no_lift : Route (lkC .c0) .A .C ∧ R .g1 .c0 ∧ ¬ Route (lk .g1) .a .c := by
  refine ⟨.tail (.single (by decide : lkC .c0 .A .B)) (by decide : lkC .c0 .B .C), rel_all _ _,
    fun h => ?_⟩
  obtain ⟨m, hr, hm⟩ := Relation.TransGen.tail'_iff.mp h
  cases m
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · rcases Relation.ReflTransGen.cases_tail hr with he | ⟨k, -, hk⟩
    · exact absurd he (by decide)
    · cases k <;> exact absurd hk (by decide)
  · exact absurd hm (by decide)

/-- **The derived relation does not warrant `StepMaps`.** `g2`'s internal step `b₁ → b₂` projects to the
self-step `B → B`, absent in the related `c0`, so `Redescription.particular_transfers` cannot be called. -/
theorem projRel_not_stepMaps : R .g2 .c0 ∧ ¬ StepMaps π (lk .g2) (lkC .c0) :=
  ⟨rel_all _ _, fun h => absurd (h .b₁ .b₂ (by decide)) (by decide)⟩

/-- **Endpoint merge: the projected reach is length zero.** The fine question `b₁ ⇝ b₂` is mixed on
`{g1, g2}`; its projection `B ⇝ B` (reflexive) is entailed on every inhabited coarse family. -/
theorem merge_reach_vacuous :
    MixedAnswers (fun _ => True) (fun f => Route (lk f) .b₁ .b₂) ∧
      Entailed (fun (_ : CA) => True) (fun c => Relation.ReflTransGen (lkC c) (π .b₁) (π .b₂)) := by
  refine ⟨⟨⟨.g2, trivial, .single (by decide)⟩, ⟨.g1, trivial, ?_⟩⟩,
    merged_endpoints_vacuous rfl ⟨.c0, trivial⟩⟩
  exact not_route_of_no_in (fun m => by cases m <;> decide)

end Split

/-! ## §4 Membership, overlap and a whole that disappears -/

namespace WholeGone

/-- Members. -/
inductive Mm | i | s
  deriving DecidableEq

instance : Fintype Mm := Fintype.ofList [.i, .s] (by intro v; cases v <;> simp)

/-- Fine wholes: an outer whole `Wa` and an inner whole `Cv`. -/
inductive FW | Wa | Cv
  deriving DecidableEq

instance : Fintype FW := Fintype.ofList [.Wa, .Cv] (by intro v; cases v <;> simp)

/-- The coarse whole. -/
inductive CW | K
  deriving DecidableEq

instance : Fintype CW := Fintype.ofList [.K] (by intro v; cases v; simp)

/-- Fine accounts. `hN`: `i ∈ Cv`, `i ∈ Wa`, `s ∈ Wa`. `hU`: `i ∈ Wa`, `s ∈ Wa`, `Cv` **absent**. `hE`:
`i ∈ Cv`, `s ∈ Wa`. `hS`: `s ∈ Cv`, `i ∈ Wa`, `s ∈ Wa`. `hZ`: the membership of `hU`, with `Cv`
**present and empty**. -/
inductive HA | hN | hU | hE | hS | hZ
  deriving DecidableEq

def memb : HA → Mm → FW → Bool
  | .hN, .i, .Cv | .hN, .i, .Wa | .hN, .s, .Wa => true
  | .hU, .i, .Wa | .hU, .s, .Wa => true
  | .hE, .i, .Cv | .hE, .s, .Wa => true
  | .hS, .s, .Cv | .hS, .i, .Wa | .hS, .s, .Wa => true
  | .hZ, .i, .Wa | .hZ, .s, .Wa => true
  | _, _, _ => false

/-- Presence of a whole (stipulated, separate from membership): `Cv` is absent in `hU` only. -/
def wpres : HA → FW → Prop
  | .hU, .Cv => False
  | _, _ => True

/-- Fine organizational accounts (membership only). -/
def acc (h : HA) : Incidence.OrgAccount Mm FW :=
  ⟨fun m w => memb h m w = true, fun _ _ => False, fun _ _ => False, fun _ _ => False,
    fun _ _ => False⟩

/-- **Presence is well formed**: a member belongs only to a present whole. -/
theorem wpres_wf (h : HA) (m : Mm) (w : FW) (hm : (acc h).mem m w) : wpres h w := by
  cases h <;> cases m <;> cases w <;> first | exact trivial | exact Bool.false_ne_true hm

/-- **Presence is not membership**: `Cv` is present and empty in `hZ`, and present with `s` but not `i`
in `hS`; `hU` and `hZ` have the same membership. -/
theorem presence_not_membership :
    (wpres .hZ .Cv ∧ ∀ m, ¬ (acc .hZ).mem m .Cv) ∧
      (wpres .hS .Cv ∧ (acc .hS).mem .s .Cv ∧ ¬ (acc .hS).mem .i .Cv) ∧
      ¬ wpres .hU .Cv ∧ (acc .hU).mem = (acc .hZ).mem := by
  refine ⟨⟨trivial, fun m hm => ?_⟩, ⟨trivial, rfl, Bool.false_ne_true⟩, id, ?_⟩
  · cases m <;> exact Bool.false_ne_true hm
  · funext m w; cases m <;> cases w <;> rfl

/-- The coarse account: `i ∈ K`, `s ∈ K`. -/
def accC : Incidence.OrgAccount Mm CW :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

/-- The declared projection: members to themselves, both fine wholes to `K`. -/
def ν : Mm ⊕ FW → Mm ⊕ CW
  | .inl m => .inl m
  | .inr _ => .inr .K

/-- Incidence table of a fine account. -/
def incb (h : HA) : Mm ⊕ FW → Mm ⊕ FW → Bool
  | .inl m, .inr w => memb h m w
  | .inr w, .inl m => memb h m w
  | _, _ => false

/-- Incidence table of the coarse account. -/
def incCb : Mm ⊕ CW → Mm ⊕ CW → Bool
  | .inl _, .inr _ => true
  | .inr _, .inl _ => true
  | _, _ => false

theorem inc_eq (h : HA) : (acc h).inc = fun p q => incb h p q = true := by
  funext p q
  cases p <;> cases q <;> simp [Incidence.OrgAccount.inc, Reach.incStep, incb, acc]

theorem incC_eq : accC.inc = fun p q => incCb p q = true := by
  funext p q
  cases p <;> cases q <;> simp [Incidence.OrgAccount.inc, Reach.incStep, incCb, accC]

/-- The derived relation on the incidence graph (one coarse account, indexed by `Unit`). -/
abbrev R : HA → Unit → Prop := ProjRel ν (fun h => (acc h).inc) (fun _ => accC.inc)

/-- **All five fine accounts are related to the coarse account**: the derived relation is silent on the
inner whole, its presence and its members. -/
theorem rel_all (h : HA) : R h () := by
  show ProjStep ν (acc h).inc accC.inc
  rw [inc_eq, incC_eq]
  cases h <;> simp only [ProjStep, Relation.Map] <;> decide

/-- **Membership of `i` in `Cv`: inapplicable versus false.** On `{hN, hU}` it is entailed among the
accounts where `Cv` is present and mixed once "absent = no" is applied; on `{hN, hZ}` (same membership in
`hZ` as in `hU`, `Cv` present) it is mixed among present accounts; on all five it is mixed among present
accounts. The coarse membership `i ∈ K` is entailed. -/
theorem membership_inapplicable_vs_false :
    AppEntailed (fun h => h = .hN ∨ h = .hU) (fun h => wpres h .Cv) (fun h => (acc h).mem .i .Cv) ∧
      MixedAnswers (fun h => h = .hN ∨ h = .hU)
        (totNo (fun h => wpres h .Cv) (fun h => (acc h).mem .i .Cv)) ∧
      AppMixed (fun h => h = .hN ∨ h = .hZ) (fun h => wpres h .Cv) (fun h => (acc h).mem .i .Cv) ∧
      AppMixed (fun _ => True) (fun h => wpres h .Cv) (fun h => (acc h).mem .i .Cv) ∧
      Entailed (fun (_ : Unit) => True) (fun _ => accC.mem .i .K) := by
  have hE : AppEntailed (fun h => h = .hN ∨ h = .hU) (fun h => wpres h .Cv)
      (fun h => (acc h).mem .i .Cv) := by
    refine ⟨⟨.hN, Or.inl rfl, trivial⟩, ?_⟩
    rintro h ⟨rfl | rfl, hp⟩
    · exact rfl
    · exact hp.elim
  exact ⟨hE, appEntailed_totNo_mixed hE ⟨.hU, Or.inr rfl, id⟩,
    ⟨⟨.hN, ⟨Or.inl rfl, trivial⟩, rfl⟩, ⟨.hZ, ⟨Or.inr rfl, trivial⟩, Bool.false_ne_true⟩⟩,
    ⟨⟨.hN, ⟨trivial, trivial⟩, rfl⟩, ⟨.hS, ⟨trivial, trivial⟩, Bool.false_ne_true⟩⟩,
    ⟨⟨(), trivial⟩, fun _ _ => trivial⟩⟩

theorem overlap_hN : (acc .hN).Overlap .Cv .Wa := ⟨.i, rfl, rfl⟩
theorem overlap_hS : (acc .hS).Overlap .Cv .Wa := ⟨.s, rfl, rfl⟩
theorem not_overlap_hE : ¬ (acc .hE).Overlap .Cv .Wa := by
  rintro ⟨m, h1, h2⟩; cases m <;> first | exact Bool.false_ne_true h1 | exact Bool.false_ne_true h2
theorem not_overlap_hU : ¬ (acc .hU).Overlap .Cv .Wa := by
  rintro ⟨m, h1, -⟩; cases m <;> exact Bool.false_ne_true h1
theorem not_overlap_hZ : ¬ (acc .hZ).Overlap .Cv .Wa := by
  rintro ⟨m, h1, -⟩; cases m <;> exact Bool.false_ne_true h1

/-- **Overlap: inapplicable versus false.** "`Cv` overlaps `Wa`" is entailed among present accounts on
`{hN, hU}` while the membership encoding (an empty whole overlaps nothing) answers "no" in `hU`; it is
mixed among present accounts on `{hS, hZ}` and on `{hN, hE}`. -/
theorem overlap_inapplicable_vs_false :
    AppEntailed (fun h => h = .hN ∨ h = .hU) (fun h => wpres h .Cv)
        (fun h => (acc h).Overlap .Cv .Wa) ∧
      MixedAnswers (fun h => h = .hN ∨ h = .hU) (fun h => (acc h).Overlap .Cv .Wa) ∧
      AppMixed (fun h => h = .hS ∨ h = .hZ) (fun h => wpres h .Cv)
        (fun h => (acc h).Overlap .Cv .Wa) ∧
      AppMixed (fun h => h = .hN ∨ h = .hE) (fun h => wpres h .Cv)
        (fun h => (acc h).Overlap .Cv .Wa) := by
  refine ⟨⟨⟨.hN, Or.inl rfl, trivial⟩, ?_⟩, ⟨⟨.hN, Or.inl rfl, overlap_hN⟩,
      ⟨.hU, Or.inr rfl, not_overlap_hU⟩⟩,
    ⟨⟨.hS, ⟨Or.inl rfl, trivial⟩, overlap_hS⟩, ⟨.hZ, ⟨Or.inr rfl, trivial⟩, not_overlap_hZ⟩⟩,
    ⟨⟨.hN, ⟨Or.inl rfl, trivial⟩, overlap_hN⟩, ⟨.hE, ⟨Or.inr rfl, trivial⟩, not_overlap_hE⟩⟩⟩
  rintro h ⟨rfl | rfl, hp⟩
  · exact overlap_hN
  · exact hp.elim

/-- **No partial reading of the overlap question at the coarse grain**: the coarse account's partners
split on applicability (`hN` versus `hU`). -/
theorem overlap_unreadable :
    ¬ PartialReadable R (fun _ => True) (fun _ => True) (fun h => wpres h .Cv)
      (fun h => (acc h).Overlap .Cv .Wa) :=
  not_partialReadable_of_app_split (a₁ := .hN) (a₂ := .hU) (e := ()) trivial trivial trivial
    (rel_all _) (rel_all _) trivial id

/-- **Coarse membership is the aggregate over merged wholes.** In every partner, `m ∈ K` exactly when some
fine whole projected to `K` has `m`. -/
theorem membership_aggregates (h : HA) (m : Mm) :
    accC.mem m .K ↔ ∃ w : FW, ν (.inr w) = .inr .K ∧ (acc h).mem m w := by
  refine ⟨fun _ => ?_, fun _ => trivial⟩
  cases h <;> cases m
  all_goals first | exact ⟨.Wa, rfl, rfl⟩ | exact ⟨.Cv, rfl, rfl⟩

end WholeGone

/-! ## §5 Regression: the 1March08 motivating family under the derived relation -/

namespace WallCheck

open CascadeGen9.BookII.OrderUse.Wall

/-- `open` is related to `link` by the derived relation. -/
theorem open_projRel : ProjStep ρ (lk .open) (lkC .link) := by
  intro X Y hne
  cases X <;> cases Y
  · exact absurd rfl hne
  · constructor
    · intro h; simp [lkC] at h
    · rintro ⟨u, v, huv, hu, hv⟩
      cases u <;> cases v <;> simp_all [ρ, lk]
  · exact ⟨fun _ => ⟨.surface, .room, trivial, rfl, rfl⟩, fun _ => trivial⟩
  · exact absurd rfl hne

/-- **`split` is not related to `link` by the derived relation**, so `OrderUse.Wall.direct_unrealized`
rests on the stipulated `Wall.R := ⊤`. Calls `OrderUse.Wall.direct_unrealized`. -/
theorem split_not_projRel : ¬ ProjStep ρ (lk .split) (lkC .link) := fun h =>
  direct_unrealized.2.2 ((direct_iff_of_projStep h (by decide)).mp direct_unrealized.1)

end WallCheck

end CascadeGen9.BookII.Applicable
