import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.II.Relations
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Lifting

/-!
# Book II · Routes over possible organized accounts, adjacency candidates and lifting (2March03)

STATUS: 2March03 Steward construction, proposed, **not seated**. Imports the integrated Book II
`Relations` (and through it `Organization` and Book I `Patterns`) and the proposed Book I chapter
`Lifting`. No physical mechanism, causal flow, direction of passage, location, orientation, distance
or metric enters: a named relation is uninterpreted, as in 2March01/02.

**2March05 qualification (reopened; prose only, every declaration unchanged; authority: 2March05
commission §2, "Mark the old name and affected consumers as reopened/qualified in the candidate
exposition").** `AdjacencyCandidate` remains a formally defined, retained historical predicate, but its
interpretation as a usable "no intermediate" adjacency candidate is **withdrawn**: its detour routes may
pass through an end, so it is defeated by `x → y → m → y` (2March04
`Incidence.Examples.candidate_defeated_by_endpoint_detour`). Informally (not proved here): for a symmetric
relation the predicate can hold at a step `x – y` only when nothing other than `x`, `y` is reachable from
`x`. The endpoint-avoiding `Incidence.AdjUnmediated` is a different, register-relative reading (informally,
in an undirected grammar it picks out steps with no other path between their ends; not proved here), not a
replacement definition of adjacency. Theorems below that mention the candidate stay
true of the predicate as defined; the "adjacency candidate" wording in this header is historical. No
adjacency is defined in Book II; 2March05 `Redescription` finds no compared direct reading stable under
both splits and merges.

## Question

A family of complete organized accounts (`RelFrame`, several named bearer relations per account) is
given. What does a route by a named relation assert across the family; can the direct named relation
serve as an abstract *adjacency candidate* and what further premise does that need; and when may a
route between wholes (a coarser bearer grain, `RelFrame.coarsen`) be lifted to a route between their
members?

## Source and dependency record (routine v0.1.3 step 3: source first, then the natural book)

* The route notions over a family (`PossibleRoute`, `EveryRoute`, `ParticularRoute`), the account–route
  pairs, the union-of-edges premise, restriction by a record, the summary a restricted query needs and
  the lifting theorems are **Book I-statable** and live in Book I (`Summaries`, `Joins`, proposed
  `Lifting`). They are applied here with `acc := fun s => R.rel n s`; nothing is re-proved.
* One-account lifting is the pinned `Cascade.Coarsening` theory (`FiberConnected`,
  `push_reflTransGen_trans_of_fiberConnected`), called through Book I `Lifting`.
* Book II content: the named relation, membership in a whole, overlap, register expansion along
  `Relations.Extends`, organizational patterns (`RelFrame.Composes`) and the coarsened frame.

## Results

1. **Adjacency candidate.** A direct named relation gives a route (`route_of_rel`, Book I
   `OneStep.route_of_direct`). None of co-membership (2March01 `Organization.Examples.
   membership_not_determine_relation`), overlap (`Organization.Examples.overlap_no_rel`) or a route
   (`Organization.Examples.route_not_direct`) supplies it; they are collected in
   `nothing_weaker_gives_rel`. The **abstract adjacency candidate** (`AdjacencyCandidate`) is per account,
   per pair and per declared register and grain: `a ≠ b`, the direct relation, and **no registered
   intermediate** (`NoIntermediate`). What the direct relation needs *beyond itself* is exactly that
   per-pair premise plus its warrant **(withdrawn 2March05: rests on the withdrawn interpretation; see the
   qualification above)**:
   * **register completeness**: "no registered intermediate" is register-relative — an expansion that
     preserves every listed relation can add an intermediate (`Examples.expansion_adds_intermediate`, along
     2March02 `Relations.Extends`); its warrant must state that the register is complete for intermediates
     at the grain (cf. Book I `Register.RegisterExhaustive`);
   * **grain**: a coarse direct step can hide fine intermediates (r6 `OneStep.Examples.fine_route_coarse_direct`);
   * **a self-composing relation gives no evidence for it**: when the pattern `Composes n n n` (2March02;
     code name `Patterns.MatchesOn`) is matched, the direct relation coincides with routes in every matching account
     (`rel_iff_route_of_composes`), and wherever a mediated route exists the direct relation holds while
     the candidate fails (`composes_mediated_not_candidate`). Matching the pattern is not by itself
     incompatible with adjacency (a frame with a single step matches it vacuously); it only makes the direct
     relation uninformative about mediation.
   No physical adjacency (contact, shared interface, fastening) is defined.
2. **Lifting for named relations.** The coarsened frame's relation is the Book I pushforward
   (`coarsen_rel`); a fine route projects (`coarsen_route_projects`); a coarse route lifts in an account
   that satisfies `FiberConnected` for that relation (`coarsen_lift`), and at family level only with the
   premise in the same account (`coarsen_possible_lift`, `coarsen_every_lift`).
3. **Membership does not supply the lifting premise.** Fixed membership settles co-membership of two
   contacts of one whole while the lifting premise fails and no fine route exists
   (`Examples.membership_not_lift`). This is the lifting counterpart of 2March01's "membership does not
   determine the relation".

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookII.Routes

open Cascade.QuestionStatus CascadeGen9.BookI CascadeGen9.BookI.OneStep CascadeGen9.BookI.Summaries
open CascadeGen9.BookII.Organization CascadeGen9.BookII.Relations

universe u v w

/-! ## §1 Adjacency candidate -/

section Adjacency

variable {σ : Type u} {B : Type v} {ι : Type w} (R : RelFrame σ B ι)

/-- A direct named relation gives a route (Book I, called). -/
theorem route_of_rel {n : ι} {s : σ} {a b : B} (h : R.rel n s a b) : Route (R.rel n s) a b :=
  route_of_direct h

/-- **A self-composing relation is route-closed.** In an account matching the pattern `Composes n n n`,
every route by `n` is a direct `n`. -/
theorem rel_of_route_of_composes {n : ι} {s : σ} (hc : R.Composes n n n s) {a b : B}
    (h : Route (R.rel n s) a b) : R.rel n s a b := by
  induction h with
  | single h => exact h
  | tail _ hbc ih => exact hc _ _ _ ih hbc

/-- **When the self-composition pattern is matched throughout the family** (code name `Patterns.MatchesOn`),
the direct relation coincides with routes in every account, so the direct-relation verdict is the
every-route verdict: it cannot tell a step from a mediated connection. -/
theorem rel_iff_route_of_composes {F : σ → Prop} {n : ι} (hpat : Patterns.MatchesOn F (R.Composes n n n))
    (a b : B) :
    (∀ s, F s → (R.rel n s a b ↔ Route (R.rel n s) a b)) ∧
      (Entailed F (R.Rel n a b) ↔ EveryRoute F (fun s => R.rel n s) a b) := by
  have h : ∀ s, F s → (R.rel n s a b ↔ Route (R.rel n s) a b) := fun s hs =>
    ⟨route_of_direct, rel_of_route_of_composes R (hpat s hs)⟩
  exact ⟨h, ⟨fun he => ⟨he.1, fun s hs => (h s hs).mp (he.2 s hs)⟩,
    fun he => ⟨he.1, fun s hs => (h s hs).mpr (he.2 s hs)⟩⟩⟩

/-- "No registered intermediate": no listed bearer other than the ends is reached from `a` and reaches
`b` by `n` in the account. Register-relative by construction. -/
def NoIntermediate (n : ι) (s : σ) (a b : B) : Prop :=
  ¬ ∃ m, m ≠ a ∧ m ≠ b ∧ Route (R.rel n s) a m ∧ Route (R.rel n s) m b

/-- **The abstract adjacency candidate** (2March03 name, retained) in account `s`, at the declared
register and grain: distinct ends, the direct relation, no registered intermediate. A premise-bearing
definition; its warrant (register completeness at the grain) is external. **Reopened/qualified
(2March04 finding, 2March05 label):** because `NoIntermediate` lets the detours pass through an end, the
predicate is not a usable "no intermediate" adjacency reading; see the module header. -/
def AdjacencyCandidate (n : ι) (s : σ) (a b : B) : Prop :=
  a ≠ b ∧ R.rel n s a b ∧ NoIntermediate R n s a b

/-- **Under self-composition, a mediated route forces the direct relation and defeats the candidate.**
-/
theorem composes_mediated_not_candidate {n : ι} {s : σ} (hc : R.Composes n n n s) {a m b : B}
    (ham : m ≠ a) (hmb : m ≠ b) (h₁ : R.rel n s a m) (h₂ : R.rel n s m b) :
    R.rel n s a b ∧ ¬ AdjacencyCandidate R n s a b :=
  ⟨hc _ _ _ h₁ h₂, fun ⟨_, _, hno⟩ => hno ⟨m, ham, hmb, route_of_direct h₁, route_of_direct h₂⟩⟩

end Adjacency

/-- **Nothing weaker gives the direct relation** (2March01 results, collected): co-membership is
entailed while the relation is mixed; two subsets overlap with no relation at all; a route holds
without the direct (undirected) relation. -/
theorem nothing_weaker_gives_rel :
    (Entailed Organization.Examples.Fsep (Organization.Examples.sep.CoMember .p .q) ∧
      MixedAnswers Organization.Examples.Fsep (Organization.Examples.sep.Rel .p .q)) ∧
    (Overlap (fun (_ : Unit) (x : Organization.Examples.Bx) => x = .p ∨ x = .q)
        (fun _ x => x = .q ∨ x = .r) () ∧
      ∀ x y, ¬ Organization.Examples.bare.rel () x y) ∧
    (Route (Connected (Organization.Examples.chain.rel ())) .p .r ∧
      ¬ Connected (Organization.Examples.chain.rel ()) .p .r) :=
  ⟨⟨Organization.Examples.membership_not_determine_relation.1,
      Organization.Examples.membership_not_determine_relation.2.1⟩,
    Organization.Examples.overlap_no_rel, Organization.Examples.route_not_direct⟩

/-! ## §2 Lifting for named relations across a coarser bearer grain -/

section Lift

variable {σ : Type u} {B : Type v} {G : Type v} {ι : Type w} (R : RelFrame σ B ι) (g : B → G)

/-- The coarsened frame's named relation is the Book I pushforward. -/
theorem coarsen_rel (n : ι) (s : σ) : (R.coarsen g).rel n s = Relation.Map (R.rel n s) g g := rfl

/-- **Projection is sound** (Book I `Coarse.route_projects`). -/
theorem coarsen_route_projects {n : ι} {s : σ} {x y : B} (h : Route (R.rel n s) x y) :
    Route ((R.coarsen g).rel n s) (g x) (g y) :=
  Coarse.route_projects g h

/-- **Lifting in one account** (Book I `Lifting.lift_of_fiberConnected`, i.e. pinned
`Cascade.Coarsening`): under `FiberConnected` for the named relation in the account, a coarse route
between wholes is witnessed by a fine chain between their members. -/
theorem coarsen_lift {n : ι} {s : σ} (hFC : Cascade.Coarsening.FiberConnected g (R.rel n s))
    {A A' : G} (h : Route ((R.coarsen g).rel n s) A A') :
    Relation.Map (Relation.ReflTransGen (R.rel n s)) g g A A' :=
  Lifting.lift_of_fiberConnected hFC h

/-- **Family level: premise and coarse route in the same account** (Book I `Lifting.possible_lift`). -/
theorem coarsen_possible_lift {F : σ → Prop} {n : ι} {A A' : G}
    (h : ∃ s, F s ∧ Cascade.Coarsening.FiberConnected g (R.rel n s) ∧
      Route ((R.coarsen g).rel n s) A A') :
    Grain.Possible F (fun s => Lifting.FineLift (fun s => R.rel n s) g s A A') :=
  Lifting.possible_lift h

/-- **Every lift** (Book I `Lifting.every_lift`): each account keeps its own witnesses. -/
theorem coarsen_every_lift {F : σ → Prop} {n : ι} {A A' : G}
    (hFC : ∀ s, F s → Cascade.Coarsening.FiberConnected g (R.rel n s))
    (h : Entailed F (fun s => Route ((R.coarsen g).rel n s) A A')) :
    Entailed F (fun s => Lifting.FineLift (fun s => R.rel n s) g s A A') :=
  Lifting.every_lift hFC h

end Lift

/-! ## §3 Controls -/

namespace Examples

open CascadeGen9.BookI.Lifting.Examples (Pt Wh gm Bc stB)

/-- One name. -/
inductive Nm1 | n
  deriving DecidableEq

/-- The frame of the borrowed-link control as an organization: every listed bearer is a member of the
whole, and the named relation is `stB`. -/
def frameB : RelFrame Bc Pt Nm1 := ⟨fun _ _ => True, fun _ c => stB c⟩

/-- **Membership does not supply the lifting premise.** A relabelling of Book I
`Lifting.Examples.borrowed_link` in organizational vocabulary: in account `a` both contacts of the whole
`V` are members of the arrangement (co-membership entailed; membership is constant here), the coarsened
relation has a route from `X` to `Y`, the lifting premise fails, and there is no fine route `x → y`. -/
theorem membership_not_lift :
    Entailed (fun _ : Bc => True) ((frameB.frame .n).CoMember .v₁ .v₂) ∧
      Route ((frameB.coarsen gm).rel .n .a) .X .Y ∧
      ¬ Cascade.Coarsening.FiberConnected gm (frameB.rel .n .a) ∧
      ¬ Route (frameB.rel .n .a) .x .y := by
  obtain ⟨hc, -, -, -, hno, hFC⟩ := Lifting.Examples.borrowed_link
  refine ⟨⟨⟨.a, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩, hc, hFC, fun h => hno ⟨.a, trivial, h⟩⟩

/-- Listed bearers `a b`; the relation `n` from `a` to `b`. -/
inductive L2 | a | b
  deriving DecidableEq

def small : RelFrame Unit L2 Nm1 := ⟨fun _ _ => True, fun _ _ x y => x = .a ∧ y = .b⟩

/-- The same arrangement on a register with one more bearer (`none`) lying between `a` and `b`. -/
def large : RelFrame Unit (Option L2) Nm1 :=
  ⟨fun _ _ => True, fun _ _ x y =>
    (x = some .a ∧ y = some .b) ∨ (x = some .a ∧ y = none) ∨ (x = none ∧ y = some .b)⟩

/-- **A register expansion can add an intermediate.** `large` extends `small` along `some` (every listed
relation is preserved, 2March02 `Relations.Extends`); over the listed register `a → b` has no
intermediate, over the expanded register it has one. -/
theorem expansion_adds_intermediate :
    Extends small large some ∧ small.rel .n () .a .b ∧ NoIntermediate small .n () .a .b ∧
      ¬ NoIntermediate large .n () (some .a) (some .b) := by
  refine ⟨fun _ => ⟨fun _ => Iff.rfl, fun _ x y => ?_⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp [large, small]
  · rintro ⟨m, ha, hb, -, -⟩
    cases m <;> simp_all
  · exact fun h => h ⟨none, by simp, by simp, .single (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      .single (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

end Examples

end CascadeGen9.BookII.Routes
