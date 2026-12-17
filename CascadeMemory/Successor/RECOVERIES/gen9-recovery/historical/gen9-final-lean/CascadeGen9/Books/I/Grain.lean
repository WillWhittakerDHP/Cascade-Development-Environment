import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.OneStep

/-!
# Book I · Laws across an edge, change of grain, and direction across grains (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated. Imports
`CascadeGen9.Books.I.OneStep` (and through it the pinned inherited `Cascade` and Mathlib).

## Question (leads I16, I17, I18)

* **I16.** When a law within each account carries a bearer property across an edge, what does the
  family of accounts warrant about the far end, given separate verdicts on the edge and on the near
  end?
* **I17.** When a fine grain is read at a coarser grain through `π`, which fine qualifications
  survive as coarse qualifications, and what does coarse image membership record?
* **I18.** How do directions and routes at the coarse grain relate to fine steps and fine routes?

## Account (what is stipulated, what is derived)

* **Stipulated (I16).** Accounts `W`, a per-account step `st w a b`, a per-account bearer property
  `P w a`, and the law `Across st P w`: within account `w`, every step carries `P` forward. The law is
  a premise about each account; nothing about physical flow is assumed.
* **Derived (I16).** Entailed edge and entailed `P a` on a family where the law holds give entailed
  `P b` (`across_forward`); entailed edge and entailed `¬ P b` give entailed `¬ P a`
  (`across_backward`). A joint witness (one account with both the edge and `P a`) gives a possible
  `P b` (`across_joint_witness`). Separately possible antecedents give nothing
  (`Examples.across_separate_not_joint`), and with the edge merely possible the backward inference
  fails (`Examples.across_backward_needs_entailed_edge`).
* **Stipulated (I17).** A grain map `π : X → Y`, a fine family `F : Set X` and a fine qualification
  `q : X → Prop`. `Descends F π q` is the stipulated meaning of "the qualification is expressible at
  the coarse grain on `F`".
* **Derived (I17).** Images of intersections are only contained in intersections of images
  (`image_inter_sub`), strictly in general (`Examples.image_inter_strict`). Descent is exactly
  constancy of `q` on the realized fibers (`descends_iff_fiber_constant`), and exactly the inherited
  `Cascade.Determination.Determines` of `q` by `π` on the family (`descends_iff_determines`). Image
  membership `π x₀ ∈ π '' {x | q x}` records only that some member of the fiber qualifies
  (`Examples.image_membership_not_descent`). A descended qualification transfers every verdict of the
  inherited four-status system through `Cascade.Grain.status_of_represented`
  (`status_of_descends`).
* **Definitions kept distinct (I18).** The grain-lifted direct step is `OneStep.Proj π s`; the
  projected route is `ProjectedRoute π s := Relation.TransGen (Proj π s)`; the reconstructed fine
  route is `ReconstructedRoute π s A A'`: some constituent of `A` reaches some constituent of `A'` by
  a fine route.
* **Derived (I18).** Two opposite coarse directions in one account can be realized by different fine
  witness pairs, with no fine pair running both ways (`Examples.two_way_by_different_witnesses`,
  calling `OneStep.Examples.proj_two_way_from_opposite_constituents`). A projected route can join two
  different fine members of one label: the coarse route `X → V → Y` exists, no fine route from `x` to
  `y` exists, the inherited `Cascade.Coarsening.RoutesLift` and `Cascade.Coarsening.ReachExact` both
  fail (`Examples.projected_join`). A witnessed internal step `h → h'` restores the reconstructed fine
  route (`Examples.join_repaired`), but not same-length route lifting
  (`Examples.repair_not_routesLift`).
* **Part to whole: arrangement** (revision r3, pre-freeze; review F19). A `Whole K` is stipulated as
  a set of constituents `parts` and an arrangement `arr` (which constituent feeds which). A whole-level
  property is determined by constituents and arrangement together (`whole_iff_of_same_parts_arr`),
  but not by the constituents alone: two wholes with the same constituents, every constituent passing
  any constituent-level check `P`, differ in arrangement, and the whole-level property holds in one
  and fails in the other (`Examples.whole_fails_constituents_pass`); hence no function of the
  constituent set decides it (`Examples.constituents_not_determine_whole`). A constituent check
  therefore settles a whole-level property only with a separately warranted arrangement premise.
  This complements `Admission.complete_check_extends`, which covers constituent-level properties
  only.

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.Grain

open Cascade.QuestionStatus CascadeGen9.BookI.OneStep

universe u v w

/-! ## Reachability helper -/

/-- A set that contains every step target from `a` and is closed under steps contains every point
reachable from `a`. Used for the negative route claims below and in `Summaries`. -/
theorem transGen_closed {B : Type u} {r : B → B → Prop} {a : B} (S : Set B)
    (h0 : ∀ z, r a z → z ∈ S) (h1 : ∀ z ∈ S, ∀ z', r z z' → z' ∈ S) {z : B}
    (h : Relation.TransGen r a z) : z ∈ S := by
  induction h with
  | single h => exact h0 _ h
  | tail _ h ih => exact h1 _ ih _ h

/-! ## I16 · A law within an account, across an edge -/

section Across

variable {W : Type u} {B : Type v}

/-- The law within account `w`: every step carries the bearer property forward. -/
def Across (st : W → B → B → Prop) (P : W → B → Prop) (w : W) : Prop :=
  ∀ a b, st w a b → P w a → P w b

/-- Some account of the family answers yes. -/
def Possible (F φ : W → Prop) : Prop := ∃ w, F w ∧ φ w

/-- **Forward across an entailed edge.** -/
theorem across_forward {F : W → Prop} {st : W → B → B → Prop} {P : W → B → Prop} {a b : B}
    (hL : ∀ w, F w → Across st P w) (hE : Entailed F (fun w => st w a b))
    (hP : Entailed F (fun w => P w a)) : Entailed F (fun w => P w b) :=
  ⟨hE.1, fun w hw => hL w hw a b (hE.2 w hw) (hP.2 w hw)⟩

/-- **Backward across an entailed edge.** -/
theorem across_backward {F : W → Prop} {st : W → B → B → Prop} {P : W → B → Prop} {a b : B}
    (hL : ∀ w, F w → Across st P w) (hE : Entailed F (fun w => st w a b))
    (hN : Entailed F (fun w => ¬ P w b)) : Entailed F (fun w => ¬ P w a) :=
  ⟨hE.1, fun w hw hPa => hN.2 w hw (hL w hw a b (hE.2 w hw) hPa)⟩

/-- **A joint witness suffices for possibility.** One account with both the edge and `P a` makes
`P b` possible. -/
theorem across_joint_witness {F : W → Prop} {st : W → B → B → Prop} {P : W → B → Prop} {a b : B}
    (hL : ∀ w, F w → Across st P w) (hJ : Possible F (fun w => st w a b ∧ P w a)) :
    Possible F (fun w => P w b) :=
  let ⟨w, hw, he, hp⟩ := hJ
  ⟨w, hw, hL w hw a b he hp⟩

end Across

/-! ## I17 · Qualifications between grains -/

section Between

variable {X : Type u} {Y : Type v}

/-- The image of an intersection lies in the intersection of the images (inherited Mathlib
`Set.image_inter_subset`). -/
theorem image_inter_sub (π : X → Y) (S T : Set X) : π '' (S ∩ T) ⊆ π '' S ∩ π '' T :=
  Set.image_inter_subset π S T

/-- **Descent.** The fine qualification `q` is expressible on `F` by some coarse qualification read
through `π`. -/
def Descends (F : Set X) (π : X → Y) (q : X → Prop) : Prop :=
  ∃ Q : Y → Prop, ∀ x ∈ F, (q x ↔ Q (π x))

/-- **Descent is constancy on realized fibers.** -/
theorem descends_iff_fiber_constant (F : Set X) (π : X → Y) (q : X → Prop) :
    Descends F π q ↔ ∀ x y, x ∈ F → y ∈ F → π x = π y → (q x ↔ q y) := by
  constructor
  · rintro ⟨Q, hQ⟩ x y hx hy he
    rw [hQ x hx, hQ y hy, he]
  · intro hc
    refine ⟨fun c => ∃ x, x ∈ F ∧ π x = c ∧ q x, fun x hx => ⟨fun h => ⟨x, hx, rfl, h⟩, ?_⟩⟩
    rintro ⟨x', hx', he, hq⟩
    exact (hc x' x hx' hx he).mp hq

/-- **Descent is the inherited determination of `q` by the grain map on the family.** -/
theorem descends_iff_determines (F : Set X) (π : X → Y) (q : X → Prop) :
    Descends F π q ↔ Cascade.Determination.Determines (fun p : {x // x ∈ F} => p.1) π q := by
  rw [descends_iff_fiber_constant]
  constructor
  · intro hc i j he
    exact propext (hc i.1 j.1 i.2 j.2 he)
  · intro hd x y hx hy he
    have : q x = q y := hd (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) he
    rw [this]

/-- **Verdict transfer for a descended qualification.** If `q` agrees on `F` with the coarse `Q`
read through `π`, then every inherited status of `q` over `F` is the status of `Q` over the hidden
family `π '' F`. This instantiates `Cascade.Grain.status_of_represented` with `G := π '' F`. -/
theorem status_of_descends {π : X → Y} {F : Set X} {q : X → Prop} {Q : Y → Prop}
    (hQ : ∀ x ∈ F, (q x ↔ Q (π x))) :
    (Inconsistent F ↔ Inconsistent (π '' F)) ∧
    (Entailed F q ↔ Entailed (π '' F) Q) ∧ (Excluded F q ↔ Excluded (π '' F) Q) ∧
      (MixedAnswers F q ↔ MixedAnswers (π '' F) Q) :=
  Cascade.Grain.status_of_represented (Set.mapsTo_image π F) (Set.surjOn_image π F) hQ

/-- Existential form: a descended qualification has a coarse reading carrying all four statuses. -/
theorem status_of_descends' {π : X → Y} {F : Set X} {q : X → Prop} (hD : Descends F π q) :
    ∃ Q : Y → Prop, (Entailed F q ↔ Entailed (π '' F) Q) ∧
      (Excluded F q ↔ Excluded (π '' F) Q) ∧ (MixedAnswers F q ↔ MixedAnswers (π '' F) Q) :=
  let ⟨Q, hQ⟩ := hD
  ⟨Q, (status_of_descends hQ).2⟩

end Between

/-! ## I18 · Direction and routes across grains (definitions kept distinct) -/

section Routes

variable {C : Type u} {B : Type v}

/-- The projected route: a chain of grain-lifted direct steps (`OneStep.Proj`). -/
def ProjectedRoute (π : C → B) (s : C → C → Prop) (A A' : B) : Prop :=
  Relation.TransGen (Proj π s) A A'

/-- The reconstructed fine route: some constituent of `A` reaches some constituent of `A'` by a
fine route. -/
def ReconstructedRoute (π : C → B) (s : C → C → Prop) (A A' : B) : Prop :=
  ∃ x y, π x = A ∧ π y = A' ∧ Route s x y

end Routes

/-! ## Part to whole: arrangement (revision r3, pre-freeze; review F19) -/

section Arrangement

variable {K : Type u}

/-- **A whole** (revision r3, pre-freeze; review F19): its constituents and their arrangement
(`arr x y`: constituent `x` feeds constituent `y`). Both components are stipulated. -/
structure Whole (K : Type u) where
  parts : K → Prop
  arr : K → K → Prop

/-- Every constituent of the whole passes the constituent-level check `P`. -/
def ConstituentsPass (P : K → Prop) (w : Whole K) : Prop := ∀ k, w.parts k → P k

/- (Revision r4 note, review N3: this holds only because `Whole` records exactly parts and
arrangement. A physical whole-level property can also depend on an operating condition outside
`Whole` (an external review artefact on [case id withheld], not a declaration of this tree); the lemma does
not say parts and arrangement suffice physically.)
-/
/-- **Constituents and arrangement together determine every whole-level property** (revision r3,
pre-freeze; review F19). -/
theorem whole_iff_of_same_parts_arr (Φ : Whole K → Prop) {w₁ w₂ : Whole K}
    (hp : w₁.parts = w₂.parts) (ha : w₁.arr = w₂.arr) : Φ w₁ ↔ Φ w₂ := by
  cases w₁; cases w₂
  cases hp; cases ha
  exact Iff.rfl

end Arrangement

namespace Examples

/-! ### I16 countermodels -/

inductive Pt | a | b
  deriving DecidableEq

/-- Account `true` has the edge `a → b`; account `false` has no edge. -/
def edgeAcc : Bool → Pt → Pt → Prop
  | true, .a, .b => True
  | _, _, _ => False

/-- `P a` holds only in account `false`; `P b` holds nowhere. -/
def propAcc : Bool → Pt → Prop
  | false, .a => True
  | _, _ => False

def univF : Bool → Prop := fun _ => True

theorem across_holds : ∀ w, Across edgeAcc propAcc w := by
  intro w x y h hp
  cases w <;> cases x <;> cases y <;> first | exact hp | exact h.elim

/-- **Separately possible antecedents do not give the conclusion.** The law holds in every
account, the edge is possible, `P a` is possible, yet `P b` is excluded: no account has both. -/
theorem across_separate_not_joint :
    (∀ w, Across edgeAcc propAcc w) ∧ Possible univF (fun w => edgeAcc w .a .b) ∧
      Possible univF (fun w => propAcc w .a) ∧ Excluded univF (fun w => propAcc w .b) ∧
      ¬ Possible univF (fun w => edgeAcc w .a .b ∧ propAcc w .a) := by
  refine ⟨across_holds, ⟨true, trivial, trivial⟩, ⟨false, trivial, trivial⟩,
    ⟨⟨true, trivial⟩, fun w _ h => ?_⟩, ?_⟩
  · cases w <;> exact h
  · rintro ⟨w, _, he, hp⟩
    cases w
    · exact he
    · exact hp

/-- **Backward inference needs an entailed edge.** On the same family, `¬ P b` is entailed and the
law holds, but the edge is only mixed and `¬ P a` is mixed. -/
theorem across_backward_needs_entailed_edge :
    MixedAnswers univF (fun w => edgeAcc w .a .b) ∧ Entailed univF (fun w => ¬ propAcc w .b) ∧
      MixedAnswers univF (fun w => ¬ propAcc w .a) :=
  ⟨⟨⟨true, trivial, trivial⟩, ⟨false, trivial, fun h => h⟩⟩,
    ⟨⟨true, trivial⟩, fun w _ h => by cases w <;> exact h⟩,
    ⟨⟨true, trivial, fun h => h⟩, ⟨false, trivial, fun h => h trivial⟩⟩⟩

/-! ### I17 countermodels -/

/-- **Strict image/intersection.** Two distinct components mapped to one roof: the images meet,
the components do not. -/
theorem image_inter_strict :
    ¬ ((fun _ : Bool => ()) '' {true} ∩ (fun _ : Bool => ()) '' {false} ⊆
      (fun _ : Bool => ()) '' ({true} ∩ {false})) := by
  intro h
  obtain ⟨x, hx, _⟩ := h ⟨⟨true, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩
  have h1 : x = true := hx.1
  have h2 : x = false := hx.2
  exact Bool.noConfusion (h1.symm.trans h2)

/-- **Image membership records only some witness.** The roof `()` is in the image of the
qualifying set, `false` maps to it and does not qualify, and the qualification does not descend. -/
theorem image_membership_not_descent :
    (fun _ : Bool => ()) false ∈ (fun _ : Bool => ()) '' {x | x = true} ∧ ¬ (false = true) ∧
      ¬ Descends Set.univ (fun _ : Bool => ()) (fun x => x = true) := by
  refine ⟨⟨true, rfl, rfl⟩, Bool.false_ne_true, fun hD => ?_⟩
  have := (descends_iff_fiber_constant _ _ _).mp hD true false trivial trivial rfl
  exact Bool.false_ne_true (this.mp rfl)

/-! ### I18 (a) Two coarse directions from different fine witnesses -/

open OneStep.Examples in
/-- **Two coarse directions, different fine witnesses.** In one account the coarse steps `X → V`
and `V → X` both hold (`proj_two_way_from_opposite_constituents`); every fine pair realizing
`X → V` is `(x₁, y)`, every fine pair realizing `V → X` is `(y, x₂)`, and no fine pair runs both
ways. -/
theorem two_way_by_different_witnesses :
    (Proj π₂ oppositeFine .X .V ∧ Proj π₂ oppositeFine .V .X) ∧
    (∀ u v, π₂ u = .X → π₂ v = .V → oppositeFine u v → u = .x₁ ∧ v = .y) ∧
    (∀ u v, π₂ u = .V → π₂ v = .X → oppositeFine u v → u = .y ∧ v = .x₂) ∧
    ¬ ∃ u v, oppositeFine u v ∧ oppositeFine v u := by
  refine ⟨proj_two_way_from_opposite_constituents, ?_, ?_, ?_⟩
  · intro u v hu hv h
    cases u <;> cases v <;> first | exact ⟨rfl, rfl⟩ | exact h.elim | exact absurd hu (by decide)
  · intro u v hu hv h
    cases u <;> cases v <;> first | exact ⟨rfl, rfl⟩ | exact h.elim | exact absurd hu (by decide)
  · rintro ⟨u, v, h1, h2⟩
    cases u <;> cases v <;> first | exact h1.elim | exact h2.elim

/-! ### I18 (b) Projected join -/

/-- Fine grain: `x`, two different members `h`, `h'` of one label, and `y`. -/
inductive JF | x | h | h' | y
  deriving DecidableEq

inductive JC | X | V | Y
  deriving DecidableEq

def jπ : JF → JC
  | .x => .X
  | .h => .V
  | .h' => .V
  | .y => .Y

/-- Fine steps `x → h` and `h' → y` only. -/
def joinSteps : JF → JF → Prop
  | .x, .h => True
  | .h', .y => True
  | _, _ => False

/-- The same with a witnessed internal step `h → h'`. -/
def repairedSteps : JF → JF → Prop
  | .x, .h => True
  | .h, .h' => True
  | .h', .y => True
  | _, _ => False

theorem no_fine_route_join : ¬ Route joinSteps .x .y := by
  intro hr
  have : JF.y ∈ ({.h} : Set JF) :=
    transGen_closed {.h} (fun z hz => by cases z <;> first | rfl | exact hz.elim)
      (fun z hz z' hz' => by
        have hz : z = .h := hz
        subst hz; cases z' <;> exact hz'.elim) hr
  exact absurd this (by decide)

/-- The coarse chain `[X, V, Y]` is a chain of pushforward steps. -/
theorem coarse_chain : List.IsChain (Relation.Map joinSteps jπ jπ) [.X, .V, .Y] := by
  simp only [List.isChain_cons_cons]
  exact ⟨⟨.x, .h, trivial, rfl, rfl⟩, ⟨.h', .y, trivial, rfl, rfl⟩, List.isChain_singleton _⟩

/-- **Projected join.** The coarse route `X → V → Y` exists (as a projected route of grain-lifted
direct steps); no fine route from `x` to `y` exists and no reconstructed fine route from `X` to `Y`;
the inherited `RoutesLift` and `ReachExact` both fail for this grain map. -/
theorem projected_join :
    Proj jπ joinSteps .X .V ∧ Proj jπ joinSteps .V .Y ∧ ProjectedRoute jπ joinSteps .X .Y ∧
      ¬ Route joinSteps .x .y ∧ ¬ ReconstructedRoute jπ joinSteps .X .Y ∧
      ¬ Cascade.Coarsening.RoutesLift jπ joinSteps ∧
      ¬ Cascade.Coarsening.ReachExact jπ joinSteps := by
  have p1 : Proj jπ joinSteps .X .V := ⟨by decide, .x, .h, rfl, rfl, trivial⟩
  have p2 : Proj jπ joinSteps .V .Y := ⟨by decide, .h', .y, rfl, rfl, trivial⟩
  have hrec : ¬ ReconstructedRoute jπ joinSteps .X .Y := by
    rintro ⟨u, v, hu, hv, hr⟩
    cases u <;> cases v <;> first | exact absurd hu (by decide) | exact absurd hv (by decide) | exact no_fine_route_join hr
  refine ⟨p1, p2, Relation.TransGen.tail (Relation.TransGen.single p1) p2, no_fine_route_join,
    hrec, ?_, ?_⟩
  · intro hL
    obtain ⟨xs, hmap, hc⟩ := hL _ coarse_chain
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hmap
    obtain ⟨ha, hb, hc'⟩ := hmap
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
    obtain ⟨h1, h2⟩ := hc
    cases a <;> cases b <;> cases c <;>
      first | exact absurd ha (by decide) | exact absurd hb (by decide) | exact absurd hc' (by decide) | exact h1.elim | exact h2.elim
  · intro hE
    have hl : Relation.ReflTransGen (Relation.Map joinSteps jπ jπ) .X .Y :=
      (Relation.ReflTransGen.single ⟨.x, .h, trivial, rfl, rfl⟩).tail ⟨.h', .y, trivial, rfl, rfl⟩
    obtain ⟨u, v, hr, hu, hv⟩ := (hE _ _).mp hl
    cases u <;> cases v <;> first | exact absurd hu (by decide) | exact absurd hv (by decide) | exact no_fine_route_join ((Relation.reflTransGen_iff_eq_or_transGen.mp hr).resolve_left
          (by decide))

/-- **Repair by a witnessed internal step.** With `h → h'` added, the fine route `x → h → h' → y`
exists and so does the reconstructed fine route from `X` to `Y`; the internal step is not a
grain-lifted direct step. -/
theorem join_repaired :
    Route repairedSteps .x .y ∧ ReconstructedRoute jπ repairedSteps .X .Y ∧
      ProjectedRoute jπ repairedSteps .X .Y ∧ ¬ Proj jπ repairedSteps .V .V := by
  have hr : Route repairedSteps .x .y :=
    ((Relation.TransGen.single (show repairedSteps .x .h from trivial)).tail
      (show repairedSteps .h .h' from trivial)).tail (show repairedSteps .h' .y from trivial)
  refine ⟨hr, ⟨.x, .y, rfl, rfl, hr⟩, ?_, fun hp => hp.1 rfl⟩
  exact Relation.TransGen.tail
    (Relation.TransGen.single (⟨by decide, .x, .h, rfl, rfl, trivial⟩ : Proj jπ repairedSteps .X .V))
    (⟨by decide, .h', .y, rfl, rfl, trivial⟩ : Proj jπ repairedSteps .V .Y)

/-- **The repair does not give same-length route lifting.** The coarse chain `[X, V, Y]` still has
no fine chain of the same length, because the fine route needs two members of `V`. -/
theorem repair_not_routesLift : ¬ Cascade.Coarsening.RoutesLift jπ repairedSteps := by
  intro hL
  have hch : List.IsChain (Relation.Map repairedSteps jπ jπ) [.X, .V, .Y] := by
    simp only [List.isChain_cons_cons]
    exact ⟨⟨.x, .h, trivial, rfl, rfl⟩, ⟨.h', .y, trivial, rfl, rfl⟩, List.isChain_singleton _⟩
  obtain ⟨xs, hmap, hc⟩ := hL _ hch
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hmap
  obtain ⟨ha, hb, hc'⟩ := hmap
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  obtain ⟨h1, h2⟩ := hc
  cases a <;> cases b <;> cases c <;>
    first | exact absurd ha (by decide) | exact absurd hb (by decide) | exact absurd hc' (by decide) | exact h1.elim | exact h2.elim

/-! ### Part to whole: arrangement countermodel (revision r3, pre-freeze; review F19) -/

/-- Two constituents. -/
inductive Kc | pump | filter
  deriving DecidableEq

/-- The pump feeds the filter. -/
def wFwd : Whole Kc := ⟨fun _ => True, fun x y => x = .pump ∧ y = .filter⟩

/-- Same constituents, reversed arrangement: the filter feeds the pump. -/
def wRev : Whole Kc := ⟨fun _ => True, fun x y => x = .filter ∧ y = .pump⟩

/-- A whole-level property: the pump's output passes through the filter. It is a property of the
arrangement, assigned to no single constituent. -/
def PumpFeedsFilter (w : Whole Kc) : Prop := w.arr .pump .filter

/-- **Every constituent passes, the whole fails** (revision r3, pre-freeze; review F19). For any
constituent-level check `P` that both constituents pass, the two wholes have the same constituents,
each passes `P` on every constituent, and the whole-level property holds in `wFwd` and fails in
`wRev`. -/
theorem whole_fails_constituents_pass (P : Kc → Prop) (hpump : P .pump) (hfilter : P .filter) :
    wFwd.parts = wRev.parts ∧ ConstituentsPass P wFwd ∧ ConstituentsPass P wRev ∧
      wFwd.arr ≠ wRev.arr ∧ PumpFeedsFilter wFwd ∧ ¬ PumpFeedsFilter wRev := by
  have hall : ∀ k, P k := fun k => by cases k <;> assumption
  refine ⟨rfl, fun k _ => hall k, fun k _ => hall k, fun he => ?_, ⟨rfl, rfl⟩, fun h => ?_⟩
  · have : wRev.arr .pump .filter := he ▸ (⟨rfl, rfl⟩ : wFwd.arr .pump .filter)
    cases this.1
  · cases h.1

/-- **The constituents do not determine the whole-level property** (revision r3, pre-freeze; review
F19): no function of the constituent set decides `PumpFeedsFilter`. So neither does the outcome of
any constituent-level check, without an arrangement premise. -/
theorem constituents_not_determine_whole :
    ¬ ∃ g : (Kc → Prop) → Prop, ∀ w, PumpFeedsFilter w ↔ g w.parts := by
  rintro ⟨g, hg⟩
  obtain ⟨hp, -, -, -, hf, hr⟩ := whole_fails_constituents_pass (fun _ => True) trivial trivial
  exact hr ((hg wRev).mpr (hp ▸ (hg wFwd).mp hf))

end Examples

end CascadeGen9.BookI.Grain
