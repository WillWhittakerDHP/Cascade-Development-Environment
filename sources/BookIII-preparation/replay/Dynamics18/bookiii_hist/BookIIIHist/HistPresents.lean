import ASIMath.Components
import ASIMath.PresentConfig
import ASIMath.Move
import ASIMath.Formed

/-!
# HistPresents — consumers of the first draft's "Presents" source theorems (rows D02e, D03, D04, D05, D06b)

Checked against the UNCHANGED historical Dynamics18 tree (`current/replay/Dynamics18`):
`ASIMath.Components`, `ASIMath.PresentConfig`, `ASIMath.Move`, `ASIMath.Organized`, `ASIMath.Formed`.
Everything below is NEW (written in this session); every historical declaration is used under its own name and
is not restated.  No `sorry`, no new axiom.

* **D02e** (draft 2.2, 2.5).  `restr_bijective`: restriction from possible global assignments to compatible
  families is a bijection WHEN every component is read by some member; `restr_not_injective`: it is not
  injective when a centre is read by nobody.  `coupled_exists_iff`, `coupled_factors_of_product`: formation
  under a shared condition on the component centres factors by component exactly when the condition is a product
  of per-component conditions; `twoJunctions_failed_joint`: each component completes, even under the shared
  condition, and there is no joint present.
* **D03** (draft 3).  Instances of `detAt_iff_determinedOn` (determined, open, vacuous);
  `trichotomy_exactly_one`; an instance of `sepObs_iff_reconstructs` both ways; `sum_pooled_iff` /
  `sum_hidden_first`: the order of hiding and pooling changes what is determined; `join_realizable_wrong_key`.
* **D04** (draft 4).  A route whose steps have separate witnesses and no common present
  (`spatial_not_routesLift`), the same route lifted by the temporal reading, the positive direction
  (`one_present_for_route`, `id_routesLift`) and the occupancy premise (`commonWitness_empty_interfaces`).
* **D05** (draft 5).  One whole (`supply`), three typed moves from one present: a relabelling, a removal, a
  switch; what each keeps, which compose, where the side condition and the allowed-move family matter.
* **D06b** (draft 6).  Consumers of `contSufficient_iff_anchoredLifting`; lifting keeps the end key and not the
  end present (`lifting_keeps_key_not_present`); `org_changed_at_event`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cascade.Port.Presents

open ASIMath

/-! ## D02e — compatible families, global assignments, components -/

section D02e

/-- Draft 2.1 (C), in the vocabulary of `ASIMath.CWhole`: one local description (centre, response) per
member, each satisfying that member's law, any two members of one component naming the same centre. -/
abbrev CompatFam (W : CWhole) (x : W.X) (a : ∀ b, W.St b) : Type :=
  {f : ∀ b, W.S × W.V b //
    (∀ b, W.law b (a b) x (f b).1 (f b).2) ∧ ∀ b b', W.κ b = W.κ b' → (f b).1 = (f b').1}

/-- Draft 2.1 (A): a centre for every component and a response for every member, every member's law holding at
its component's centre (the first conjunct of `CPres.Valid`; no balance). -/
abbrev GlobalAsg (W : CWhole) (x : W.X) (a : ∀ b, W.St b) : Type :=
  {g : (W.C → W.S) × (∀ b, W.V b) // ∀ b, W.law b (a b) x (g.1 (W.κ b)) (g.2 b)}

/-- Restriction of a global assignment to the members' blocks. -/
def restr (W : CWhole) (x : W.X) (a : ∀ b, W.St b) (g : GlobalAsg W x a) : CompatFam W x a :=
  ⟨fun b => (g.1.1 (W.κ b), g.1.2 b), g.2, fun _ _ h => congrArg g.1.1 h⟩

/-- **D02e.**  Restriction is injective when every component has a member. -/
theorem restr_injective (W : CWhole) (x : W.X) (a : ∀ b, W.St b) (hκ : Function.Surjective W.κ) :
    Function.Injective (restr W x a) := by
  intro g g' h
  have h' : ∀ b, (g.1.1 (W.κ b), g.1.2 b) = (g'.1.1 (W.κ b), g'.1.2 b) :=
    fun b => congrFun (congrArg Subtype.val h) b
  apply Subtype.ext
  apply Prod.ext
  · funext c
    obtain ⟨b, rfl⟩ := hκ c
    exact congrArg Prod.fst (h' b)
  · funext b
    exact congrArg Prod.snd (h' b)

/-- **D02e.**  Restriction is onto the compatible families when every component has a member. -/
theorem restr_surjective (W : CWhole) (x : W.X) (a : ∀ b, W.St b) (hκ : Function.Surjective W.κ) :
    Function.Surjective (restr W x a) := by
  intro f
  choose sec hsec using hκ
  have e : ∀ b, (f.1 (sec (W.κ b))).1 = (f.1 b).1 := fun b => f.2.2 _ _ (hsec (W.κ b))
  refine ⟨⟨(fun c => (f.1 (sec c)).1, fun b => (f.1 b).2), fun b => ?_⟩, ?_⟩
  · show W.law b (a b) x (f.1 (sec (W.κ b))).1 (f.1 b).2
    rw [e b]
    exact f.2.1 b
  · apply Subtype.ext
    funext b
    show ((f.1 (sec (W.κ b))).1, (f.1 b).2) = f.1 b
    rw [e b]

/-- **D02e (draft Proposition 2.2, with its premise).**  Compatible families ARE possible global assignments —
restriction is a bijection — when every component is read by at least one member. -/
theorem restr_bijective (W : CWhole) (x : W.X) (a : ∀ b, W.St b) (hκ : Function.Surjective W.κ) :
    Function.Bijective (restr W x a) :=
  ⟨restr_injective W x a hκ, restr_surjective W x a hκ⟩

/-- One member in component `false`; component `true` has no member, so its centre is read by nobody. -/
abbrev unreadCentre : CWhole where
  B := Unit
  C := Bool
  κ := fun _ => false
  X := Unit
  St := fun _ => Unit
  S := Bool
  V := fun _ => Unit
  law := fun _ _ _ _ _ => True
  bal := fun _ _ _ _ => True

/-- **D02e (the premise of 2.2 is needed).**  With a centre that no member reads, two different global
assignments restrict to the same compatible family: "C = A" fails as a bijection. -/
theorem restr_not_injective : ¬ Function.Injective (restr unreadCentre () (fun _ => ())) := by
  intro h
  have e := @h ⟨(fun _ => false, fun _ => ()), fun _ => trivial⟩
    ⟨(fun c => c, fun _ => ()), fun _ => trivial⟩ rfl
  have e' : false = true := congrFun (congrArg (fun g => g.1.1) e) true
  exact Bool.noConfusion e'

/-- Formation under a **shared condition** `J` on the tuple of component centres (a condition that no single
component's law or balance contains). -/
def CoupledValid {W : CWhole} (J : (W.C → W.S) → Prop) (p : CPres W) : Prop := p.Valid ∧ J p.σ

/-- **D02e.**  Under a shared condition the responses still complete independently per component, but the
centres are chosen together: a coupled present exists iff ONE tuple of centres satisfies the condition and
completes every component. -/
theorem coupled_exists_iff (W : CWhole) (J : (W.C → W.S) → Prop) (x : W.X) (a : ∀ b, W.St b) :
    (∃ p : CPres W, p.x = x ∧ p.a = a ∧ CoupledValid J p) ↔
      ∃ σ : W.C → W.S, J σ ∧ ∀ c, ∃ r : ∀ b, W.V b, W.CompValid c x a (σ c) r := by
  constructor
  · rintro ⟨p, rfl, rfl, hv, hJ⟩
    exact ⟨p.σ, hJ, fun c => ⟨p.r, compValid_of_valid hv c⟩⟩
  · rintro ⟨σ, hJ, H⟩
    choose r hr using H
    refine ⟨⟨x, a, σ, fun b => r (W.κ b) b⟩, rfl, rfl, ⟨fun b => (hr (W.κ b)).1 b rfl, fun c => ?_⟩, hJ⟩
    have e : (fun (b : W.B) (_ : W.κ b = c) => r (W.κ b) b) = (fun b _ => r c b) := by
      funext b hb
      subst hb
      rfl
    show W.bal c x (fun b _ => a b) (fun b _ => r (W.κ b) b)
    rw [e]
    exact (hr c).2

/-- **D02e (the hypothesis that lets assembly factor by component).**  If the shared condition is a PRODUCT of
per-component conditions `Jc c` (in particular if there is none), a coupled present exists iff every component
has its own completion at a centre meeting its own condition; the completions are chosen independently.  With
`Jc := fun _ _ => True` this is the source's `exists_valid_iff`. -/
theorem coupled_factors_of_product (W : CWhole) (Jc : W.C → W.S → Prop) (x : W.X) (a : ∀ b, W.St b) :
    (∃ p : CPres W, p.x = x ∧ p.a = a ∧ CoupledValid (fun σ => ∀ c, Jc c (σ c)) p) ↔
      ∀ c, ∃ (s : W.S) (r : ∀ b, W.V b), Jc c s ∧ W.CompValid c x a s r := by
  rw [coupled_exists_iff]
  constructor
  · rintro ⟨σ, hJ, H⟩ c
    obtain ⟨r, hr⟩ := H c
    exact ⟨σ c, r, hJ c, hr⟩
  · intro H
    choose s r h using H
    exact ⟨s, fun c => (h c).1, fun c => ⟨r c, (h c).2⟩⟩

/-- Two copies of the draft's two-leg junction (Example 2.7), one per component.  A member is
(junction, leg); leg `false` is the hot leg with law `q_in + T = 2`, leg `true` the cold leg with law
`q_out = T`; the centre of a component is its temperature `T : Fin 3`; the balance of a component is
`q_in = q_out`. -/
abbrev twoJunctions : CWhole where
  B := Bool × Bool
  C := Bool
  κ := Prod.fst
  X := Unit
  St := fun _ => Unit
  S := Fin 3
  V := fun _ => Fin 3
  law := fun b _ _ s v => if b.2 then v = s else v.val + s.val = 2
  bal := fun c _ _ r => r (c, false) rfl = r (c, true) rfl

/-- A junction is formed exactly at temperature 1 with both flows 1 (the draft's "the balance admits 1"). -/
theorem twoJunctions_compValid_iff (c : Bool) (s : Fin 3) (r : Bool × Bool → Fin 3) :
    twoJunctions.CompValid c () (fun _ => ()) s r ↔ s = 1 ∧ r (c, false) = 1 ∧ r (c, true) = 1 := by
  constructor
  · rintro ⟨hl, hb⟩
    have h1 : (r (c, false)).val + s.val = 2 := hl (c, false) rfl
    have h2 : r (c, true) = s := hl (c, true) rfl
    have h3 : r (c, false) = r (c, true) := hb
    rw [h3, h2] at h1
    have hs : s = 1 := Fin.ext (by show s.val = 1; omega)
    subst hs
    exact ⟨rfl, h3.trans h2, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨c', l⟩ h
      obtain rfl : c' = c := h
      cases l
      · show (r (c', false)).val + (1 : Fin 3).val = 2
        rw [h1]
        rfl
      · show r (c', true) = 1
        exact h2
    · show r (c, false) = r (c, true)
      rw [h1, h2]

/-- **D02e (separate-components formation, through the source theorem).**  With no shared condition the two
junctions assemble: each completes on its own and `exists_valid_iff` joins the completions. -/
theorem twoJunctions_formed :
    ∃ p : CPres twoJunctions, p.x = () ∧ p.a = (fun _ => ()) ∧ p.Valid :=
  (exists_valid_iff twoJunctions () (fun _ => ())).2 fun c =>
    ⟨1, fun _ => 1, (twoJunctions_compValid_iff c 1 _).2 ⟨rfl, rfl, rfl⟩⟩

/-- A shared condition coupling the two components: their centres differ. -/
def differ (σ : Bool → Fin 3) : Prop := σ false ≠ σ true

/-- **D02e (failed joint).**  Each junction completes — even at a tuple of centres meeting the shared
condition — and no present of the two junctions is formed under the shared condition. -/
theorem twoJunctions_failed_joint :
    (∀ c : Bool, ∃ (σ : Bool → Fin 3) (r : Bool × Bool → Fin 3),
        differ σ ∧ twoJunctions.CompValid c () (fun _ => ()) (σ c) r) ∧
      ¬ ∃ p : CPres twoJunctions, CoupledValid differ p := by
  constructor
  · intro c
    refine ⟨fun c' => if c' = c then 1 else 0, fun _ => 1, ?_, ?_⟩
    · cases c <;> simp [differ]
    · rw [twoJunctions_compValid_iff]
      simp
  · rintro ⟨p, hv, hJ⟩
    have h : ∀ c, p.σ c = 1 := fun c =>
      ((twoJunctions_compValid_iff c (p.σ c) p.r).1 (compValid_of_valid hv c)).1
    exact hJ ((h false).trans (h true).symm)

/-- **D02e.**  So `differ` is not a product of per-component conditions: the hypothesis of
`coupled_factors_of_product` is what fails, not merely what was not checked. -/
theorem differ_not_product :
    ¬ ∃ Jc : Bool → Fin 3 → Prop, ∀ σ, differ σ ↔ ∀ c, Jc c (σ c) := by
  rintro ⟨Jc, hJc⟩
  have hJ : differ = fun σ => ∀ c, Jc c (σ c) := funext fun σ => propext (hJc σ)
  apply twoJunctions_failed_joint.2
  have key := (coupled_factors_of_product twoJunctions Jc () (fun _ => ())).2 (fun c => by
    obtain ⟨σ, r, hd, hc⟩ := twoJunctions_failed_joint.1 c
    exact ⟨σ c, r, (hJc σ).1 hd c, hc⟩)
  obtain ⟨p, -, -, hp⟩ := key
  exact ⟨p, by rw [hJ]; exact hp⟩

end D02e

/-! ## D03 — a present recorded in part -/

section D03

open ASIMath.PresentConfig

/-- Configurations: the response pairs `(q_in, q_out)` of one two-leg junction.  The description: their
aggregate. -/
abbrev agg (c : Fin 3 × Fin 3) : Nat := c.1.val + c.2.val

/-- The quantity asked about: the hot-leg flow. -/
abbrev qin (c : Fin 3 × Fin 3) : Fin 3 := c.1

/-- **D03 (`detAt_iff_determinedOn`, determined case).**  The aggregate 4 has one realization and fixes the
hot-leg flow; equivalently the flow is determined on the family of realizations of 4. -/
theorem agg_four :
    PresentConfig.Realizable agg 4 ∧ DetAt agg 4 qin ∧
      Cascade.Determination.Determines (fun x : {c : Fin 3 × Fin 3 // agg c = 4} => x.1) agg qin := by
  have h : DetAt agg 4 qin := by
    show ∀ c c' : Fin 3 × Fin 3, agg c = 4 → agg c' = 4 → qin c = qin c'
    decide
  exact ⟨⟨(2, 2), rfl⟩, h, (detAt_iff_determinedOn agg 4 qin).1 h⟩

/-- **D03 (`detAt_iff_determinedOn`, open case).**  The aggregate 2 has several realizations (a hidden
present) and does not fix the hot-leg flow; equivalently the flow is not determined on that family. -/
theorem agg_two :
    Multiple agg 2 ∧ ¬ DetAt agg 2 qin ∧
      ¬ Cascade.Determination.Determines (fun x : {c : Fin 3 × Fin 3 // agg c = 2} => x.1) agg qin := by
  have h : ¬ DetAt agg 2 qin := by
    show ¬ ∀ c c' : Fin 3 × Fin 3, agg c = 2 → agg c' = 2 → qin c = qin c'
    decide
  exact ⟨⟨(0, 2), (1, 1), rfl, rfl, by decide⟩, h, fun hd => h ((detAt_iff_determinedOn agg 2 qin).2 hd)⟩

/-- **D03 (vacuous case; this is where the historical notion and the current `Field.Determined` part).**  The
aggregate 5 is not realizable, and it "fixes" the hot-leg flow all the same: `DetAt` and `Determines` hold
vacuously on an empty family of realizations. -/
theorem agg_five :
    ¬ PresentConfig.Realizable agg 5 ∧ DetAt agg 5 qin ∧
      Cascade.Determination.Determines (fun x : {c : Fin 3 × Fin 3 // agg c = 5} => x.1) agg qin := by
  have h : DetAt agg 5 qin := by
    show ∀ c c' : Fin 3 × Fin 3, agg c = 5 → agg c' = 5 → qin c = qin c'
    decide
  refine ⟨?_, h, (detAt_iff_determinedOn agg 5 qin).1 h⟩
  show ¬ ∃ c : Fin 3 × Fin 3, agg c = 5
  decide

/-- **D03 (draft 3.1 says "exactly one of"; the source's `trichotomy` proves "at least one").**  The three
alternatives are also pairwise exclusive. -/
theorem trichotomy_exactly_one {C W : Type} (d : C → W) (w : W) :
    (¬ PresentConfig.Realizable d w ∧ ¬ Multiple d w) ∨
      (PresentConfig.Realizable d w ∧ AtMostOne d w ∧ ¬ Multiple d w) ∨
      (Multiple d w ∧ PresentConfig.Realizable d w ∧ ¬ AtMostOne d w) := by
  rcases trichotomy d w with h | h | h
  · exact Or.inl ⟨h, fun ⟨c, _, hc, _, _⟩ => h ⟨c, hc⟩⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2, fun ⟨c, c', hc, hc', hne⟩ => hne (h.2 c c' hc hc')⟩)
  · obtain ⟨c, c', hc, hc', hne⟩ := h
    exact Or.inr (Or.inr ⟨⟨c, c', hc, hc', hne⟩, ⟨c, hc⟩, fun hu => hne (hu c c' hc hc')⟩)

/-- Two readings of one shared bit: the first reports it, the second reports its negation. -/
def Rsame (s o : Bool) : Prop := o = s
def Rflip (s o : Bool) : Prop := o = !s
/-- A reading that does not depend on the shared bit. -/
def Rany (_ _ : Bool) : Prop := True

/-- **D03 (`sepObs_iff_reconstructs`, failing side).**  Each of the observed values `true`, `true` is
realizable; no single shared assignment gives both. -/
theorem flip_sep_not_joint : SepObs Rsame Rflip true true ∧ ¬ JointObs Rsame Rflip true true := by
  refine ⟨⟨⟨true, rfl⟩, ⟨false, rfl⟩⟩, ?_⟩
  rintro ⟨s, h1, h2⟩
  cases s
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h2

/-- So, by the source equivalence, these two readings do not reconstruct at the trivial key. -/
theorem flip_not_reconstructs :
    ¬ Reconstructs (X₁ := {o // ASIMath.Realizable Rsame o}) (X₂ := {o // ASIMath.Realizable Rflip o})
        (K := Unit) (Wh := {q : Bool × Bool // JointObs Rsame Rflip q.1 q.2})
        (fun _ => ()) (fun _ => ())
        (fun w => ⟨w.1.1, (sepObs_of_jointObs w.2).1⟩)
        (fun w => ⟨w.1.2, (sepObs_of_jointObs w.2).2⟩) :=
  fun h => flip_sep_not_joint.2
    ((sepObs_iff_reconstructs Rsame Rflip).2 h true true flip_sep_not_joint.1)

/-- **D03 (`sepObs_iff_reconstructs`, holding side).**  When one reading ignores the shared assignment, hiding
before pooling loses nothing, and the readings reconstruct at the trivial key. -/
theorem same_any_reconstructs :
    Reconstructs (X₁ := {o // ASIMath.Realizable Rsame o}) (X₂ := {o // ASIMath.Realizable Rany o})
        (K := Unit) (Wh := {q : Bool × Bool // JointObs Rsame Rany q.1 q.2})
        (fun _ => ()) (fun _ => ())
        (fun w => ⟨w.1.1, (sepObs_of_jointObs w.2).1⟩)
        (fun w => ⟨w.1.2, (sepObs_of_jointObs w.2).2⟩) :=
  (sepObs_iff_reconstructs Rsame Rany).1 fun o₁ _ _ => ⟨o₁, rfl, trivial⟩

/-- The pooled family of observations: pairs given by ONE shared assignment. -/
abbrev Pooled {Sg O₁ O₂ : Type} (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) : Type :=
  {q : O₁ × O₂ // JointObs R₁ R₂ q.1 q.2}

/-- The family obtained by hiding the shared assignment in each reading first and pooling afterwards: pairs
of separately realizable values. -/
abbrev HiddenFirst {Sg O₁ O₂ : Type} (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) : Type :=
  {q : O₁ × O₂ // SepObs R₁ R₂ q.1 q.2}

/-- **D03 (hiding before pooling changes what is determined; the family is named in each clause).**  The
question "are the two observed values equal?" is fixed (to "no") on the pooled family, which is nonempty, and
is not fixed on the family in which the shared assignment was hidden first. -/
theorem order_of_hiding_matters :
    DetAt (fun _ : Pooled Rsame Rflip => ()) () (fun q => q.1.1 == q.1.2) ∧
      PresentConfig.Realizable (fun _ : Pooled Rsame Rflip => ()) () ∧
      ¬ DetAt (fun _ : HiddenFirst Rsame Rflip => ()) () (fun q => q.1.1 == q.1.2) := by
  refine ⟨?_, ⟨⟨(true, false), true, rfl, rfl⟩, rfl⟩, ?_⟩
  · rintro ⟨⟨o₁, o₂⟩, s, h1, h2⟩ ⟨⟨o₁', o₂'⟩, s', h1', h2'⟩ _ _
    obtain rfl : o₁ = s := h1
    obtain rfl : o₂ = !o₁ := h2
    obtain rfl : o₁' = s' := h1'
    obtain rfl : o₂' = !o₁' := h2'
    cases o₁ <;> cases o₁' <;> rfl
  · intro h
    have := h ⟨(true, true), ⟨true, rfl⟩, ⟨false, rfl⟩⟩ ⟨(true, false), ⟨true, rfl⟩, ⟨true, rfl⟩⟩ rfl rfl
    exact absurd this (by decide)

/-- The two legs of the draft's junction (Example 2.7) as readings of the shared temperature. -/
abbrev Rhot (s : Fin 3) (o : Int) : Prop := o = 2 - (s.val : Int)
abbrev Rcold (s : Fin 3) (o : Int) : Prop := o = (s.val : Int)

/-- **D03 (the aggregate, pooled).**  With the temperature shared, the summed observable is fixed: it is 2
(draft 2.7: "the aggregate equals 2 on all three possible global assignments"). -/
theorem sum_pooled_iff (o : Int) : SumJoint Rhot Rcold o ↔ o = 2 := by
  constructor
  · rintro ⟨s, o₁, o₂, h1, h2, e⟩
    have h1' : o₁ = 2 - (s.val : Int) := h1
    have h2' : o₂ = (s.val : Int) := h2
    omega
  · rintro rfl
    exact ⟨1, 1, 1, by decide, by decide, by decide⟩

/-- **D03 (the aggregate, hidden first).**  With the temperature hidden in each leg separately, the summed
observable is open: 0, 2 and 4 are all possible. -/
theorem sum_hidden_first : SumSep Rhot Rcold 0 ∧ SumSep Rhot Rcold 2 ∧ SumSep Rhot Rcold 4 :=
  ⟨⟨0, 0, by decide, ⟨2, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨1, 1, by decide, ⟨1, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨2, 2, by decide, ⟨0, by decide⟩, ⟨2, by decide⟩⟩⟩

/-- Four configurations; the key separates `{0, 1}` from `{2, 3}`. -/
abbrev kap (c : Fin 4) : Bool := decide (2 ≤ c.val)
abbrev fview (c : Fin 4) : Bool := decide (c = 1 ∨ c = 3)
abbrev gview (c : Fin 4) : Bool := decide (c = 1 ∨ c = 2)

/-- **D03 (draft 3.3, caution 1, as a consumer of `join_realizable`).**  The unkeyed criterion holds; the views
`false` and `true` are matched at key `false`; `join_realizable` concludes that some configuration realizes
both; and NO configuration with key `false` does.  The source theorem's conclusion does not carry the key. -/
theorem join_realizable_wrong_key :
    Cascade.Reconstruction.NoSpurious kap fview gview ∧
      Relation.Map Eq fview gview false true ∧
      ¬ ∃ c : Fin 4, kap c = false ∧ fview c = false ∧ gview c = true := by
  have hall : ∀ p q : Bool, ∃ a b : Fin 4, a = b ∧ fview a = p ∧ gview b = q := by decide
  have hns : Cascade.Reconstruction.NoSpurious kap fview gview := fun p q _ => hall p q
  refine ⟨hns, ?_, by decide⟩
  exact join_realizable kap fview gview hns (k := false) ⟨0, 0, rfl, rfl, rfl⟩ ⟨1, 1, rfl, rfl, rfl⟩

end D03

/-! ## D04 — passage through one present -/

section D04

open ASIMath.PresentConfig Cascade.Coarsening

/-- A two-position diverter: position `false` passes `0 → 1`, position `true` passes `1 → 2`. -/
abbrev vStep (c : Bool) (j k : Fin 3) : Prop := (c = false ∧ j = 0 ∧ k = 1) ∨ (c = true ∧ j = 1 ∧ k = 2)

/-- The description that does not record the position. -/
abbrev hide : Bool → Unit := fun _ => ()

/-- **D04.**  Every step of the route `0, 1, 2` has its own witness present. -/
theorem steps_have_witnesses : List.IsChain (Poss hide vStep ()) [0, 1, 2] :=
  .cons_cons ⟨false, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    (.cons_cons ⟨true, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩ (.singleton _))

/-- **D04.**  No single present permits the whole route. -/
theorem no_common_present : ¬ Coherent hide vStep () [0, 1, 2] := by
  rintro ⟨c, _, h⟩
  have h1 : vStep c 0 1 := (List.isChain_cons_cons.1 h).1
  have h2 : vStep c 1 2 := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 h).2).1
  revert h1 h2
  cases c <;> decide

/-- **D04 (separate witnesses are not one present; consumer of `routeLifting_spatial_iff`).**  So the
common-witness condition fails and, by the source equivalence, routes of the described spatial relation do not
all lift to routes through one present. -/
theorem spatial_not_routesLift :
    ¬ CommonWitness hide vStep ∧ ¬ RoutesLift (Read hide) (Spatial vStep) := by
  have h : ¬ CommonWitness hide vStep := fun hc =>
    no_common_present (hc () [0, 1, 2] (by simp) steps_have_witnesses)
  exact ⟨h, fun hl => h ((routeLifting_spatial_iff hide vStep).1 hl)⟩

/-- **D04.**  The same route does lift through the temporal reading, in which the present may change between
steps (`routeLifting_temporal`): that lifting "preserves nothing about a shared configuration". -/
theorem temporal_routesLift : RoutesLift (Read hide) (Temporal hide vStep) :=
  routeLifting_temporal hide vStep fun _ => ⟨false, rfl⟩

/-- **D04 (positive direction, in consumer form).**  Under the common-witness condition a route possible
step by step under a description is the reading of ONE spatial route through one present realizing that
description. -/
theorem one_present_for_route {C J W : Type} {d : C → W} {Step : C → J → J → Prop}
    (h : CommonWitness d Step) {w : W} {js : List J} (hne : js ≠ [])
    (hposs : List.IsChain (Poss d Step w) js) :
    ∃ c : C, d c = w ∧ List.IsChain (Spatial Step) (js.map fun j => (c, j)) ∧
      (js.map fun j => (c, j)).map (Read d) = js.map fun j => (w, j) := by
  obtain ⟨c, hc, hr⟩ := h w js hne hposs
  refine ⟨c, hc, isRoute_map (fun j => (c, j)) (fun a b hab => ⟨rfl, hab⟩) js hr, ?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  show (d c, j) = (w, j)
  rw [hc]

/-- **D04.**  A description that records the present has the common-witness property, for any permission
relation. -/
theorem id_commonWitness {C J : Type} (Step : C → J → J → Prop) : CommonWitness (id : C → C) Step := by
  intro w js _ hr
  exact ⟨w, rfl, isRoute_mono (fun a b ⟨c, hc, hs⟩ => by rw [← show c = w from hc]; exact hs) js hr⟩

/-- **D04 (the diverter again, with its position recorded).**  Every route of the described spatial relation
lifts. -/
theorem id_routesLift : RoutesLift (Read (id : Bool → Bool)) (Spatial vStep) :=
  (routeLifting_spatial_iff id vStep).2 (id_commonWitness vStep)

/-- **D04 (occupancy, with its premise).**  Over a NONEMPTY interface type the common-witness condition
includes that every description is realized. -/
theorem realizable_of_commonWitness {C J W : Type} [Nonempty J] {d : C → W} {Step : C → J → J → Prop}
    (h : CommonWitness d Step) (w : W) : PresentConfig.Realizable d w := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨c, hc, _⟩ := h w [j] (by simp) (.singleton _)
  exact ⟨c, hc⟩

/-- **D04 (the premise is needed).**  With no interface at all, the common-witness condition and route lifting
hold while the description `()` has no realization.  The draft's "the condition includes that every description
is realized" drops the source docstring's "over a nonempty interface type". -/
theorem commonWitness_empty_interfaces :
    CommonWitness (fun _ : Empty => ()) (fun (_ : Empty) (_ _ : Empty) => True) ∧
      RoutesLift (Read (fun _ : Empty => ())) (Spatial fun (_ : Empty) (_ _ : Empty) => True) ∧
      ¬ PresentConfig.Realizable (fun _ : Empty => ()) () := by
  have h : CommonWitness (fun _ : Empty => ()) (fun (_ : Empty) (_ _ : Empty) => True) := by
    intro w js hne _
    cases js with
    | nil => exact absurd rfl hne
    | cons j _ => exact j.elim
  exact ⟨h, (routeLifting_spatial_iff _ _).2 h, fun ⟨c, _⟩ => c.elim⟩

end D04

/-! ## D05 — typed edits: a relabelling, a removal and a switch on one present -/

section D05

open ASIMath.Move

/-- Membership of the example: the valve (`false`) belongs to every organization; the branch (`true`) to
organizations `0` and `1` and not to `2`. -/
def memB (G : Fin 3) (b : Bool) : Bool := !b || decide (G ≠ 2)

/-- **One whole for all three edits.**  A fixed supply of `2` is divided among the open paths.
Participants: a valve and a branch, each with installed datum "open?".  Organizations `0` and `1` are the same
arrangement (valve and branch) under two names; organization `2` is the valve alone.  The shared assignment
`σ` is the flow per open path; a member's response is `σ` if it is open and `0` if not; the balance is that the
responses sum to the supply. -/
abbrev supply : OWhole where
  B := Bool
  O := Fin 3
  mem := fun G b => memB G b = true
  X := Unit
  St := fun _ => Bool
  S := Nat
  V := fun _ => Nat
  law := fun _ a _ σ r => r = if a then σ else 0
  bal := fun G _ _ r => r false rfl + (if h : memB G true = true then r true h else 0) = 2

/-- A borne condition: valve datum `v`, branch datum `w` (never read where the branch is not a member). -/
def asg (G : Fin 3) (v w : Bool) : Asg supply.St (supply.mem G) := fun b _ => bif b then w else v

/-- Responses: valve `rv`, branch `rb`. -/
def resp (G : Fin 3) (rv rb : Nat) : ∀ b, supply.mem G b → supply.V b := fun b _ => bif b then rb else rv

theorem mem0_all (b : Bool) : supply.mem 0 b := by cases b <;> rfl
theorem mem1_all (b : Bool) : supply.mem 1 b := by cases b <;> rfl
theorem not_mem2_branch : ¬ supply.mem 2 true := fun h => Bool.noConfusion h

/-- The starting present: organization `0`, both open, one unit of flow through each. -/
theorem start_valid : OPres.Valid (W := supply) ⟨0, (), asg 0 true true, 1, resp 0 1 1⟩ :=
  ⟨fun b _ => by cases b <;> rfl, rfl⟩

/-- After relabelling: organization `1`, the same data, the same completion. -/
theorem relabelled_valid : OPres.Valid (W := supply) ⟨1, (), asg 1 true true, 1, resp 1 1 1⟩ :=
  ⟨fun b _ => by cases b <;> rfl, rfl⟩

/-- After removing the branch: organization `2`, valve open, all the supply through the valve. -/
theorem removed_valid : OPres.Valid (W := supply) ⟨2, (), asg 2 true true, 2, resp 2 2 0⟩ :=
  ⟨fun b h => by
    cases b
    · rfl
    · exact absurd h not_mem2_branch, rfl⟩

/-- After closing the branch: organization `0`, branch closed, all the supply through the valve. -/
theorem switched_valid : OPres.Valid (W := supply) ⟨0, (), asg 0 true false, 2, resp 0 2 0⟩ :=
  ⟨fun b _ => by cases b <;> rfl, rfl⟩

/-- **The redescription**: a frame move between the two names of one arrangement; nobody may enter. -/
def relabel : Mv supply.os supply.St (0 : Fin 3) (1 : Fin 3) := Mv.frame fun _ _ => False

/-- **The equipment edit**: a frame move to the organization without the branch; nobody may enter. -/
def remove : Mv supply.os supply.St (0 : Fin 3) (2 : Fin 3) := Mv.frame fun _ _ => False

/-- **The state transition**: within one organization the branch's datum is toggled; the valve is framed. -/
def switch : Mv supply.os supply.St (0 : Fin 3) (0 : Fin 3) :=
  ⟨fun b x y => y = if b then !x else x, fun _ _ => False⟩

/-- Reinstalling the branch: a frame move back; an entering member is admitted closed. -/
def reinstall : Mv supply.os supply.St (2 : Fin 3) (0 : Fin 3) := Mv.frame fun _ y => y = false

/-- An installation whose admission condition nothing satisfies. -/
def blockedInstall : Mv supply.os supply.St (2 : Fin 3) (0 : Fin 3) := Mv.frame fun _ _ => False

/-- Closing the valve of the valve-alone organization. -/
def closeValve : Mv supply.os supply.St (2 : Fin 3) (2 : Fin 3) := ⟨fun _ _ y => y = false, fun _ _ => False⟩

/-! ### What each transport is -/

/-- **D05.**  The relabelling transports a borne condition exactly to its copy. -/
theorem relabel_tr_iff (a : Asg supply.St (supply.mem 0)) (a' : Asg supply.St (supply.mem 1)) :
    Tr relabel a a' ↔ ∀ b (h0 : supply.mem 0 b) (h1 : supply.mem 1 b), a b h0 = a' b h1 :=
  ⟨fun t => t.1, fun h => ⟨h, fun b _ hn => absurd (mem0_all b) hn⟩⟩

/-- **D05.**  The removal keeps the valve's datum and drops the branch's. -/
theorem remove_tr_iff (a : Asg supply.St (supply.mem 0)) (a' : Asg supply.St (supply.mem 2)) :
    Tr remove a a' ↔ a' false rfl = a false rfl := by
  constructor
  · intro t
    exact (t.1 false rfl rfl).symm
  · intro h
    refine ⟨fun b hG hH => ?_, fun b _ hn => absurd (mem0_all b) hn⟩
    cases b
    · exact h.symm
    · exact absurd hH not_mem2_branch

/-- **D05.**  The switch keeps the valve's datum and negates the branch's. -/
theorem switch_tr_iff (a a' : Asg supply.St (supply.mem 0)) :
    Tr switch a a' ↔ a' false rfl = a false rfl ∧ a' true rfl = !(a true rfl) := by
  constructor
  · intro t
    exact ⟨t.1 false rfl rfl, t.1 true rfl rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun b hG hH => ?_, fun b _ hn => absurd (mem0_all b) hn⟩
    cases b
    · exact h1
    · exact h2

/-! ### What formation re-establishes -/

/-- At the valve-alone organization a formed present has the valve open and `σ = 2`. -/
theorem valid_two {a : Asg supply.St (supply.mem 2)} {σ : Nat} {r : ∀ b, supply.mem 2 b → Nat}
    (hv : OPres.Valid (W := supply) ⟨2, (), a, σ, r⟩) : a false rfl = true ∧ σ = 2 := by
  have h1 : r false rfl = if a false rfl = true then σ else 0 := hv.1 false rfl
  have h2 : r false rfl + 0 = 2 := hv.2
  by_cases ha : a false rfl = true
  · simp [ha] at h1
    exact ⟨ha, by omega⟩
  · simp [ha] at h1
    exfalso
    omega

/-- At organization `0` a formed present has `σ = 1` with both open, or `σ = 2` with exactly one open. -/
theorem valid_zero {a : Asg supply.St (supply.mem 0)} {σ : Nat} {r : ∀ b, supply.mem 0 b → Nat}
    (hv : OPres.Valid (W := supply) ⟨0, (), a, σ, r⟩) :
    (a false rfl = true ∧ a true rfl = true ∧ σ = 1) ∨ (a false rfl ≠ a true rfl ∧ σ = 2) := by
  have h1 : r false rfl = if a false rfl = true then σ else 0 := hv.1 false rfl
  have h2 : r true rfl = if a true rfl = true then σ else 0 := hv.1 true rfl
  have h3 : r false rfl + r true rfl = 2 := hv.2
  by_cases ha : a false rfl = true <;> by_cases hb : a true rfl = true
  · simp [ha] at h1
    simp [hb] at h2
    exact Or.inl ⟨ha, hb, by omega⟩
  · simp [ha] at h1
    simp [hb] at h2
    exact Or.inr ⟨fun e => hb (e ▸ ha), by omega⟩
  · simp [ha] at h1
    simp [hb] at h2
    exact Or.inr ⟨fun e => ha (e ▸ hb), by omega⟩
  · simp [ha] at h1
    simp [hb] at h2
    exfalso
    omega

/-- **D05 (when an edit keeps the completion; the hypotheses, in general).**  For any organized whole: a
FRAME move to an organization all of whose members were members before, whose balance holds of the restricted
data whenever the old balance held, keeps the shared assignment and every remaining member's response.
The last hypothesis is the one that separates a redescription from a removal. -/
theorem frame_keeps_completion (W : OWhole) {G H : W.O} (e : ∀ b, W.mem H b → W.mem G b)
    (hbal : ∀ (x : W.X) (a : Asg W.St (W.mem G)) (r : ∀ b, W.mem G b → W.V b),
      W.bal G x a r → W.bal H x (fun b h => a b (e b h)) (fun b h => r b (e b h)))
    (ini : ∀ b, W.St b → Prop) {x : W.X} {a : Asg W.St (W.mem G)} {a' : Asg W.St (W.mem H)}
    (t : Tr (Mv.frame ini : Mv W.os W.St G H) a a') {σ : W.S} {r : ∀ b, W.mem G b → W.V b}
    (hv : OPres.Valid (W := W) ⟨G, x, a, σ, r⟩) :
    OPres.Valid (W := W) ⟨H, x, a', σ, fun b h => r b (e b h)⟩ := by
  have ha : a' = fun b h => a b (e b h) := by
    funext b h
    exact (t.1 b (e b h) h).symm
  subst ha
  exact ⟨fun b h => hv.1 b (e b h), hbal x a r hv.2⟩

/-- **D05 (redescription).**  The relabelling keeps the whole present up to the name: from ANY formed present
of organization `0`, the transported borne condition is formed at organization `1` with the SAME shared
assignment and the same responses. -/
theorem relabel_keeps_present {a : Asg supply.St (supply.mem 0)} {a' : Asg supply.St (supply.mem 1)}
    (t : Tr relabel a a') {σ : Nat} {r : ∀ b, supply.mem 0 b → Nat}
    (hv : OPres.Valid (W := supply) ⟨0, (), a, σ, r⟩) :
    OPres.Valid (W := supply) ⟨1, (), a', σ, fun b _ => r b (mem0_all b)⟩ :=
  frame_keeps_completion supply (G := (0 : Fin 3)) (H := (1 : Fin 3)) (fun b _ => mem0_all b)
    (fun _ _ _ h => h) (fun _ _ => False) t hv

/-- **D05 (equipment edit).**  The removal keeps the valve's installed datum and does NOT keep the completion:
from the starting present every formed successor has `σ = 2`, where it was `1`.  A member's present changes
without its installed datum changing (the draft's Example 5.4, second edit, in miniature). -/
theorem remove_reforms {a' : Asg supply.St (supply.mem 2)} (t : Tr remove (asg 0 true true) a') {σ' : Nat}
    {r' : ∀ b, supply.mem 2 b → Nat} (hv : OPres.Valid (W := supply) ⟨2, (), a', σ', r'⟩) :
    a' false rfl = true ∧ σ' = 2 ∧ σ' ≠ 1 := by
  have h := (valid_two hv).2
  exact ⟨(remove_tr_iff _ _).1 t, h, by omega⟩

/-- **D05 (state transition).**  The switch keeps the organization and the valve's datum, changes the branch's
datum, and every formed successor of the starting present has `σ = 2`. -/
theorem switch_reforms {a' : Asg supply.St (supply.mem 0)} (t : Tr switch (asg 0 true true) a') {σ' : Nat}
    {r' : ∀ b, supply.mem 0 b → Nat} (hv : OPres.Valid (W := supply) ⟨0, (), a', σ', r'⟩) :
    a' false rfl = true ∧ a' true rfl = false ∧ σ' = 2 := by
  obtain ⟨h1, h2⟩ := (switch_tr_iff _ _).1 t
  have h1' : a' false rfl = true := h1
  have h2' : a' true rfl = false := h2
  rcases valid_zero hv with ⟨_, hb, _⟩ | ⟨_, hσ⟩
  · rw [h2'] at hb
    exact Bool.noConfusion hb
  · exact ⟨h1', h2', hσ⟩

/-- **D05 (the three edits on one present, and the readouts that separate them).**
All three are steps of the joint present (`PStep`) from the same start.
* membership: the same for the relabelling and (trivially) the switch; changed by the removal;
* installed data of the members kept: the same for the relabelling and the removal (frame); changed by the
  switch (the switch is not framed at the branch);
* shared assignment: the same (`1`) after the relabelling; re-formed to `2` after the removal AND after the
  switch — the completion alone does not tell an equipment edit from a state transition. -/
theorem three_edits :
    PStep (supply.presAt ()) relabel (asg 0 true true) (1, resp 0 1 1) (asg 1 true true) (1, resp 1 1 1) ∧
    PStep (supply.presAt ()) remove (asg 0 true true) (1, resp 0 1 1) (asg 2 true true) (2, resp 2 2 0) ∧
    PStep (supply.presAt ()) switch (asg 0 true true) (1, resp 0 1 1) (asg 0 true false) (2, resp 0 2 0) ∧
    (∀ b, supply.mem 0 b ↔ supply.mem 1 b) ∧ ¬ (∀ b, supply.mem 0 b ↔ supply.mem 2 b) ∧
    (∀ b, relabel.Framed b) ∧ (∀ b, remove.Framed b) ∧ ¬ switch.Framed true := by
  refine ⟨⟨start_valid, (relabel_tr_iff _ _).2 fun b _ _ => rfl, relabelled_valid⟩,
    ⟨start_valid, (remove_tr_iff _ _).2 rfl, removed_valid⟩,
    ⟨start_valid, (switch_tr_iff _ _).2 ⟨rfl, rfl⟩, switched_valid⟩,
    fun b => ⟨fun _ => mem1_all b, fun _ => mem0_all b⟩,
    fun h => not_mem2_branch ((h true).1 (mem0_all true)),
    fun _ _ _ h => h, fun _ _ _ h => h, fun h => ?_⟩
  exact Bool.noConfusion (h true false rfl)

/-! ### Which compose, and what the side condition is for -/

/-- **D05.**  The relabelling satisfies the side condition of `tr_seq_iff` towards every organization: a
redescription composes with any later move, bearer by bearer, with nothing further to check. -/
theorem relabel_side (K : Fin 3) (a : Asg supply.St (supply.mem 0)) : Side relabel K a :=
  fun b _ _ => ⟨fun hG => ⟨a b hG, rfl⟩, fun hn => absurd (mem0_all b) hn⟩

theorem relabel_seq_iff {K : Fin 3} (m₂ : Mv supply.os supply.St (1 : Fin 3) K)
    (a : Asg supply.St (supply.mem 0)) (a'' : Asg supply.St (supply.mem K)) :
    (∃ a' : Asg supply.St (supply.mem 1), Tr relabel a a' ∧ Tr m₂ a' a'') ↔ Tr (relabel.comp m₂) a a'' := by
  exact ⟨fun h => ((tr_seq_iff relabel m₂ a a'').1 h).1,
    fun h => (tr_seq_iff relabel m₂ a a'').2 ⟨h, relabel_side K a⟩⟩

/-- **D05 (no recovery across absence, on the example; `comp_gap`).**  Remove the branch, then reinstall it:
whatever the branch bore before, it is closed afterwards — the composite sees only the readmission
condition. -/
theorem remove_reinstall_forgets {a a'' : Asg supply.St (supply.mem 0)}
    (h : Tr (remove.comp reinstall) a a'') : a'' true rfl = false :=
  comp_gap remove reinstall h (b := true) (mem0_all true) (mem0_all true) not_mem2_branch

/-- ... and the two starts that differ only in the branch's datum have the same composite successors
(`comp_gap_indep`). -/
theorem remove_reinstall_indep (v w w' : Bool) (a'' : Asg supply.St (supply.mem 0)) :
    Tr (remove.comp reinstall) (asg 0 v w) a'' ↔ Tr (remove.comp reinstall) (asg 0 v w') a'' :=
  comp_gap_indep remove reinstall (fun b _ hH => by
    cases b
    · rfl
    · exact absurd hH not_mem2_branch) a''

/-- **D05 (a state transition is recoverable where an equipment edit is not).**  Two switches through an
intermediate borne condition exist exactly when the final condition is the initial one: the member never left,
so its datum is carried. -/
theorem switch_twice_iff (a a'' : Asg supply.St (supply.mem 0)) :
    (∃ a', Tr switch a a' ∧ Tr switch a' a'') ↔ a'' = a := by
  constructor
  · rintro ⟨a', t1, t2⟩
    funext b h
    have e1 := t1.1 b h h
    have e2 := t2.1 b h h
    cases b
    · exact e2.trans e1
    · have e1' : a' true h = !(a true h) := e1
      have e2' : a'' true h = !(a' true h) := e2
      rw [e2', e1', Bool.not_not]
  · rintro rfl
    refine ⟨fun b h => if b then !(a'' b h) else a'' b h, ⟨fun b hG hH => ?_, fun b _ hn => absurd (mem0_all b) hn⟩,
      ⟨fun b hG hH => ?_, fun b _ hn => absurd (mem0_all b) hn⟩⟩
    · cases b <;> rfl
    · cases b
      · rfl
      · show a'' true hH = !(!(a'' true hG))
        rw [Bool.not_not]

/-- **D05 (the side condition of `tr_seq_iff` cannot be dropped).**  Install by a move whose admission
condition nothing satisfies, then remove.  The bearer-wise composite holds (the valve is carried and the branch
is absent at both ends), the side condition fails (the branch, present in the middle and absent at the end, had
no lawful middle value), and no two-step transport exists. -/
theorem side_needed (a : Asg supply.St (supply.mem 2)) :
    Tr (blockedInstall.comp remove) a a ∧ ¬ Side blockedInstall (2 : Fin 3) a ∧
      ¬ ∃ a' : Asg supply.St (supply.mem 0), Tr blockedInstall a a' ∧ Tr remove a' a := by
  have hS : ¬ Side blockedInstall (2 : Fin 3) a := by
    intro hS
    obtain ⟨_, h2⟩ := hS true (mem0_all true) not_mem2_branch
    obtain ⟨_, hy⟩ := h2 not_mem2_branch
    exact hy
  refine ⟨⟨fun b hG hK => ⟨fun _ => ⟨a b hG, rfl, rfl⟩, fun hn => absurd (mem0_all b) hn⟩,
    fun b hK hnG => absurd hK hnG⟩, hS, fun h => hS ((tr_seq_iff blockedInstall remove a a).1 h).2⟩

/-- **D05 (formation after the edit is a premise).**  Closing the valve of the valve-alone organization is a
lawful transport of the borne condition with NO formed completion: by `no_pstep_of_unrealizable` it is not a
step of the joint present. -/
theorem close_blocked (a : Asg supply.St (supply.mem 2)) (x : (supply.presAt ()).Op (2 : Fin 3)) :
    (∃ a', Tr closeValve a a') ∧ ¬ ∃ a' x', PStep (supply.presAt ()) closeValve a x a' x' := by
  refine ⟨⟨fun _ _ => false, fun _ _ _ => rfl, fun b hH hn => absurd hH hn⟩, ?_⟩
  refine no_pstep_of_unrealizable (supply.presAt ()) closeValve a x ?_
  rintro a' t ⟨op, hv⟩
  have h1 : a' false rfl = true := (valid_two hv).1
  have h2 : a' false rfl = false := t.1 false rfl rfl
  rw [h2] at h1
  exact Bool.noConfusion h1

/-! ### The event data: the allowed family decides which typed moves are events -/

/-- The operation semantics "only frame moves are allowed". -/
def frameOnly : Allowed supply := fun _ _ m => ∀ b, m.Framed b

/-- The operation semantics "every move is allowed". -/
def allowAll : Allowed supply := fun _ _ _ => True

/-- **D05 (`OEvent`).**  Under the frame-only family the relabelling and the removal are events of the whole
and the switch is not; under the family allowing every move all three are.  Which edits are events is fixed by
the supplied `Allowed`, not by the presents. -/
theorem events_depend_on_allowed :
    OEvent frameOnly ⟨0, (), asg 0 true true, 1, resp 0 1 1⟩ ⟨1, (), asg 1 true true, 1, resp 1 1 1⟩ ∧
    OEvent frameOnly ⟨0, (), asg 0 true true, 1, resp 0 1 1⟩ ⟨2, (), asg 2 true true, 2, resp 2 2 0⟩ ∧
    ¬ OEvent frameOnly ⟨0, (), asg 0 true true, 1, resp 0 1 1⟩ ⟨0, (), asg 0 true false, 2, resp 0 2 0⟩ ∧
    OEvent allowAll ⟨0, (), asg 0 true true, 1, resp 0 1 1⟩
      ⟨0, (), asg 0 true false, 2, resp 0 2 0⟩ := by
  refine ⟨⟨start_valid, relabelled_valid, rfl, relabel, fun _ _ _ h => h, (relabel_tr_iff _ _).2 fun b _ _ => rfl⟩,
    ⟨start_valid, removed_valid, rfl, remove, fun _ _ _ h => h, (remove_tr_iff _ _).2 rfl⟩, ?_,
    ⟨start_valid, switched_valid, rfl, switch, trivial, (switch_tr_iff _ _).2 ⟨rfl, rfl⟩⟩⟩
  rintro ⟨_, _, _, m, hm, t⟩
  have e : true = false := hm true _ _ (t.1 true rfl rfl)
  exact Bool.noConfusion e

/-- **D05 / D06b (draft 5.3 and 6.3(d): "an organization changes only at an event").**  The source's
`Run.org_changed` concludes only that SOME event of the whole exists.  The stronger statement the draft makes
is true: a run that ends at a different organization contains — and so there is — an event whose two presents
have different organizations. -/
theorem org_changed_at_event {T : Type} [LE T] [Std.IsLinearOrder T] {W : OWhole} {al : Allowed W}
    {Lreg : ILaw T (OPres W)} {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)}
    {a c : T} {p q : OPres W} (r : Run (orgDyn al Lreg hunit) a c p q) (hne : p.G ≠ q.G) :
    ∃ p' q' : OPres W, OEvent al p' q' ∧ p'.G ≠ q'.G := by
  induction r with
  | @seg a b f hab h =>
    exfalso
    have e : (f b).bearer = (f a).bearer := h.2.1 b hab (tle_refl b)
    exact hne (congrArg Sigma.fst e).symm
  | ev h => exact ⟨_, _, h, hne⟩
  | @seq a b c x y z _ _ ih₁ ih₂ =>
    by_cases h : x.G = y.G
    · exact ih₂ (fun h' => hne (h.trans h'))
    · exact ih₁ h

end D05

/-! ## D06b — state as a lifting property; what lifting keeps -/

section D06b

/-- **D06b (consumer of `contSufficient_iff_anchoredLifting`, positive direction).**  Under continuation
sufficiency two boundary contracts that start at the boundary of a formed present `x` are realized by two
actual runs FROM `x`, sharing their intermediate present, with the contracted boundary values at both cuts. -/
theorem two_contracts_from_anchor {T V K : Type} [LE T] [Std.IsLinearOrder T] {D : Dyn T V} {b : V → K}
    (hs : ContSufficient D b) {t u v : T} {x : V} (hx : D.Φ x) {k l : K}
    (h₁ : BRun D b t u (b x) k) (h₂ : BRun D b u v k l) :
    ∃ y z, Run D t u x y ∧ b y = k ∧ Run D u v y z ∧ b z = l := by
  have hroute : BRoute D b [(t, b x), (u, k), (v, l)] :=
    .cons_cons ((bRun_iff_push D b t u (b x) k).1 h₁)
      (.cons_cons ((bRun_iff_push D b u v k l).1 h₂) (.singleton _))
  obtain ⟨ps, hch, hmap⟩ := (contSufficient_iff_anchoredLifting D b).1 hs t x hx _ hroute
  rcases ps with _ | ⟨⟨u', y⟩, _ | ⟨⟨v', z⟩, _ | ⟨q, qs⟩⟩⟩
  · simp at hmap
  · simp at hmap
  · simp only [List.map, timedBoundary, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hmap
    obtain ⟨⟨rfl, hy⟩, rfl, hz⟩ := hmap
    obtain ⟨r1, hrest⟩ := List.isChain_cons_cons.1 hch
    obtain ⟨r2, _⟩ := List.isChain_cons_cons.1 hrest
    exact ⟨y, z, r1, hy, r2, hz⟩
  · simp at hmap

/-- **D06b (consumer, negative direction).**  The hidden-bit account is not anchored-lifting. -/
theorem hid_not_anchored : ¬ AnchoredLifting hidDyn hidB :=
  fun h => hid_not_sufficient ((contSufficient_iff_anchoredLifting hidDyn hidB).2 h)

/-- **D06b (admission of a change at the boundary is not lifting from this present).**  The present
`(1, false)` is formed; the boundary change `1 ⇝ 2` is admitted (a boundary route); and no run from
`(1, false)` reads as that route. -/
theorem admitted_not_lifted :
    hidDyn.Φ ((1 : Fin 3), false) ∧
      BRoute hidDyn hidB [((0 : Nat), hidB ((1 : Fin 3), false)), (0, 2)] ∧
      ¬ ∃ ps : List (Nat × HV), List.IsChain (RunRel hidDyn) (((0 : Nat), ((1 : Fin 3), false)) :: ps) ∧
          (((0 : Nat), ((1 : Fin 3), false)) :: ps).map (timedBoundary hidB) =
            [(0, hidB ((1 : Fin 3), false)), (0, 2)] := by
  refine ⟨trivial, .cons_cons ((bRun_iff_push hidDyn hidB 0 0 1 2).1 not_bRun_comp.2.1) (.singleton _), ?_⟩
  rintro ⟨ps, hch, hmap⟩
  rcases ps with _ | ⟨⟨c, y⟩, _ | ⟨q, qs⟩⟩
  · simp at hmap
  · simp only [List.map, timedBoundary, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hmap
    obtain ⟨_, hy⟩ := hmap
    have r : Run hidDyn 0 c ((1 : Fin 3), false) y := (List.isChain_cons_cons.1 hch).1
    have e := (hid_run_inv r).2 rfl
    rw [e] at hy
    exact absurd hy (by decide)
  · simp at hmap

/-- A two-present account with no events and constant segments. -/
def restDyn : Dyn Nat Bool :=
  Dyn.ofFormation (T := Nat) (fun _ => True) (ConstOn (T := Nat) (fun x : Bool => x)) (fun _ _ => False)
    (fun a x _ => constOn_unit (fun x : Bool => x) a x) (fun h => h.elim)

theorem restDyn_run_eq {a c : Nat} {x y : Bool} (r : Run restDyn a c x y) : y = x := by
  induction r with
  | @seg a b p hab h => exact h.2 b hab (Nat.le_refl b)
  | ev h => exact h.elim
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- **D06b (what lifting keeps).**  The boundary that forgets everything is continuation-sufficient for
`restDyn`; the continuation "rest at `true`" is lifted from the formed present `false` to a run with the SAME
END KEY and necessarily a DIFFERENT END PRESENT.  `ContSufficient`, and with it anchored lifting, keeps the key
of the endpoint (and of every cut of the route); it does not keep the endpoint, nor anything of the interior
beyond those keys. -/
theorem lifting_keeps_key_not_present :
    ContSufficient restDyn (fun _ : Bool => ()) ∧ Run restDyn 0 1 true true ∧
      ∀ y', Run restDyn 0 1 false y' → y' ≠ true := by
  have rest : ∀ (a c : Nat) (x : Bool), a ≤ c → Run restDyn a c x x := fun a c x hac =>
    Run.seg (D := restDyn) (p := fun _ => x) hac ⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩
  refine ⟨?_, rest 0 1 true (by decide), fun y' r => ?_⟩
  · intro a c x x' y _ _ r
    exact ⟨x', rest a c x' r.le, rfl⟩
  · rw [restDyn_run_eq r]
    decide

end D06b

end Cascade.Port.Presents
