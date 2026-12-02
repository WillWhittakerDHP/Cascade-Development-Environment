import Cascade
import ASIMath.Organized

/-!
# ASIMath.PresentConfig — compatible present configurations, descriptions, routes and common witnesses

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-12 construction.  The read-only `Cascade` 3.0.0 reference (which imports Mathlib); generic.

## Source correspondence

The generic part of the frozen C31 candidate (`Cascade.PresentComposition`: `Joint`, `Config`,
`Realizable`, `DetAt`, `AtMostOne`, `Multiple`, `trichotomy`, `atMostOne_iff_parts`, `restrict_*`,
`Spatial`, `Temporal`, `Read`, `Poss`, `Certain`, `Coherent`, `CommonWitness`, `push_spatial_iff`,
`routeLifting_spatial_iff`, `coherent_of_certain`, `poss_of_coherent`, `certain_iff_determined`,
`routeLifting_of_dominating`, `routeLifting_temporal`, `Wiring`, `coherent_box_iff`,
`commonWitness_of_determined`) is re-proved against the current `Cascade`
(`Cascade.Coarsening.RoutesLift`, `Relation.Map`, `List.IsChain`, `Cascade.Determination.Determines`,
`Cascade.Reconstruction.NoSpurious`; V2 `RouteLifting`, `Push`, `IsRoute`, `DeterminedOn`).  Names are unchanged; the frozen file is not imported; the worked
`Changeover`/`Staged` assembly of C31 (a diverter and two valves) is NOT recovered here.  In this
generic part **the compatibility (the admissibility `A` of `Config`) is a supplied predicate**, as in
C31 (frozen account [CH-03]); `Realizable`, `AtMostOne`, `Multiple` keep zero / one / several
realizations of a description distinct, and `CommonWitness` is the exact condition for
`RoutesLift (Read d) (Spatial Step)` (`routeLifting_spatial_iff`).  A spatial route keeps one
configuration throughout, so spatial passage permission is not temporal transport, and the permissive
`Temporal` reading lifts every route and carries no persistence law (`routeLifting_temporal`).

## What is new: compatibility as existence of an admissible response (formation)

`Formation` section.  For an organized whole `W`, an exogenous reference `x` and an organization `G`,
a borne condition `a` is *formed* when some shared assignment and responses make a valid present
(`Formed`).  The configurations `FConfig x G` are the formed borne conditions: their admissibility is
determined by the *supplied* members' laws at one shared assignment and the balance (no separately supplied
compatibility relation), and depends on `x`; this is admissible-response existence under those supplied laws, not an
independent derivation of physical compatibility.  A description is realizable over `FConfig` exactly when a valid present realizes it
(`realizable_iff_valid_present`); the generic route results apply to `FConfig` unchanged
(`formed_routeLifting_iff`).  This does not establish that any whole's laws/balance are physical, that
passage is transport, or anything temporal.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

namespace PresentConfig

open Cascade.Coarsening
open Cascade.Determination

universe u v w x

/-! ## 1. Present configurations, whole descriptions and what they determine -/

/-- The *joint present states* of the members indexed by `ι`, where member `i` has its own state
space `S i` (different members may have different state spaces). -/
abbrev Joint {ι : Type u} (S : ι → Type v) : Type (max u v) := ∀ i : ι, S i

/-- The *admissible configurations* for a supplied joint admissibility `A`: the jointly
admissible tuples of member states. `A` is a supplied constraint on the whole (a linkage, an
interlock, a common housing); membership in the whole alone supplies none (`A = fun _ => True`
is the free product). -/
def Config {ι : Type u} (S : ι → Type v) (A : Joint S → Prop) : Type (max u v) :=
  {s : Joint S // A s}

section Fibres

variable {C : Type u} {W : Type v}

/-- The whole description `w` has a compatible realization by some configuration under the
interpretation `d : C → W`. -/
def Realizable (d : C → W) (w : W) : Prop := ∃ c : C, d c = w

/-- The operation `p` on configurations is fixed by the description `w`: any two realizations of
`w` agree on `p`. -/
def DetAt {V : Type w} (d : C → W) (w : W) (p : C → V) : Prop :=
  ∀ c c' : C, d c = w → d c' = w → p c = p c'

/-- The description `w` has at most one realization. -/
def AtMostOne (d : C → W) (w : W) : Prop := ∀ c c' : C, d c = w → d c' = w → c = c'

/-- The description `w` has two different realizations. -/
def Multiple (d : C → W) (w : W) : Prop :=
  ∃ c c' : C, d c = w ∧ d c' = w ∧ c ≠ c'

/-- No realization, at most one realization, and multiplicity are distinguished, exhaustively. -/
theorem trichotomy (d : C → W) (w : W) :
    ¬ Realizable d w ∨ (Realizable d w ∧ AtMostOne d w) ∨ Multiple d w := by
  by_cases hr : Realizable d w
  · by_cases hm : Multiple d w
    · exact Or.inr (Or.inr hm)
    · refine Or.inr (Or.inl ⟨hr, fun c c' hc hc' => ?_⟩)
      by_cases h : c = c'
      · exact h
      · exact absurd ⟨c, c', hc, hc', h⟩ hm
  · exact Or.inl hr

/-- Fixedness of `p` by the description `w` is `Determines`, over the family of
realizations of `w` with base map `d`. -/
theorem detAt_iff_determinedOn {V : Type w} (d : C → W) (w : W) (p : C → V) :
    DetAt d w p ↔ Determines (fun x : {c : C // d c = w} => x.1) d p := by
  constructor
  · intro h x y _
    exact h x.1 y.1 x.2 y.2
  · intro h c c' hc hc'
    exact h (a := ⟨c, hc⟩) (b := ⟨c', hc'⟩) (hc.trans hc'.symm)

/-- Fixedness at every description is the determination over all configurations. -/
theorem determinedOn_id_iff {V : Type w} (d : C → W) (p : C → V) :
    Determines (id : C → C) d p ↔ ∀ w : W, DetAt d w p := by
  constructor
  · intro h w c c' hc hc'
    exact h (a := c) (b := c') (hc.trans hc'.symm)
  · intro h c c' hcc
    exact h (d c) c c' rfl hcc.symm

/-- Retaining a key `κ` alongside the description only shrinks the realizations: whatever
`w` fixes, `(w, k)` fixes. -/
theorem detAt_keyed {K : Type x} {V : Type w} (d : C → W) (κ : C → K) (w : W) (k : K)
    (p : C → V) (h : DetAt d w p) : DetAt (fun c => (d c, κ c)) (w, k) p := by
  intro c c' hc hc'
  exact h c c' (congrArg Prod.fst hc) (congrArg Prod.fst hc')

end Fibres

section Parts

variable {ι : Type u} {S : ι → Type v} {W : Type w}

/-- A description has at most one realization exactly when it fixes every member's present
state. -/
theorem atMostOne_iff_parts (A : Joint S → Prop) (d : Config S A → W) (wd : W) :
    AtMostOne d wd ↔ ∀ i : ι, DetAt d wd (fun c => c.1 i) := by
  constructor
  · intro h i c c' hc hc'
    rw [h c c' hc hc']
  · intro h c c' hc hc'
    apply Subtype.ext
    funext i
    exact h i c c' hc hc'

/-- Restricting the admissible configurations (`A ≤ A'`) preserves what a description fixes
and can only lose realizations, never gain them. -/
theorem restrict_detAt {A A' : Joint S → Prop} (hA : ∀ s, A s → A' s) (d' : Config S A' → W)
    {V : Type x} (wd : W) (p : Config S A' → V)
    (h : DetAt d' wd p) :
    DetAt (fun c : Config S A => d' ⟨c.1, hA c.1 c.2⟩) wd (fun c => p ⟨c.1, hA c.1 c.2⟩) :=
  fun c c' hc hc' => h _ _ hc hc'

theorem restrict_realizable {A A' : Joint S → Prop} (hA : ∀ s, A s → A' s) (d' : Config S A' → W)
    (wd : W) (h : Realizable (fun c : Config S A => d' ⟨c.1, hA c.1 c.2⟩) wd) :
    Realizable d' wd :=
  match h with | ⟨c, hc⟩ => ⟨_, hc⟩

end Parts

section Join

variable {C : Type u} {K : Type v} {X : Type w} {Y : Type x}

/-- Two partial views `f`, `g` of the configurations that agree on the key `κ` are jointly
realized by one configuration whenever the criterion `NoSpurious` holds. -/
theorem join_realizable (κ : C → K) (f : C → X) (g : C → Y)
    (h : Cascade.Reconstruction.NoSpurious κ f g) {k : K} {p : X} {q : Y}
    (hp : Relation.Map Eq κ f k p) (hq : Relation.Map Eq κ g k q) :
    Relation.Map Eq f g p q :=
  h p q ⟨k, hp, hq⟩

end Join

/-! ## 2. Passage through a fixed configuration -/

section Routes

variable {C J W : Type u}

/-- Spatial passage: a step keeps the configuration and moves between interfaces permitted by it. -/
def Spatial (Step : C → J → J → Prop) : C × J → C × J → Prop :=
  fun x y => y.1 = x.1 ∧ Step x.1 x.2 y.2

/-- The temporal reading: the configuration may change within the same description between steps. -/
def Temporal (d : C → W) (Step : C → J → J → Prop) : C × J → C × J → Prop :=
  fun x y => d y.1 = d x.1 ∧ Step x.1 x.2 y.2

/-- Read a configuration-interface pair at the level of the whole description. -/
def Read (d : C → W) : C × J → W × J := fun x => (d x.1, x.2)

/-- Some realization of `w` permits the step `j → k`. -/
def Poss (d : C → W) (Step : C → J → J → Prop) (w : W) (j k : J) : Prop :=
  ∃ c : C, d c = w ∧ Step c j k

/-- Every realization of `w` permits the route `js`. -/
def Certain (d : C → W) (Step : C → J → J → Prop) (w : W) (js : List J) : Prop :=
  ∀ c : C, d c = w → List.IsChain (Step c) js

/-- One realization of `w` permits the whole route `js`: a common witness. -/
def Coherent (d : C → W) (Step : C → J → J → Prop) (w : W) (js : List J) : Prop :=
  ∃ c : C, d c = w ∧ List.IsChain (Step c) js

/-- Every route possible step by step under a description is coherently possible. A one-point
route is possible step by step under every description, so over a nonempty interface type the
condition includes that every description `w` is realized. -/
def CommonWitness (d : C → W) (Step : C → J → J → Prop) : Prop :=
  ∀ (w : W) (js : List J), js ≠ [] → List.IsChain (Poss d Step w) js → Coherent d Step w js

theorem isRoute_map {α β : Type _} {S : α → α → Prop} {S' : β → β → Prop} (f : α → β)
    (hf : ∀ a b, S a b → S' (f a) (f b)) :
    ∀ l : List α, List.IsChain S l → List.IsChain S' (l.map f)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, h =>
      .cons_cons (hf a b (List.isChain_cons_cons.1 h).1)
        (isRoute_map f hf (b :: t) (List.isChain_cons_cons.1 h).2)

theorem isRoute_mono {α : Type _} {S S' : α → α → Prop} (hf : ∀ a b, S a b → S' a b) :
    ∀ l : List α, List.IsChain S l → List.IsChain S' l
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, h =>
      .cons_cons (hf a b (List.isChain_cons_cons.1 h).1)
        (isRoute_mono hf (b :: t) (List.isChain_cons_cons.1 h).2)

/-- A spatial route keeps one configuration throughout. -/
theorem spatial_const {Step : C → J → J → Prop} :
    ∀ (xs : List (C × J)) (x0 : C × J), List.IsChain (Spatial Step) (x0 :: xs) →
      List.IsChain (Step x0.1) ((x0 :: xs).map Prod.snd) ∧ ∀ x ∈ x0 :: xs, x.1 = x0.1
  | [], x0, _ => ⟨.singleton _, by intro x hx; simp at hx; subst hx; rfl⟩
  | x1 :: t, x0, h => by
      obtain ⟨⟨hc, hs⟩, hrest⟩ := List.isChain_cons_cons.1 h
      obtain ⟨ih1, ih2⟩ := spatial_const t x1 hrest
      have hc1 : ∀ x ∈ x1 :: t, x.1 = x0.1 := fun x hx => (ih2 x hx).trans hc
      refine ⟨?_, ?_⟩
      · have : List.IsChain (Step x0.1) ((x1 :: t).map Prod.snd) := by
          apply isRoute_mono _ _ ih1
          intro a b hab
          rw [← hc]
          exact hab
        cases t with
        | nil => exact .cons_cons hs (.singleton _)
        | cons t1 t2 =>
            exact .cons_cons hs this
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact hc1 x hx

/-- A coarse step of the spatial relation is a step possible under one description. -/
theorem push_spatial_iff (d : C → W) (Step : C → J → J → Prop) (a b : W × J) :
    Relation.Map (Spatial Step) (Read d) (Read d) a b ↔ b.1 = a.1 ∧ Poss d Step a.1 a.2 b.2 := by
  constructor
  · rintro ⟨⟨c, j⟩, ⟨c', k⟩, ⟨hc, hs⟩, hx, hx'⟩
    simp only [Read] at hx hx'
    subst hx hx'
    simp only at hc hs
    subst hc
    exact ⟨rfl, _, rfl, hs⟩
  · rintro ⟨hw, c, hc, hs⟩
    refine ⟨(c, a.2), (c, b.2), ⟨rfl, hs⟩, ?_, ?_⟩
    · show (d c, a.2) = a
      rw [hc]
    · show (d c, b.2) = b
      rw [hc, ← hw]

theorem push_route_const (d : C → W) (Step : C → J → J → Prop) :
    ∀ (ys : List (W × J)) (y0 : W × J),
      List.IsChain (Relation.Map (Spatial Step) (Read d) (Read d)) (y0 :: ys) →
      List.IsChain (Poss d Step y0.1) ((y0 :: ys).map Prod.snd) ∧ ∀ y ∈ y0 :: ys, y.1 = y0.1
  | [], y0, _ => ⟨.singleton _, by intro y hy; simp at hy; subst hy; rfl⟩
  | y1 :: t, y0, h => by
      obtain ⟨hpush, hrest⟩ := List.isChain_cons_cons.1 h
      obtain ⟨hw, hp⟩ := (push_spatial_iff d Step y0 y1).mp hpush
      obtain ⟨ih1, ih2⟩ := push_route_const d Step t y1 hrest
      refine ⟨?_, ?_⟩
      · cases t with
        | nil => exact .cons_cons hp (.singleton _)
        | cons t1 t2 =>
            refine .cons_cons hp ?_
            apply isRoute_mono _ _ ih1
            intro a b hab
            rw [hw] at hab
            exact hab
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · rfl
        · exact (ih2 y hy).trans hw

/-- **Coherent spatial lifting is exactly the existence of a common witness.** Lifting every
coarse route of the spatial relation along the reading `Read d` is equivalent to: whenever a
route is possible step by step under a description (each step by some realization), one
realization of that description permits the whole route. -/
theorem routeLifting_spatial_iff (d : C → W) (Step : C → J → J → Prop) :
    RoutesLift (Read d) (Spatial Step) ↔ CommonWitness d Step := by
  constructor
  · intro hl w js hne hr
    cases js with
    | nil => exact absurd rfl hne
    | cons j t =>
        have hys : List.IsChain (Relation.Map (Spatial Step) (Read d) (Read d))
            ((j :: t).map (fun j => (w, j))) := by
          apply isRoute_map (fun j => (w, j)) _ _ hr
          intro a b hab
          rw [push_spatial_iff]
          exact ⟨rfl, hab⟩
        obtain ⟨xs, hxs, hR⟩ := hl _ hys
        cases xs with
        | nil => simp at hxs
        | cons x0 xt =>
            obtain ⟨h1, _⟩ := spatial_const xt x0 hR
            refine ⟨x0.1, ?_, ?_⟩
            · have := congrArg List.head? hxs
              simp [Read] at this
              exact this.1
            · have hmap : (x0 :: xt).map Prod.snd = j :: t := by
                have := congrArg (List.map Prod.snd) hxs
                simpa [List.map_map, Function.comp_def, Read] using this
              rw [hmap] at h1
              exact h1
  · intro hc ys hys
    cases ys with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons y0 yt =>
        obtain ⟨h1, h2⟩ := push_route_const d Step yt y0 hys
        obtain ⟨c, hcw, hcr⟩ := hc y0.1 ((y0 :: yt).map Prod.snd) (by simp) h1
        refine ⟨((y0 :: yt).map Prod.snd).map (fun j => (c, j)), ?_, ?_⟩
        · rw [List.map_map, List.map_map]
          refine Eq.trans ?_ (List.map_id (y0 :: yt))
          apply List.map_congr_left
          intro y hy
          have := h2 y hy
          show (d c, y.2) = id y
          rw [hcw, ← this]
          rfl
        · apply isRoute_map (fun j => (c, j)) _ _ hcr
          intro a b hab
          exact ⟨rfl, hab⟩

end Routes

section RoutesMore

variable {C J W : Type u}

/-- Coherent possibility implies possibility step by step. -/
theorem poss_of_coherent (d : C → W) (Step : C → J → J → Prop) (w : W) :
    ∀ js : List J, Coherent d Step w js → List.IsChain (Poss d Step w) js
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, ⟨c, hc, h⟩ => by
      refine .cons_cons ⟨c, hc, (List.isChain_cons_cons.1 h).1⟩ ?_
      exact poss_of_coherent d Step w (b :: t) ⟨c, hc, (List.isChain_cons_cons.1 h).2⟩

/-- Certainty (every realization) implies coherent possibility when the description is realized. -/
theorem coherent_of_certain (d : C → W) (Step : C → J → J → Prop) (w : W) (js : List J)
    (hr : Realizable d w) (h : Certain d Step w js) : Coherent d Step w js :=
  match hr with | ⟨c, hc⟩ => ⟨c, hc, h c hc⟩

theorem push_temporal_iff (d : C → W) (Step : C → J → J → Prop) (a b : W × J) :
    Relation.Map (Temporal d Step) (Read d) (Read d) a b ↔ b.1 = a.1 ∧ Poss d Step a.1 a.2 b.2 := by
  constructor
  · rintro ⟨⟨c, j⟩, ⟨c', k⟩, ⟨hc, hs⟩, hx, hx'⟩
    simp only [Read] at hx hx'
    subst hx hx'
    exact ⟨hc, c, rfl, hs⟩
  · rintro ⟨hw, c, hc, hs⟩
    obtain ⟨c', hc'⟩ : ∃ c' : C, d c' = b.1 := ⟨c, hc.trans hw.symm⟩
    refine ⟨(c, a.2), (c', b.2), ⟨?_, hs⟩, ?_, ?_⟩
    · show d c' = d c
      rw [hc', hc, hw]
    · show (d c, a.2) = a
      rw [hc]
    · show (d c', b.2) = b
      rw [hc']

theorem temporal_lift (d : C → W) (Step : C → J → J → Prop) (hs : ∀ w : W, ∃ c : C, d c = w) :
    ∀ (ys : List (W × J)) (y0 : W × J),
      List.IsChain (Relation.Map (Temporal d Step) (Read d) (Read d)) (y0 :: ys) →
      ∃ x0 : C × J, ∃ xs : List (C × J), Read d x0 = y0 ∧
        (x0 :: xs).map (Read d) = y0 :: ys ∧ List.IsChain (Temporal d Step) (x0 :: xs)
  | [], y0, _ => by
      obtain ⟨c, hc⟩ := hs y0.1
      refine ⟨(c, y0.2), [], ?_, ?_, .singleton _⟩
      · show (d c, y0.2) = y0
        rw [hc]
      · show [(d c, y0.2)] = [y0]
        rw [hc]
  | y1 :: t, y0, h => by
      obtain ⟨hpush, hrest⟩ := List.isChain_cons_cons.1 h
      obtain ⟨hw, c, hc, hst⟩ := (push_temporal_iff d Step y0 y1).mp hpush
      obtain ⟨x1, xs1, hx1, hmap, hR⟩ := temporal_lift d Step hs t y1 hrest
      refine ⟨(c, y0.2), x1 :: xs1, ?_, ?_, ?_⟩
      · show (d c, y0.2) = y0
        rw [hc]
      · have e : Read d (c, y0.2) = y0 := by
          show (d c, y0.2) = y0
          rw [hc]
        simp only [List.map_cons] at hmap ⊢
        rw [e, hmap]
      · have hx1w : d x1.1 = y1.1 := congrArg Prod.fst hx1
        have hx1j : x1.2 = y1.2 := congrArg Prod.snd hx1
        refine .cons_cons ⟨?_, ?_⟩ hR
        · show d x1.1 = d c
          rw [hx1w, hc, hw]
        · show Step c y0.2 x1.2
          rw [hx1j]; exact hst

/-- **The temporal reading lifts every step-by-step route.** If the description is realized at
every coarse point, lifting along the relation that lets the configuration change within a
description between steps always holds. It therefore preserves nothing about a shared
configuration. -/
theorem routeLifting_temporal (d : C → W) (Step : C → J → J → Prop)
    (hs : ∀ w : W, ∃ c : C, d c = w) : RoutesLift (Read d) (Temporal d Step) := by
  intro ys hys
  cases ys with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons y0 yt =>
      obtain ⟨x0, xs, _, hmap, hR⟩ := temporal_lift d Step hs yt y0 hys
      exact ⟨x0 :: xs, hmap, hR⟩

end RoutesMore

section Robust

variable {C J W : Type u}

/-- **What must survive aggregation for robust route answers.** Every route that is possible step
by step under a description is permitted by every realization of it exactly when the description
determines the passage behaviour (`Step c : J → J → Prop`), in the sense of
`Determines`. Coherent possibility asks less (`routeLifting_spatial_iff`). -/
theorem certain_iff_determined (d : C → W) (Step : C → J → J → Prop) :
    (∀ (w : W) (js : List J), List.IsChain (Poss d Step w) js → Certain d Step w js) ↔
      Determines (id : C → C) d Step := by
  rw [determinedOn_id_iff]
  constructor
  · intro h w c c' hc hc'
    funext j k
    apply propext
    constructor
    · intro hjk
      exact (List.isChain_pair.1 (h w [j, k] (.cons_cons ⟨c, hc, hjk⟩ (.singleton _)) c' hc'))
    · intro hjk
      exact (List.isChain_pair.1 (h w [j, k] (.cons_cons ⟨c', hc', hjk⟩ (.singleton _)) c hc))
  · intro h w js hr c hc
    induction js with
    | nil => exact .nil
    | cons a t ih =>
        cases t with
        | nil => exact .singleton _
        | cons b t' =>
            obtain ⟨⟨c0, hc0, hs0⟩, hrest⟩ := List.isChain_cons_cons.1 hr
            have heq := h w c0 c hc0 hc
            refine .cons_cons ?_ (ih hrest)
            rw [← heq]
            exact hs0

/-- A canonical realization that permits every step permitted by any realization of the same
description (a dominating representative) gives coherent spatial lifting, by the
lifting along a section. -/
theorem routeLifting_of_dominating (d : C → W) (Step : C → J → J → Prop) (rep : W → C)
    (hrep : ∀ w, d (rep w) = w)
    (hdom : ∀ w j k, Poss d Step w j k → Step (rep w) j k) :
    RoutesLift (Read d) (Spatial Step) := by
  refine Cascade.Coarsening.UniformPremise.Chain.routesLift_of_section (Read d) (Spatial Step)
    (fun y => (rep y.1, y.2)) ?_ ?_
  · intro y
    show (d (rep y.1), y.2) = y
    rw [hrep]
  · intro y y' h
    obtain ⟨hw, hp⟩ := (push_spatial_iff d Step y y').mp h
    refine ⟨?_, ?_⟩
    · show rep y'.1 = rep y.1
      rw [hw]
    · exact hdom y.1 y.2 y'.2 hp

end Robust

section Wirings

variable {ι J W : Type u} {S : ι → Type u}

/-- Interface identity and connection arrangement over members with state spaces `S`.
Each interface `j : J` belongs to the member `own j`; `pass i x j k` says that member `i`, in
present state `x`, permits internal passage from its interface `j` to its interface `k`; `conn`
is the connection arrangement between interfaces (pipe, bus, joint), independent of states. -/
structure Wiring (ι J : Type u) (S : ι → Type u) where
  own : J → ι
  pass : ∀ i : ι, S i → J → J → Prop
  conn : J → J → Prop

/-- Permitted passage from `j` to `k` in a joint present state: through the owning member's
internal passage in its present state, or across the connection arrangement. -/
@[reducible] def Wiring.step (Wr : Wiring ι J S) (s : Joint S) (j k : J) : Prop :=
  Wr.pass (Wr.own j) (s (Wr.own j)) j k ∨ Wr.conn j k

/-- What the step `j → k` demands of member `i` when it is in state `x`: nothing unless `i` owns
`j`. -/
@[reducible] def Wiring.req (Wr : Wiring ι J S) (i : ι) (x : S i) (j k : J) : Prop :=
  Wr.own j = i → (Wr.pass i x j k ∨ Wr.conn j k)

theorem Wiring.step_iff_forall_req (Wr : Wiring ι J S) (s : Joint S) (j k : J) :
    Wr.step s j k ↔ ∀ i : ι, Wr.req i (s i) j k := by
  constructor
  · intro h i hi
    subst hi
    exact h
  · intro h
    exact h (Wr.own j) rfl

theorem isRoute_forall {α : Type _} {P : ι → α → α → Prop} :
    ∀ l : List α, List.IsChain (fun a b => ∀ i, P i a b) l ↔ ∀ i, List.IsChain (P i) l
  | [] => ⟨fun _ _ => .nil, fun _ => .nil⟩
  | [_] => ⟨fun _ _ => .singleton _, fun _ => .singleton _⟩
  | a :: b :: t => by
      constructor
      · intro h i
        cases h with
        | cons_cons h1 h2 => exact .cons_cons (h1 i) ((isRoute_forall (b :: t)).mp h2 i)
      · intro h
        refine .cons_cons (fun i => ?_) ((isRoute_forall (b :: t)).mpr (fun i => ?_))
        · cases h i with
          | cons_cons h1 _ => exact h1
        · cases h i with
          | cons_cons _ h2 => exact h2

/-- **Localization of coherence under box realizations.** Suppose the realizations of a
description are exactly the admissible joint states with member `i` in a set `F i` (they form a
box). Then a route is coherently possible iff for every member `i` some single state in `F i`
meets everything the route demands of `i`. Failure of coherence for a route possible step by step
is therefore located in one member that the route uses more than once with incompatible
demands. Correlations between members (non-box realizations) are the other source of failure. -/
theorem coherent_box_iff (Wr : Wiring ι J S) (A : Joint S → Prop) (dr : Joint S → W)
    (wd : W) (F : ∀ i : ι, S i → Prop)
    (hbox : ∀ s : Joint S, (A s ∧ dr s = wd) ↔ ∀ i, F i (s i)) (js : List J) :
    Coherent (fun c : Config S A => dr c.1) (fun c j k => Wr.step c.1 j k) wd js ↔
      ∀ i : ι, ∃ x : S i, F i x ∧ List.IsChain (fun j k => Wr.req i x j k) js := by
  constructor
  · rintro ⟨c, hc, hr⟩ i
    have hF := (hbox c.1).mp ⟨c.2, hc⟩
    refine ⟨c.1 i, hF i, ?_⟩
    have h1 := isRoute_mono (fun a b h => (Wr.step_iff_forall_req c.1 a b).mp h) js hr
    exact (isRoute_forall js).mp h1 i
  · intro h
    let s : Joint S := fun i => (h i).choose
    have hF : ∀ i, F i (s i) := fun i => (h i).choose_spec.1
    obtain ⟨hA, hd⟩ := (hbox s).mpr hF
    refine ⟨⟨s, hA⟩, hd, ?_⟩
    have h2 : List.IsChain (fun a b => ∀ i, Wr.req i (s i) a b) js :=
      (isRoute_forall js).mpr (fun i => (h i).choose_spec.2)
    exact isRoute_mono (fun a b hh => (Wr.step_iff_forall_req s a b).mpr hh) js h2

end Wirings

section CW

variable {C J W : Type u}

/-- When the description determines the passage behaviour and every description of the
vocabulary is realized, the common-witness condition holds (the robust case). -/
theorem commonWitness_of_determined (d : C → W) (Step : C → J → J → Prop)
    (hs : ∀ w : W, ∃ c : C, d c = w) (h : Determines (id : C → C) d Step) :
    CommonWitness d Step := by
  intro w js _ hr
  obtain ⟨c, hc⟩ := hs w
  exact ⟨c, hc, ((certain_iff_determined d Step).mpr h) w js hr c hc⟩

end CW


/-! ## Formation-derived configurations -/

/-- Borne conditions of organization `G` of `W` (a dependent assignment over its members). -/
abbrev Asg' (W : OWhole) (G : W.O) : Type := ASIMath.Move.Asg W.St (W.mem G)

section Formation
variable {W : OWhole}

/-- A borne condition is *formed* at reference `x` for organization `G`: some shared assignment and
responses make a valid present.  This is compatibility of the whole in the sense of admissible-response existence
under the supplied laws. -/
def Formed (x : W.X) (G : W.O) (a : Asg' W G) : Prop :=
  ∃ (σ : W.S) (r : ∀ b, W.mem G b → W.V b), OPres.Valid (W := W) ⟨G, x, a, σ, r⟩

/-- The formation-derived configurations. -/
abbrev FConfig (x : W.X) (G : W.O) : Type := {a : Asg' W G // Formed x G a}

/-- A description is realizable over the formation-derived configurations iff some valid present
realizes it. -/
theorem realizable_iff_valid_present {D : Type} (x : W.X) (G : W.O) (d : FConfig x G → D) (wd : D) :
    Realizable d wd ↔
      ∃ (a : Asg' W G) (σ : W.S) (r : ∀ b, W.mem G b → W.V b)
        (h : OPres.Valid (W := W) ⟨G, x, a, σ, r⟩), d ⟨a, σ, r, h⟩ = wd := by
  constructor
  · rintro ⟨⟨a, σ, r, h⟩, hd⟩
    exact ⟨a, σ, r, h, hd⟩
  · rintro ⟨a, σ, r, h, hd⟩
    exact ⟨⟨a, σ, r, h⟩, hd⟩

/-- **Route lifting over formation-derived configurations.**  The generic C31 criterion applies with
compatibility given by formation (admissible-response existence under the supplied laws) rather than a separately
supplied relation. -/
theorem formed_routeLifting_iff {J D : Type} (x : W.X) (G : W.O) (d : FConfig x G → D)
    (Step : FConfig x G → J → J → Prop) :
    RoutesLift (Read d) (Spatial Step) ↔ CommonWitness d Step :=
  routeLifting_spatial_iff d Step

end Formation

end PresentConfig

end ASIMath
