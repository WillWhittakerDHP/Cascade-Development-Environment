import CascadeMemory.Excursion.Confinement.ConfinedRoutes
import CascadeMemory.Excursion.WalkLifting.CoarseWalks
import Mathlib.Data.Fin.VecNotation
import Organization.Correspondence

/-!
# Walks cut into segments along a correspondence

`C : A → B → Prop` says which places belong to which regions; a place may belong to several, and a region may be
empty.  A list of regions is `Segmented` when one walk of `R` can be cut into nonempty segments, one for each entry,
the segment for `y` lying inside `y`.

A segmented list is the list of regions of a walk of `SegmentStep` on the incidences `(a, y)` with `C a y`, and
conversely (`segmented_iff`); the image of `SegmentStep` on regions is `Organization.Correspondence.transR`
(`push_segmentStep`).  So every walk of `transR C R` is segmented exactly when the walks of the image of
`SegmentStep` lift (`all_segmented_iff`), for which `walksLift_iff_bounded` gives a finite test.

A segment may need several places (`one_place_not_enough`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Excursion.WalkLifting

open Relation Cascade.Relational Confinement
open _root_.Organization.Correspondence (transR)

variable {A B : Type} {C : A → B → Prop} {R : A → A → Prop}

/-- One walk, cut into nonempty segments that lie in the listed regions in order. -/
def Segmented (C : A → B → Prop) (R : A → A → Prop) (ys : List B) : Prop :=
  ∃ L : List (List A), [] ∉ L ∧ L.flatten.IsChain R ∧ List.Forall₂ (fun l y => ∀ a ∈ l, C a y) L ys

/-- From an incidence, walk inside its region and then take one step to the place of the next incidence. -/
def SegmentStep (C : A → B → Prop) (R : A → A → Prop) (p q : {p : A × B // C p.1 p.2}) : Prop :=
  ∃ a, ReflTransGen (Within {a | C a p.1.2} R) p.1.1 a ∧ R a q.1.1

theorem push_segmentStep : push (fun p => p.1.2) (SegmentStep C R) = transR C R := by
  ext y z
  constructor
  · rintro ⟨p, q, rfl, rfl, a, h, hR⟩
    exact ⟨a, q.1.1, confined_mem (U := {a | C a p.1.2}) p.2 h, q.2, hR⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨⟨(a, y), ha⟩, ⟨(b, z), hb⟩, rfl, rfl, a, .refl, h⟩

theorem segmented_from_iff (ys : List B) (p : {p : A × B // C p.1 p.2}) :
    (∃ (l : List A) (L : List (List A)), (∀ a ∈ l, C a p.1.2) ∧ [] ∉ L ∧ (p.1.1 :: l ++ L.flatten).IsChain R ∧
        List.Forall₂ (fun l y => ∀ a ∈ l, C a y) L ys) ↔
      ∃ ps : List {p : A × B // C p.1 p.2}, ps.map (fun p => p.1.2) = ys ∧ (p :: ps).IsChain (SegmentStep C R) := by
  induction ys generalizing p with
  | nil => exact ⟨fun _ => ⟨[], rfl, .singleton p⟩, fun _ => ⟨[], [], by simp, by simp, by simp, .nil⟩⟩
  | cons y ys ih =>
    constructor
    · rintro ⟨l, L, hl, hL, hc, hF⟩
      cases hF with
      | @cons s _ L _ hs hF =>
      match s, hs, hL, hc with
      | [], _, hL, _ => simp at hL
      | b :: s, hs, hL, hc =>
        simp only [List.mem_cons, not_or] at hL
        rw [List.flatten_cons, List.isChain_append] at hc
        obtain ⟨h1, h2, h3⟩ := hc
        obtain ⟨ps, hps, hc⟩ := (ih ⟨(b, y), hs b (by simp)⟩).1 ⟨s, L, fun a ha => hs a (by simp [ha]), hL.2, h2, hF⟩
        refine ⟨⟨(b, y), hs b (by simp)⟩ :: ps, by simp [hps], List.isChain_cons_cons.2 ⟨⟨_, ?_,
          h3 _ (List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)) b (by simp)⟩, hc⟩⟩
        refine List.relationReflTransGen_of_exists_isChain_cons l ?_ rfl
        have hin : ∀ a ∈ p.1.1 :: l, C a p.1.2 := by simpa using ⟨p.2, hl⟩
        clear h3 hl
        generalize p.1.1 :: l = k at h1 hin
        induction k with
        | nil => exact .nil
        | cons a k ihk =>
          match k, h1, ihk with
          | [], _, _ => exact .singleton a
          | b :: k, h1, ihk =>
            obtain ⟨hab, h1⟩ := List.isChain_cons_cons.1 h1
            exact List.isChain_cons_cons.2 ⟨⟨hin a (by simp), hin b (by simp), hab⟩,
              ihk h1 fun x hx => hin x (List.mem_cons_of_mem _ hx)⟩
    · rintro ⟨_ | ⟨q, ps⟩, hps, hc⟩
      · simp at hps
      obtain ⟨rfl, rfl⟩ := List.cons.inj hps
      obtain ⟨⟨a, hpa, haq⟩, hc⟩ := List.isChain_cons_cons.1 hc
      obtain ⟨s, L, hs, hL, hsL, hF⟩ := (ih q).2 ⟨ps, rfl, hc⟩
      obtain ⟨l, hl, hla⟩ := List.exists_isChain_cons_of_relationReflTransGen hpa
      refine ⟨l, (q.1.1 :: s) :: L, ?_, by simp [hL], ?_, .cons (by simpa using ⟨q.2, hs⟩) hF⟩
      · clear hla hpa
        generalize p.1.1 = x at hl
        induction l generalizing x with
        | nil => simp
        | cons b l ihl =>
          obtain ⟨h, hl⟩ := List.isChain_cons_cons.1 hl
          simpa using ⟨h.2.1, ihl b hl⟩
      · rw [List.flatten_cons]
        refine List.isChain_append.2 ⟨hl.imp fun _ _ h => h.2.2, hsL, ?_⟩
        intro u hu v hv
        rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _), hla] at hu
        obtain rfl := Option.some.inj hu
        obtain rfl : q.1.1 = v := by simpa using hv
        exact haq

theorem segmented_iff (ys : List B) :
    Segmented C R ys ↔
      ∃ ps : List {p : A × B // C p.1 p.2}, ps.map (fun p => p.1.2) = ys ∧ ps.IsChain (SegmentStep C R) := by
  match ys with
  | [] => exact ⟨fun _ => ⟨[], rfl, .nil⟩, fun _ => ⟨[], by simp, .nil, .nil⟩⟩
  | y :: ys =>
    constructor
    · rintro ⟨_, hL, hc, hF⟩
      cases hF with
      | @cons s _ L _ hs hF =>
      match s, hs, hL, hc with
      | [], _, hL, _ => simp at hL
      | a :: s, hs, hL, hc =>
        simp only [List.mem_cons, not_or] at hL
        obtain ⟨ps, hps, h⟩ := (segmented_from_iff ys ⟨(a, y), hs a (by simp)⟩).1
          ⟨s, L, fun a ha => hs a (by simp [ha]), hL.2, hc, hF⟩
        exact ⟨_ :: ps, by simp [hps], h⟩
    · rintro ⟨_ | ⟨p, ps⟩, hps, hc⟩
      · simp at hps
      obtain ⟨rfl, rfl⟩ := List.cons.inj hps
      obtain ⟨l, L, hl, hL, h, hF⟩ := (segmented_from_iff _ p).2 ⟨ps, rfl, hc⟩
      exact ⟨(p.1.1 :: l) :: L, by simp [hL], h, .cons (by simpa using ⟨p.2, hl⟩) hF⟩

theorem Segmented.isChain {ys : List B} (h : Segmented C R ys) : ys.IsChain (transR C R) := by
  obtain ⟨ps, rfl, hc⟩ := (segmented_iff ys).1 h
  rw [← push_segmentStep]
  exact (List.isChain_map _).2 (hc.imp fun p q h => ⟨p, q, rfl, rfl, h⟩)

theorem all_segmented_iff :
    (∀ ys : List B, ys.IsChain (transR C R) → Segmented C R ys) ↔
      WalksLift (fun p : {p : A × B // C p.1 p.2} => p.1.2) (SegmentStep C R) := by
  unfold WalksLift
  rw [push_segmentStep]
  exact forall₂_congr fun ys _ => segmented_iff ys

/-! ## An example -/

theorem one_place_not_enough :
    let r : Fin 4 → Fin 3 := ![0, 1, 1, 2]
    let R : Fin 4 → Fin 4 → Prop := fun a b => b.val = a.val + 1
    Segmented (fun a y => r a = y) R [0, 1, 2] ∧ ¬ ∃ a b c, r a = 0 ∧ r b = 1 ∧ r c = 2 ∧ R a b ∧ R b c := by
  intro r R
  refine ⟨⟨[[0], [1, 2], [3]], by decide, ?_, ?_⟩, by decide⟩
  · simp [R]
  · simp [r]

end Cascade.Excursion.WalkLifting
