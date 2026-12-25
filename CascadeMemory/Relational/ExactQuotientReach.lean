import CascadeMemory.Correspondence.Transfer.RouteLifting
import CascadeMemory.Excursion.WalkLifting.CoarseWalks
import CascadeMemory.Organization.Correspondence.CompositeReach
import CascadeMemory.Organization.Correspondence.ReflexiveClosure

/-!
# When reach in a quotient is the image of reach

`ReachExact f R` says that whenever a route in the image of `R` along `f` joins two classes, a fine route joins some
members of them.  It holds exactly when `f` is onto and the image of fine reach is transitive (`reachExact_iff_trans`),
and exactly when `f` is onto and this is so for routes between distinct classes (`reachExact_iff_offDiagonal`).  Coarse
cycles are excepted: in `cycle_not_lifted` reach is exact, and a class lies on a coarse cycle although no nonempty route
joins two of its members, equal or not.

If `f` is onto, it suffices that in every class each point entered from another class reaches each point from which a
step leaves (`reachExact_of_entryExit`), in particular that every class is reached throughout from each of its points
(`reachExact_of_fibreReach`); `Back f R` also suffices (`reachExact_of_back`).  Reach inside every class and `Back` do
not imply one another (`back_fibreReach_independent`).  `Excursion.WalkLifting.WalksLift f R`, the lifting of every
coarse route step by step, suffices too (`reachExact_of_walksLift`), and exact reach does not give it
(`reachExact_not_walksLift`).  Nor are the four conditions necessary together: reach can be exact where all of them
fail (`reachExact_without_criteria`).

For a composite `g ∘ f`, exact reach at both stages gives exact reach, which gives it at the second stage
(`ReachExact.comp`, `ReachExact.of_comp`) and not at the first (`reachExact_comp_not_first`).

`reachExact_iff_trans` and `ReachExact.comp` are the cases of a map of `ClosureLaw.rtc_lift_exact_iff` and
`CompositeReach.lifted_le_comp`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Relational

open Relation Correspondence.Transfer.FamilyTransfer Excursion.WalkLifting
open _root_.Organization.Correspondence _root_.Cascade.Organization.Correspondence ClosureLaw

variable {X Y Z : Type} {f : X → Y} {g : Y → Z} {R : X → X → Prop}

/-- Coarse reach is the image of fine reach.  The other inclusion always holds (`push_rtc_le`). -/
def ReachExact (f : X → Y) (R : X → X → Prop) : Prop :=
  ∀ x y, ReflTransGen (push f R) x y → push f (ReflTransGen R) x y

theorem push_rtc_le {x y : Y} : push f (ReflTransGen R) x y → ReflTransGen (push f R) x y := by
  rintro ⟨a, b, rfl, rfl, h⟩
  exact Abstraction.zoom_path R f h

theorem ReachExact.surjective (h : ReachExact f R) : Function.Surjective f :=
  fun y => let ⟨a, _, ha, _⟩ := h y y .refl; ⟨a, ha⟩

theorem reachExact_iff_trans : ReachExact f R ↔ Function.Surjective f ∧
    ∀ x y z, push f (ReflTransGen R) x y → push f (ReflTransGen R) y z → push f (ReflTransGen R) x z := by
  have h := rtc_lift_exact_iff (I := fun a b => f a = b) (R := R)
  simp only [transR_graph_eq] at h
  exact ⟨fun H => (h.1 fun x y => ⟨H x y, push_rtc_le⟩).2, fun H x y => (h.2 ⟨fun _ _ => push_rtc_le, H⟩ x y).1⟩

theorem reachExact_iff_offDiagonal : ReachExact f R ↔ Function.Surjective f ∧
    ∀ x y, x ≠ y → TransGen (push f R) x y → push f (TransGen R) x y := by
  constructor
  · refine fun h => ⟨h.surjective, fun x y hxy t => ?_⟩
    obtain ⟨a, b, rfl, rfl, hab⟩ := h x y t.to_reflTransGen
    rcases reflTransGen_iff_eq_or_transGen.1 hab with rfl | hab
    · exact absurd rfl hxy
    · exact ⟨a, b, rfl, rfl, hab⟩
  · rintro ⟨hf, h⟩ x y t
    by_cases hxy : x = y
    · obtain ⟨a, rfl⟩ := hf x; exact ⟨a, a, rfl, hxy, .refl⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := h x y hxy ((reflTransGen_iff_eq_or_transGen.1 t).resolve_left (Ne.symm hxy))
      exact ⟨a, b, ha, hb, hab.to_reflTransGen⟩

theorem reachExact_of_entryExit (hf : Function.Surjective f) (h : EntryExit f R) : ReachExact f R :=
  reachExact_iff_offDiagonal.2 ⟨hf, fun _ _ hxy t => push_transGen_of_entryExit h hxy t⟩

theorem reachExact_of_fibreReach (hf : Function.Surjective f) (h : FibreReach f R) : ReachExact f R :=
  reachExact_of_entryExit hf (entryExit_of_fibreReach h)

theorem reachExact_of_back (hf : Function.Surjective f) (h : Back f R) : ReachExact f R :=
  reachExact_iff_offDiagonal.2 ⟨hf, fun x y _ t => (push_tc_eq_of_back f h x y).2 t⟩

theorem reachExact_of_walksLift (h : WalksLift f R) : ReachExact f R := by
  intro x y t
  obtain ⟨l, hl, hy⟩ := List.exists_isChain_cons_of_relationReflTransGen t
  obtain ⟨_ | ⟨a, m⟩, hm, hc⟩ := h _ hl
  · simp at hm
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hm
    refine ⟨a, _, rfl, ?_, List.relationReflTransGen_of_exists_isChain_cons m hc rfl⟩
    rw [← hy, ← List.getLast_map (f := f) (by simp)]
    simp

theorem comp_graph : Relation.Comp (fun a b => f a = b) (fun b c => g b = c) = fun a c => (g ∘ f) a = c := by
  ext; simp [Relation.Comp]

theorem push_push : push g (push f R) = push (g ∘ f) R := by
  simp only [← transR_graph_eq, ← RealizedWords.transR_comp, comp_graph]

theorem ReachExact.comp (hg : ReachExact g (push f R)) (hf : ReachExact f R) : ReachExact (g ∘ f) R := by
  simp only [ReachExact, ← transR_graph_eq, ← comp_graph] at hg hf ⊢
  exact CompositeReach.lifted_le_comp hf hg

theorem ReachExact.of_comp (h : ReachExact (g ∘ f) R) : ReachExact g (push f R) := by
  intro x z t
  rw [push_push] at t
  obtain ⟨a, b, ha, hb, hab⟩ := h x z t
  exact ⟨f a, f b, ha, hb, push_rtc_le ⟨a, b, rfl, rfl, hab⟩⟩

namespace ReachExamples

theorem cycle_not_lifted :
    let f : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let R : Fin 4 → Fin 4 → Prop := fun a b => (a, b) ∈ [(0, 2), (3, 1)]
    ReachExact f R ∧ TransGen (push f R) 0 0 ∧ ¬ push f (TransGen R) 0 0 := by
  intro f R
  have h01 : push f R 0 1 := ⟨0, 2, rfl, rfl, by decide⟩
  have h10 : push f R 1 0 := ⟨3, 1, rfl, rfl, by decide⟩
  refine ⟨fun x y _ => ?_, .tail (.single h01) h10, ?_⟩
  · have : ∀ x y : Fin 2, x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by decide
    rcases this x y with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a, ha⟩ := (by decide : ∀ x, ∃ a, f a = x) x
      exact ⟨a, a, ha, ha, .refl⟩
    · obtain ⟨a, b, ha, hb, h⟩ := h01; exact ⟨a, b, ha, hb, .single h⟩
    · obtain ⟨a, b, ha, hb, h⟩ := h10; exact ⟨a, b, ha, hb, .single h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    have : ∀ a b, TransGen R a b → R a b := by
      intro a b h
      induction h with
      | single h => exact h
      | tail _ h ih => exact absurd h ((by decide : ∀ a b, R a b → ∀ c, ¬ R b c) _ _ ih _)
    exact (by decide : ∀ a b, f a = 0 → f b = 0 → ¬ R a b) a b ha hb (this a b h)

theorem back_fibreReach_independent :
    (∃ (f : Fin 3 → Fin 2) (R : Fin 3 → Fin 3 → Prop), Function.Surjective f ∧ FibreReach f R ∧ ¬ Back f R) ∧
      ∃ (f : Bool → Unit) (R : Bool → Bool → Prop), Function.Surjective f ∧ Back f R ∧ ¬ FibreReach f R := by
  constructor
  · refine ⟨![0, 0, 1], fun a b => (a, b) ∈ [(0, 1), (1, 0), (0, 2)], by decide, ?_, by unfold Back; decide⟩
    have : ∀ u v : Fin 3, (![0, 0, 1] : Fin 3 → Fin 2) u = ![0, 0, 1] v →
        u = v ∨ (u, v) ∈ [((0 : Fin 3), (1 : Fin 3)), (1, 0), (0, 2)] := by decide
    intro u v h
    rcases this u v h with rfl | h
    exacts [.refl, .single h]
  · refine ⟨fun _ => (), fun _ _ => False, fun _ => ⟨true, rfl⟩, fun _ _ _ _ h => h.elim, fun h => ?_⟩
    rcases (h true false rfl).cases_head with h | ⟨_, h, _⟩
    exacts [absurd h (by decide), h]

theorem reachExact_not_walksLift :
    let f : Fin 3 → Fin 2 := ![0, 1, 1]
    let R : Fin 3 → Fin 3 → Prop := fun a b => a ≠ 1 ∧ b = 1
    ReachExact f R ∧ ¬ WalksLift f R := by
  intro f R
  constructor
  · refine reachExact_iff_offDiagonal.2 ⟨by decide, fun x y hxy t => ?_⟩
    have hy : y = 1 := by
      obtain ⟨_, -, h⟩ := TransGen.tail'_iff.1 t
      exact (by unfold push; decide : ∀ x y, push f R x y → y = 1) _ _ h
    subst hy
    obtain rfl := (by decide : ∀ x : Fin 2, x ≠ 1 → x = 0) x hxy
    exact ⟨0, 1, rfl, rfl, .single (by decide)⟩
  · intro h
    obtain ⟨m, hm, hc⟩ := h [0, 1, 1] (by
      simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]; unfold push; decide)
    obtain ⟨a, m, rfl, -, hm⟩ := List.map_eq_cons_iff.1 hm
    obtain ⟨b, m, rfl, -, hm⟩ := List.map_eq_cons_iff.1 hm
    obtain ⟨c, m, rfl, -, -⟩ := List.map_eq_cons_iff.1 hm
    simp only [List.isChain_cons_cons] at hc
    exact hc.2.1.1 hc.1.2

theorem reachExact_without_criteria :
    let f : Fin 4 → Fin 3 := ![0, 1, 1, 2]
    let R : Fin 4 → Fin 4 → Prop := fun a b => (a, b) ∈ [(0, 1), (2, 3), (0, 3)]
    ReachExact f R ∧ ¬ EntryExit f R ∧ ¬ FibreReach f R ∧ ¬ Back f R ∧ ¬ WalksLift f R := by
  intro f R
  have no : ¬ ReflTransGen R 1 2 := fun h => by
    rcases h.cases_head with h | ⟨c, h, -⟩
    · exact absurd h (by decide)
    · exact (by decide : ∀ c, ¬ R 1 c) c h
  refine ⟨?_, fun h => no (h 1 2 rfl ⟨0, by decide, by decide⟩ ⟨3, by decide, by decide⟩),
    fun h => no (h 1 2 rfl), by unfold Back; decide, fun h => ?_⟩
  · refine reachExact_iff_offDiagonal.2 ⟨by decide, fun x y hxy t => ?_⟩
    have : x < y := by
      clear hxy
      have hs : ∀ x y : Fin 3, push f R x y → x < y := by unfold push; decide
      induction t with
      | single h => exact hs _ _ h
      | tail _ h ih => exact ih.trans (hs _ _ h)
    obtain ⟨a, b, ha, hb, h⟩ := (by decide : ∀ x y : Fin 3, x < y → ∃ a b, f a = x ∧ f b = y ∧ R a b) x y this
    exact ⟨a, b, ha, hb, .single h⟩
  · obtain ⟨m, hm, hc⟩ := h [0, 1, 2] (by
      simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]; unfold push; decide)
    obtain ⟨a, m, rfl, ha, hm⟩ := List.map_eq_cons_iff.1 hm
    obtain ⟨b, m, rfl, hb, hm⟩ := List.map_eq_cons_iff.1 hm
    obtain ⟨c, m, rfl, hc', -⟩ := List.map_eq_cons_iff.1 hm
    simp only [List.isChain_cons_cons] at hc
    exact (by decide : ∀ a b c, f a = 0 → f b = 1 → f c = 2 → R a b → ¬ R b c) a b c ha hb hc' hc.1 hc.2.1

theorem reachExact_comp_not_first : ∃ (f : Fin 4 → Fin 3) (g : Fin 3 → Fin 2) (R : Fin 4 → Fin 4 → Prop),
    Function.Surjective f ∧ ReachExact (g ∘ f) R ∧ ¬ ReachExact f R := by
  let f : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  let g : Fin 3 → Fin 2 := ![0, 1, 0]
  let R : Fin 4 → Fin 4 → Prop := fun a b => (a, b) ∈ [(0, 1), (2, 3)]
  refine ⟨f, g, R, by decide, ?_, fun h => ?_⟩
  · refine reachExact_iff_offDiagonal.2 ⟨by decide, fun x y hxy _ => ?_⟩
    have : ∀ x y : Fin 2, x ≠ y → ∃ a b, (g ∘ f) a = x ∧ (g ∘ f) b = y ∧ R a b := by decide
    obtain ⟨a, b, ha, hb, h⟩ := this x y hxy
    exact ⟨a, b, ha, hb, .single h⟩
  · obtain ⟨a, b, ha, hb, h⟩ := h 0 2 (.tail (.single ⟨0, 1, rfl, rfl, by decide⟩) ⟨2, 3, rfl, rfl, by decide⟩)
    obtain rfl := (by decide : ∀ a, f a = 0 → a = 0) a ha
    have inv : b = 0 ∨ b = 1 := by
      clear hb
      induction h with
      | refl => exact .inl rfl
      | tail _ h ih => exact (by decide : ∀ b c, b = 0 ∨ b = 1 → R b c → c = 0 ∨ c = 1) _ _ ih h
    rcases inv with rfl | rfl <;> exact absurd hb (by decide)

end ReachExamples

end Cascade.Relational
