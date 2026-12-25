import CascadeMemory.Excursion.WalkLifting.SegmentedWalks
import CascadeMemory.Organization.Correspondence.WalkRealization

/-!
# What does not determine whether label walks are realized

Whether every walk of transported steps is realized (`WalkExact I R`) is not determined by the transported steps
(`transport_not_determines`), by `R` and the inclusions between labels (`inclusions_not_determine`), or by `R`, a
second incidence and its composite with `I`, even when the composite is exact (`composite_not_determines`).  If any
two bearers of a label are joined by a walk inside the label, `WalkExact` can still fail
(`connected_inside_not_walkExact`).

`Excursion.WalkLifting.Segmented` lets a walk spend several places in each label.  Walks between any two bearers of a
label that may leave the label do not suffice for it (`joined_outside_not_segmented`), nor do steps in one of the two
directions between any two bearers of a label (`one_way_not_segmented`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Organization.Correspondence.WalkRealization.Limits

open _root_.Organization.Correspondence RealizedWords Relation Excursion.Confinement Excursion.WalkLifting

theorem transport_not_determines :
    let I : Bool → Unit → Prop := fun _ _ => True
    let R : Bool → Bool → Prop := fun x y => x = false ∧ y = true
    let R' : Bool → Bool → Prop := fun x y => x = y
    transR I R = transR I R' ∧ ¬ WalkExact I R ∧ WalkExact I R' := by
  intro I R R'
  refine ⟨?_, fun h => ?_, walkExact_of_entered (fun _ => ⟨true, trivial⟩) fun _ x _ _ _ _ _ _ _ => ⟨x, rfl, trivial⟩⟩
  · funext _ _
    exact propext ⟨fun _ => ⟨true, true, trivial, trivial, rfl⟩, fun _ => ⟨false, true, trivial, trivial, rfl, rfl⟩⟩
  · have hs : transR I R () () := ⟨false, true, trivial, trivial, rfl, rfl⟩
    have := h [(), (), ()] (.cons_cons hs (.cons_cons hs (.singleton _)))
    simp only [realized_cons, continues_cons, continues_nil, and_true] at this
    revert this
    decide

theorem inclusions_not_determine :
    let I : Fin 3 → Fin 2 → Prop := fun x g => (![0, 0, 1] : Fin 3 → Fin 2) x = g
    let I' : Fin 3 → Fin 2 → Prop := fun x g => (![0, 1, 1] : Fin 3 → Fin 2) x = g
    let R : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1
    (∀ g k, (∀ x, I x g → I x k) ↔ ∀ x, I' x g → I' x k) ∧ ¬ WalkExact I R ∧ WalkExact I' R := by
  intro I I' R
  refine ⟨by decide, fun h => ?_, walkExact_of_entered (by decide) (by unfold transR; decide)⟩
  have hs : transR I R 0 0 := ⟨0, 1, by decide, by decide, by decide⟩
  have := h [0, 0, 0] (.cons_cons hs (.cons_cons hs (.singleton _)))
  simp only [realized_cons, continues_cons, continues_nil, and_true] at this
  revert this
  decide

theorem composite_not_determines :
    let I : Fin 3 → Fin 2 → Prop := fun x g => (![0, 1, 1] : Fin 3 → Fin 2) x = g
    let I' : Fin 3 → Fin 2 → Prop := fun _ _ => True
    let J : Fin 2 → Unit → Prop := fun _ _ => True
    let R : Fin 3 → Fin 3 → Prop := fun x y => (x, y) ∈ [(0, 0), (0, 2), (1, 0)]
    Relation.Comp I J = Relation.Comp I' J ∧ WalkExact (Relation.Comp I J) R ∧ ¬ WalkExact I R ∧ WalkExact I' R := by
  intro I I' J R
  have all {G : Type} (K : Fin 3 → G → Prop) (hK : ∀ g, K 0 g) : WalkExact K R := fun gs _ => by
    refine ⟨gs.map fun _ => 0, List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun g _ => hK g), ?_⟩
    exact List.isChain_map_of_isChain _ (R := fun _ _ => True) (fun _ _ _ => by decide)
      (by simp [List.isChain_iff_getElem])
  refine ⟨?_, all _ fun _ => ⟨0, by decide, trivial⟩, fun h => ?_, all _ fun _ => trivial⟩
  · funext x _
    exact propext ⟨fun _ => ⟨0, trivial, trivial⟩, fun _ => ⟨_, rfl, trivial⟩⟩
  · have h1 : transR I R 0 1 := ⟨0, 2, by decide, by decide, by decide⟩
    have h2 : transR I R 1 0 := ⟨1, 0, by decide, by decide, by decide⟩
    have := h [0, 1, 0] (.cons_cons h1 (.cons_cons h2 (.singleton _)))
    simp only [realized_cons, continues_cons, continues_nil, and_true] at this
    revert this
    decide

theorem connected_inside_not_walkExact :
    let I : Bool → Bool → Prop := fun x g => x = true → g = true
    let R : Bool → Bool → Prop := fun x y => x ≠ y
    (∀ g, ∃ x, I x g) ∧ (∀ g x y, I x g → I y g → ReflTransGen (Within {x | I x g} R) x y) ∧ ¬ WalkExact I R := by
  intro I R
  refine ⟨by decide, fun g x y hx hy => ?_, fun h => ?_⟩
  · by_cases h : x = y
    · exact h ▸ .refl
    · exact .single ⟨hx, hy, h⟩
  · have h1 : transR I R false true := ⟨false, true, by decide, by decide, by decide⟩
    have h2 : transR I R true true := ⟨false, true, by decide, by decide, by decide⟩
    have h3 : transR I R true false := ⟨true, false, by decide, by decide, by decide⟩
    have := h [false, true, true, false] (.cons_cons h1 (.cons_cons h2 (.cons_cons h3 (.singleton _))))
    simp only [realized_cons, continues_cons, continues_nil, and_true] at this
    revert this
    decide

/-! ## Segmented walks -/

theorem not_segmented_of_stuck {n : ℕ} {C : Fin n → Fin 3 → Prop} {R : Fin n → Fin n → Prop} (b : Fin n)
    (h0 : ∀ a c, C a 0 → R a c → C c 1 → c = b) (h1 : ∀ c, C c 1 → ¬ R b c) (h2 : ∀ c, C c 2 → ¬ R b c) :
    ¬ Segmented C R [0, 1, 2] := by
  intro h
  obtain ⟨ps, hps, hc⟩ := (segmented_iff _).1 h
  match ps, hps, hc with
  | [⟨(a, _), ha⟩, ⟨(c, _), hb⟩, ⟨(d, _), hd⟩], hps, hc =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hps
    obtain ⟨rfl, rfl, rfl⟩ := hps
    obtain ⟨⟨a', w1, s1⟩, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨⟨b', w2, s2⟩, -⟩ := List.isChain_cons_cons.1 hc
    dsimp only at w1 s1 w2 s2 ha hb hd
    obtain rfl := h0 a' c (confined_mem (U := {a | C a 0}) ha w1) s1 hb
    obtain e | ⟨x, w, -⟩ := w2.cases_head
    · exact h2 d hd (e ▸ s2)
    · exact h1 x w.2.1 w.2.2

theorem joined_outside_not_segmented :
    let C : Fin 5 → Fin 3 → Prop := fun a y => (a, y) ∈ [(0, 0), (1, 1), (2, 1), (3, 2)]
    let R : Fin 5 → Fin 5 → Prop := fun a b => (a, b) ∈ [(0, 1), (1, 4), (4, 2), (2, 1), (2, 3)]
    (∀ y a b, C a y → C b y → ReflTransGen R a b) ∧ [0, 1, 2].IsChain (transR C R) ∧ ¬ Segmented C R [0, 1, 2] := by
  intro C R
  refine ⟨fun y a b ha hb => ?_, ?_, not_segmented_of_stuck 1 (by decide) (by decide) (by decide)⟩
  · obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
      (by decide : ∀ y a b, C a y → C b y → a = b ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) y a b ha hb
    · exact .refl
    · exact (ReflTransGen.single (by decide : R 1 4)).tail (by decide : R 4 2)
    · exact .single (by decide : R 2 1)
  · exact .cons_cons ⟨0, 1, by decide, by decide, by decide⟩
      (.cons_cons ⟨2, 3, by decide, by decide, by decide⟩ (.singleton _))

theorem one_way_not_segmented :
    let C : Fin 4 → Fin 3 → Prop := fun a y => (![0, 1, 1, 2] : Fin 4 → Fin 3) a = y
    let R : Fin 4 → Fin 4 → Prop := fun a b => (a, b) ∈ [(0, 1), (2, 1), (2, 3)]
    (∀ y a b, C a y → C b y → a = b ∨ R a b ∨ R b a) ∧ [0, 1, 2].IsChain (transR C R) ∧
      ¬ Segmented C R [0, 1, 2] := by
  intro C R
  refine ⟨by decide, ?_, not_segmented_of_stuck 1 (by decide) (by decide) (by decide)⟩
  exact .cons_cons ⟨0, 1, by decide, by decide, by decide⟩
    (.cons_cons ⟨2, 3, by decide, by decide, by decide⟩ (.singleton _))

end Cascade.Organization.Correspondence.WalkRealization.Limits
