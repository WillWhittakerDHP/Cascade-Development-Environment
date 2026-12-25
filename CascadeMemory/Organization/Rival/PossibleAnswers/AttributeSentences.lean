import CascadeMemory.Organization.Rival.PossibleAnswers.AttributeSupply
import CascadeMemory.Organization.Rival.PossibleAnswers.ShapeCriterion
import CascadeMemory.Organization.Rival.PremiseFamilies
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

/-!
# Possible answers to sentences that read attributes

For positive existential sentences of the attribute signature, possible truth over the rival family is truth at the
greatest completion with every attribute everywhere (`possible_iff_top_attr`).  Possible truth over the integrated
family is truth in some situation landing below portion 3 (`possible_iff_representative`), and these situations give at
most 3 · 2⁴ · 3⁴ interpretations (`encard_representatives_le`).

The families differ on whether the landing is in `S`: over the integrated family this is certain exactly for the premise
selections with the outside evidence (`landsInS_certain_iff`), over the rival family for none, even among completions
with at most one connection out of every leaf (`rival_landsInS_open`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Rival.PossibleAnswers.AttributeSentences

open Cascade.Language Cascade.Language.Completions _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation

/-- A homomorphism of completions that carries the attributes forward. -/
def attrHom {P : Pres} {G G' : Comp} {α β : ℕ → ℕ → Prop} (f : Hom (compInterp P G) (compInterp P G'))
    (h : ∀ k, ∀ a ∈ G.leaves, α k a → β k (f.toFun a)) : Hom (attrInterp P G α) (attrInterp P G' β) where
  toFun := f.toFun
  dom := f.dom
  const _ _ he := by cases he
  holds r es he := by
    match r, es, he with
    | .base r, es, he => exact f.holds r es he
    | .attr k, [a], he => exact ⟨f.dom .leaf a he.1, h k a he.1 he.2⟩

theorem possible_iff_top_attr (T : Prem) {φ : Formula attrSig} (hφ : φ.PosEx) :
    (∃ I ∈ rivalFam T, sat I Assign.empty φ) ↔
      sat (attrInterp (τ T) (τ T).top fun _ _ => True) Assign.empty φ := by
  constructor
  · rintro ⟨_, ⟨G, α, hG, rfl⟩, h⟩
    exact (attrHom (toTopHom hG) fun _ _ _ _ => trivial).sentence_of_posEx hφ h
  · intro h
    have hc := (τ T).nonempty_iff.1 ⟨_, J_completes T (base_mem_ΓT T)⟩
    exact ⟨_, ⟨_, _, (τ T).top_completes hc.1 hc.2, rfl⟩, h⟩

/-- The integrated situations landing at portion 0, 1 or 2, as interpretations. -/
def representatives (T : Prem) : Set (Interp attrSig ℕ) :=
  {I | ∃ s ∈ ΓT T, s.land < 3 ∧ I = attrInterp (τ T) (J s) (attrOf s)}

theorem possible_iff_representative (T : Prem) {φ : Formula attrSig} (hφ : φ.PosEx) :
    (∃ I ∈ integratedFam T, sat I Assign.empty φ) ↔ ∃ I ∈ representatives T, sat I Assign.empty φ := by
  refine ⟨?_, fun ⟨_, ⟨s, hs, _, rfl⟩, h⟩ => ⟨_, ⟨s, hs, rfl⟩, h⟩⟩
  rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
  by_cases h3 : s.land < 3
  · exact ⟨_, ⟨s, hs, h3, rfl⟩, h⟩
  obtain ⟨hl, hc, ho, hp, hi, hx⟩ := hs
  have hn : 3 < s.land := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm hl)
  let e := Equiv.swap 2 s.land
  have e0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e1 : e 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e3 : e 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e2 : e 2 = s.land := Equiv.swap_apply_left _ _
  have en {n : ℕ} (h : ¬ Named n) : ¬ Named (e n) := by
    rintro (h' | h' | h')
    · exact h (.inl (e.injective (h'.trans e0.symm)))
    · exact h (.inr (.inl (e.injective (h'.trans e1.symm))))
    · exact h (.inr (.inr (e.injective (h'.trans e3.symm))))
  let s' : Sit := ⟨2, s.readout, s.sbit, s.inS ∘ e, s.cls ∘ e, s.leak⟩
  refine ⟨_, ⟨s', ⟨show 2 ≠ 3 by decide, ?_, ho, fun h => ?_, fun h n hn' => hi h _ (en hn'), fun h x => hx h (e x)⟩,
    show 2 < 3 by decide, rfl⟩, ?_⟩
  · change s.sbit = s.inS (e 2); rw [e2]; exact hc
  · change s.inS (e 0) = false; rw [e0]; exact hp h
  · have ho : refOf 2 = refOf s.land := by simp [refOf, show s.land ≠ 0 by omega, show s.land ≠ 1 by omega]
    refine (attrHom (shapeHom (τ T) s.land 2 ho) fun k a ha hk => ?_).sentence_of_posEx hφ h
    have key : e (portionOf ((shapeHom (τ T) s.land 2 ho).toFun a)) = portionOf a := by
      change e (portionOf (leafMap s.land 1 10 11 (leafOf 2) a)) = _
      have ha' : a ∈ [1, 10, 11, leafOf s.land] := ha
      have hL : leafOf s.land = 100 + s.land := by simp [leafOf, show s.land ≠ 0 by omega, show s.land ≠ 1 by omega]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      unfold leafMap
      rcases ha' with rfl | rfl | rfl | rfl
      · rw [if_neg (by omega)]; exact e3
      · rw [if_neg (by omega)]; exact e0
      · rw [if_neg (by omega)]; exact e1
      · rw [if_pos rfl, portionOf_leafOf, portionOf_leafOf, e2]
    match k, hk with
    | 0, hk => exact (congrArg s.inS key).trans hk
    | 1, hk => exact (congrArg s.cls key).trans hk
    | 2, hk => exact (congrArg s.cls key).trans hk
    | 3, hk => exact (congrArg s.cls key).trans hk

theorem encard_representatives_le (T : Prem) : (representatives T).encard ≤ 3 * 2 ^ 4 * 3 ^ 4 := by
  let sit (c : Fin 3 × (Fin 4 → Bool) × (Fin 4 → AClass)) : Sit :=
    ⟨c.1, 0, true, fun n => if h : n < 4 then c.2.1 ⟨n, h⟩ else false,
      fun n => if h : n < 4 then c.2.2 ⟨n, h⟩ else .liner, fun _ => false⟩
  let _ : Fintype AClass := ⟨{.body, .liner, .ext}, by rintro (_ | _ | _) <;> decide⟩
  have hA : Fintype.card AClass = 3 := rfl
  have hsub : representatives T ⊆ Set.range fun c => attrInterp (τ T) (J (sit c)) (attrOf (sit c)) := by
    rintro _ ⟨s, _, h3, rfl⟩
    let c : Fin 3 × (Fin 4 → Bool) × (Fin 4 → AClass) := (⟨s.land, h3⟩, fun i => s.inS i, fun i => s.cls i)
    suffices h : attrHolds (τ T) (J s) (attrOf (sit c)) = attrHolds (τ T) (J s) (attrOf s) from
      ⟨c, congrArg (Interp.mk (σ := attrSig) (fun _ => {a | a ∈ (J s).leaves}) fun _ => none) h⟩
    have hp (a : ℕ) (ha : a ∈ [1, 10, 11, leafOf s.land]) : portionOf a < 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · rw [portionOf_leafOf]; omega
    funext r es
    match r, es with
    | .base _, _ | .attr _, [] | .attr _, _ :: _ :: _ => rfl
    | .attr k, [a] =>
      refine propext (and_congr_right fun ha => ?_)
      have := hp a ha
      match k with
      | 0 | 1 | 2 | 3 => simp [attrOf, sit, c, this]
      | _ + 4 => exact Iff.rfl
  refine (Set.encard_le_encard hsub).trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  simp [hA]
  norm_num

theorem landsInS_certain_iff (T : Prem) :
    (∀ I ∈ integratedFam T, sat I Assign.empty landsInS) ↔ T.outEv = true := by
  refine Iff.trans ?_ (PremiseFamilies.premise_readout T 0)
  have key (s : Sit) (hs : s ∈ ΓT T) :
      sat (attrInterp (τ T) (J s) (attrOf s)) Assign.empty landsInS ↔ OutEv s := by
    rw [AttributeSupply.lands_iff, OutEv, hs.2.1]
    constructor
    · rintro ⟨a, _, b, _, he, _, h⟩
      obtain rfl : b = leafOf s.land := congrArg Prod.snd (List.mem_singleton.1 he)
      simpa [attrOf, portionOf_leafOf] using h
    · intro h
      exact ⟨1, by simp [J, Gl], leafOf s.land, by simp [J, Gl], by simp [J, Gl],
        ⟨1, by simp [J, Gl], (τ T).self_mem_ups 1⟩, by simpa [attrOf, portionOf_leafOf] using h⟩
  exact ⟨fun h s hs => (key s hs).1 (h _ ⟨s, hs, rfl⟩), by rintro h _ ⟨s, hs, rfl⟩; exact (key s hs).2 (h s hs)⟩

theorem rival_landsInS_open (T : Prem) :
    ∃ I ∈ rivalFam T, sat I Assign.empty (lift Organization.Language.atMostOneOut) ∧ ¬ sat I Assign.empty landsInS := by
  refine ⟨_, ⟨J base, fun _ _ => False, J_completes T (base_mem_ΓT T), rfl⟩, ?_, ?_⟩
  · rw [sat_lift]; exact J_atMostOne _ _
  · rw [AttributeSupply.lands_iff]
    rintro ⟨_, _, _, _, _, _, h⟩
    exact h

end Cascade.Organization.Rival.PossibleAnswers.AttributeSentences
