import CascadeMemory.Withdrawal.Cuts.CompositionLimits
import Cascade.Assembly

/-!
# Requirements that span a cut

The violations of matched pairs are the unions of violations of the two halves exactly when, for each requirement, the
pairs that satisfy it are closed under recombination at every separator value (`exists_union_iff_irect`). A requirement
can satisfy this without being read on one side (`disjunction_union_not_one_sided`). Further violations of
a whole act, while they are not withdrawn, as a restriction of the wholes (`admV_joint_iff`), and one cut at which they
occur can break the product along a path (`second_cut_overadmits`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.Composition.Limits

open Set

theorem exists_union_iff_irect {XL XR T : Type} {C : Type*} (σL : XL → T) (σR : XR → T) (viol : XL → XR → Set C) :
    (∃ (vL : XL → Set C) (vR : XR → Set C), ∀ x y, σL x = σR y → viol x y = vL x ∪ vR y) ↔
      ∀ c, Assembly.IRect σL σR {p | σL p.1 = σR p.2 ∧ c ∉ viol p.1 p.2} := by
  constructor
  · rintro ⟨vL, vR, h⟩ c
    refine ⟨fun p hp => hp.1, fun p ⟨hp, hc⟩ q ⟨hq, hd⟩ hpq => ⟨hpq, ?_⟩⟩
    rw [h _ _ hp] at hc
    rw [h _ _ hq] at hd
    rw [h _ _ hpq]
    exact fun h => h.elim (fun h => hc (.inl h)) fun h => hd (.inr h)
  · intro h
    refine ⟨fun x => {c | ∀ y, σL x = σR y → c ∈ viol x y}, fun y => {c | ∀ x, σL x = σR y → c ∈ viol x y},
      fun x y hxy => Subset.antisymm (fun c hc => ?_) ?_⟩
    · by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_forall] at hn
      obtain ⟨⟨y', h1, h2⟩, x', h3, h4⟩ := hn
      exact ((h c).2 (x, y') ⟨h1, h2⟩ (x', y) ⟨h3, h4⟩ hxy).2 hc
    · rintro c (hc | hc)
      exacts [hc y hxy, hc x hxy]

theorem disjunction_union_not_one_sided :
    let both : Bool → Bool → Set Unit := fun x y => {_c | ¬ (x = false ∧ y = false)}
    let same : Bool → Bool → Set Unit := fun x y => {_c | x ≠ y}
    (∃ vL vR : Bool → Set Unit, ∀ x y, both x y = vL x ∪ vR y) ∧
      (¬ ∃ v : Bool → Set Unit, ∀ x y, both x y = v x) ∧ (¬ ∃ v : Bool → Set Unit, ∀ x y, both x y = v y) ∧
      ¬ ∃ vL vR : Bool → Set Unit, ∀ x y, same x y = vL x ∪ vR y := by
  intro both same
  refine ⟨⟨fun x => {_c | x = true}, fun y => {_c | y = true}, fun x y => ?_⟩, ?_, ?_, ?_⟩
  · ext; cases x <;> cases y <;> simp [both]
  · rintro ⟨v, h⟩
    have := (h false false).trans (h false true).symm
    simpa [both] using Set.ext_iff.1 this ()
  · rintro ⟨v, h⟩
    have := (h false false).trans (h true false).symm
    simpa [both] using Set.ext_iff.1 this ()
  · rintro ⟨vL, vR, h⟩
    have h00 := Set.ext_iff.1 (h false false) ()
    have h11 := Set.ext_iff.1 (h true true) ()
    have h01 := Set.ext_iff.1 (h false true) ()
    simp [same] at h00 h11 h01
    tauto

theorem admV_joint_iff {XL XR W U V C : Type*} (qL : XL → U) (vL : XL → Set C) (qR : XR → V) (vR : XR → Set C)
    (rL : W → XL) (rR : W → XR) (joint : W → Set C) (u : U) (v : V) (D : Set C) :
    AdmV qL qR rL rR (fun w => vL (rL w) ∪ vR (rR w) ∪ joint w) u v D ↔
      AdmW qL vL qR vR (fun w : {w // joint w ⊆ D} => rL w) (fun w => rR w) u v D :=
  ⟨fun ⟨w, h1, h2, h⟩ => ⟨⟨w, subset_union_right.trans h⟩, h1, h2, subset_union_left.trans h⟩,
    fun ⟨w, h1, h2, h⟩ => ⟨w, h1, h2, union_subset h w.2⟩⟩

theorem second_cut_overadmits :
    let vL : Bool × Bool → Set Req := fun p => if p.1 = p.2 then ∅ else {Req.e12}
    let vR : Bool × Bool → Set Req := fun p => if p.1 = p.2 then ∅ else {Req.e23}
    let viol : Bool × Bool × Bool → Set Req := fun w =>
      vL (w.1, w.2.1) ∪ vR (w.2.1, w.2.2) ∪ (if w.1 = w.2.1 ∧ w.2.1 = w.2.2 then {Req.c} else ∅)
    let copy : Mat Bool Bool Req := AdmS id id fun _ => ∅
    let rest : Mat Bool Bool Req := AdmS (fun w : Bool × Bool × Bool => w.1) (fun w => w.2.2) viol
    let whole : Mat Bool Bool Req := AdmW id (fun _ => ∅) (fun w : Bool × Bool × Bool => w.2.2) viol
      (W := Function.Pullback id fun w : Bool × Bool × Bool => w.1) (fun p => p.1.1) (fun p => p.1.2)
    whole = mul copy rest ∧ mul (mul copy (AdmS Prod.fst Prod.snd vL)) (AdmS Prod.fst Prod.snd vR) false false ∅ ∧
      ¬ whole false false ∅ := by
  intro vL vR viol copy rest whole
  have h : whole = mul copy rest := compose_mat _ _ _ _ _ _
  obtain ⟨⟨t, hl, hr⟩, hn⟩ := joint_overadmits
  refine ⟨h, ⟨t, ⟨false, ⟨false, rfl, rfl, subset_rfl⟩, (admS_swap _ _ _ _ _ _).1 hl⟩, hr⟩, fun hw => hn ?_⟩
  rw [h] at hw
  obtain ⟨_, ⟨_, rfl, rfl, -⟩, w, h1, h2, h3⟩ := hw
  exact ⟨w, h1, h2, h3⟩

end Cascade.Withdrawal.Cuts.Composition.Limits
