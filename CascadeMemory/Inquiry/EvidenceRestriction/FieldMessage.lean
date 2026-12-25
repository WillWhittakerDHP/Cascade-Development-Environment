import CascadeMemory.Inquiry.EvidenceRestriction.ComponentInterface

/-!
# The open answers as a message

The set of answers a reading leaves open, `FieldAt R q`, can be read
from the inside value of every admitted pair exactly when it is constant on components
(`exists_pres1_iff_const_on_comp`), and this survives all
evidence exactly when the component interface absorbs `q`: inside values that differ on `q` and share a reading
have the same readings (`fieldMessage_all_restrictions_iff`, `absorbing_comp_iff`).  For a compatible interface `I`,
absorption for `I` is this condition together with
stable descent; neither of the two implies the other (`absorbing_comp_descentStable_incomparable`).
For `E2` and the identity no compatible interface is absorbing (`E2_not_absorbing_of_pres1`): each leaves both answers
open at a reading that settles the answer (`E2_field_gap_of_pres1`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent

open Organization.Correspondence.Wholes (Pres1)

variable {X Y V B : Type*} {R : X → Y → Prop} {I : X → V} {J : Y → V}

theorem exists_pres1_iff_const_on_comp [Nonempty V] (R : X → Y → Prop) (J : Y → V) :
    (∃ I : X → V, Pres1 R I J) ↔
      ∀ y y', StableDescent.Comp R (Sum.inr y) (Sum.inr y') → J y = J y' := by
  classical
  constructor
  · rintro ⟨I, hc⟩ y y' h
    exact ((comp_invariant (Sum.elim (I · = J y) (J · = J y)) (fun a z haz => by simp [hc a z haz]) h).1
      rfl).symm
  · intro h
    refine ⟨fun x => if hx : ∃ y, R x y then J hx.choose else Classical.arbitrary V, fun x y hxy => ?_⟩
    have hx : ∃ y, R x y := ⟨y, hxy⟩
    simpa only [dif_pos hx] using h _ _ ((comp_edge hx.choose_spec).symm.trans (comp_edge hxy))

theorem absorbing_comp_iff (R : X → Y → Prop) (q : X → B) :
    Absorbing R (insideComp R) q ↔
      ∀ x x' y, R x y → R x' y → q x ≠ q x' → {z | R x z} = {z | R x' z} := by
  rw [absorbing_iff_equal_readings]
  refine ⟨fun h x x' y hy hy' => h x x' ⟨y, hy⟩ ⟨y, hy'⟩
    (insideComp_eq_iff.2 (comp_of_common_reading hy hy')), fun h x x' _ _ hK hq => ?_⟩
  rw [insideComp_eq_iff] at hK
  by_cases hd : ∃ a b z, StableDescent.Comp R (Sum.inl x) (Sum.inl a) ∧ R a z ∧ R b z ∧ q a ≠ q b
  · -- one adjacent pair with different answers gives the whole component its readings
    obtain ⟨a, b, z, hxa, ha, hb, hab⟩ := hd
    have key {c : X} (hc : StableDescent.Comp R (Sum.inl a) (Sum.inl c)) : {z | R c z} = {z | R a z} := by
      refine (comp_invariant (Sum.elim (fun c => {z | R c z} = {z | R a z}) (R a)) (fun c w hcw => ?_) hc).1 rfl
      refine ⟨fun e => e.subset hcw, fun haw => ?_⟩
      by_cases hca : q c = q a
      · exact (h c b w hcw ((h a b z ha hb hab).subset haw) (hca ▸ hab)).trans (h a b z ha hb hab).symm
      · exact h c a w hcw haw hca
    exact (key hxa.symm).trans (key (hxa.symm.trans hK)).symm
  · push Not at hd
    refine absurd ((comp_invariant (Sum.elim
      (fun a => StableDescent.Comp R (Sum.inl x) (Sum.inl a) ∧ q a = q x)
      fun z => ∃ a, StableDescent.Comp R (Sum.inl x) (Sum.inl a) ∧ q a = q x ∧ R a z)
      (fun a z haz => ⟨fun ha => ⟨a, ha.1, ha.2, haz⟩, ?_⟩) hK).1 ⟨.refl _, rfl⟩).2.symm hq
    rintro ⟨b, hb, hbq, hbz⟩
    exact ⟨hb.trans (comp_of_common_reading hbz haz), (hd b a z hb hbz haz).symm.trans hbq⟩

theorem fieldMessage_all_restrictions_iff (R : X → Y → Prop) (q : X → B) :
    (∀ U W, ∃ m : X → Set B, Pres1 (Restrict R U W) m (FieldAt (Restrict R U W) q)) ↔
      Absorbing R (insideComp R) q := by
  constructor
  · rw [absorbing_comp_iff]
    intro h
    have key {x x' : X} {y : Y} (hy : R x y) (hy' : R x' y) (hq : q x ≠ q x') :
        {z | R x z} ⊆ {z | R x' z} := by
      intro z hz
      obtain ⟨m, hm⟩ := h {x, x'} {y, z}
      have hmem : q x' ∈ FieldAt (Restrict R {x, x'} {y, z}) q z := by
        rw [← hm x z ⟨hz, by simp, by simp⟩, hm x y ⟨hy, by simp, by simp⟩]
        exact ⟨x', ⟨hy', by simp, by simp⟩, rfl⟩
      obtain ⟨a, ⟨ha, rfl | rfl, -⟩, haq⟩ := hmem
      exacts [absurd haq hq, ha]
    exact fun x x' y hy hy' hq => (key hy hy' hq).antisymm (key hy' hy hq.symm)
  · intro h U W
    refine ⟨fun x => IfaceField (Restrict R U W) (insideComp R) q (insideComp R x), fun x y hxy => ?_⟩
    simp only [(fieldStable_iff (pres1_comp R) q).2 h U W y ⟨x, hxy⟩, pres1_comp R x y hxy.1]

theorem absorbing_iff_comp_and_descentStable (hc : Pres1 R I J) (q : X → B) :
    Absorbing R I q ↔ Absorbing R (insideComp R) q ∧ DescentStable R I q := by
  refine ⟨fun h => ⟨fun x x' y y' hy hy' hK => h x x' y y' hy hy'
    (iface_const_on_comp hc (insideComp_eq_iff.1 hK)), h.descentStable⟩, ?_⟩
  rintro ⟨h, hd⟩ x x' y y' hy hy' hI hq
  refine ((descent_all_restrictions_iff R I q).1 hd x x' y y' hy hy' hI hq).elim (fun hx => ?_) id
  exact h x x' y y' hy hy' (insideComp_eq_iff.2 (comp_of_common_reading hx hy')) hq

theorem E2_field_gap_of_pres1 {V : Type*} {I J : Fin 2 → V} (hc : Pres1 E2 I J) :
    FieldAt E2 id 1 = {1} ∧ IfaceField E2 I id (J 1) = Set.univ := by
  have h00 : E2 0 0 := by unfold E2; decide
  have h10 : E2 1 0 := by unfold E2; decide
  have h11 : E2 1 1 := by unfold E2; decide
  have h01 : ¬ E2 0 1 := by unfold E2; decide
  constructor
  · ext b; fin_cases b <;> simp [FieldAt, h01, h11]
  · refine Set.eq_univ_of_forall fun b => ?_
    fin_cases b
    · exact ⟨0, 0, h00, (hc _ _ h00).trans ((hc _ _ h10).symm.trans (hc _ _ h11)), rfl⟩
    · exact ⟨1, 1, h11, hc _ _ h11, rfl⟩

theorem E2_not_absorbing_of_pres1 {I J : Fin 2 → V} (hc : Pres1 E2 I J) :
    ¬ Absorbing E2 I (id : Fin 2 → Fin 2) := fun h =>
  absurd (h 1 0 1 0 (Nat.le_refl 1) (Nat.le_refl 0) ((hc 1 0 (Nat.zero_le 1)).trans (hc 0 0 (Nat.le_refl 0)).symm)
    (by decide)) (by unfold E2; decide)

theorem absorbing_comp_descentStable_incomparable :
    (DescentStable E2 (fun _ => ()) (id : Fin 2 → Fin 2) ∧ ¬ Absorbing E2 (insideComp E2) (id : Fin 2 → Fin 2)) ∧
      Absorbing E1 (insideComp E1) (id : Fin 2 → Fin 2) ∧ ¬ DescentStable E1 (fun _ => ()) (id : Fin 2 → Fin 2) :=
  ⟨⟨E2_stableDescent _ _, E2_not_absorbing_of_pres1 (pres1_comp E2)⟩,
    (absorbing_comp_iff _ _).2 fun _ _ _ hy hy' hq => absurd (hy.trans hy'.symm) hq, E1_not_stableDescent⟩

end Cascade.Inquiry.EvidenceRestriction.StableDescent
