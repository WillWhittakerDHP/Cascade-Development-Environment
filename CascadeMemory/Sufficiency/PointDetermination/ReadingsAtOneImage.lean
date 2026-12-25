import CascadeMemory.Answer.Readings.FieldsOfReadings
import CascadeMemory.Supply.RetainedImage.ForcedFields

/-!
# Subfamilies with one image

The subfamilies of `D` with view image `S` are the independent nonempty choices in the fibres over `S`
(`choicesEquiv`).  The answers of a reading space are a case: pair each member with its meanings and view the member;
the fields of multi-readings are the possible updated fields at the stratum, with the same fibre system and the same
ambient answers (`multiFields_eq_updated`, `readFibres_eq`).  When the evidence holds throughout `D`, the updated
fields are the attainable ones (`updated_eq_attainable`).
-/

set_option autoImplicit false

namespace Cascade.Sufficiency.PointDetermination.Ladder
open Cascade.Answer.Readings Cascade.Answer.Readings.FieldsOfReadings
open Cascade.Supply.RetainedImage (ForcedFields.D)

variable {M V A X Sig : Type}

/-- A subfamily with image `S` as its traces on the fibres over `S`; the inverse is the union of the choices. -/
def choicesEquiv (D : Set M) (α : M → V) (S : Set V) :
    {Γ : Set M // Γ ⊆ D ∧ α '' Γ = S} ≃ ∀ s : S, {B : Set M // B ⊆ D ∩ α ⁻¹' {s.1} ∧ B.Nonempty} where
  toFun Γ s := ⟨Γ.1 ∩ α ⁻¹' {s.1}, Set.inter_subset_inter_left _ Γ.2.1,
    let ⟨m, hm, h⟩ := Γ.2.2.ge s.2; ⟨m, hm, h⟩⟩
  invFun f := ⟨⋃ s, (f s).1, Set.iUnion_subset fun s _ hm => ((f s).2.1 hm).1, by
    ext v
    simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨m, ⟨s, hm⟩, rfl⟩
      exact ((f s).2.1 hm).2 ▸ s.2
    · intro hv
      obtain ⟨m, hm⟩ := (f ⟨v, hv⟩).2.2
      exact ⟨m, ⟨_, hm⟩, ((f _).2.1 hm).2⟩⟩
  left_inv Γ := Subtype.ext <| Set.ext fun m => by
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hm⟩ => hm.1, fun hm => ⟨⟨α m, Γ.2.2 ▸ ⟨m, hm, rfl⟩⟩, hm, rfl⟩⟩
  right_inv f := funext fun s => Subtype.ext <| Set.ext fun m => by
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    refine ⟨fun ⟨⟨t, hm⟩, h⟩ => ?_, fun hm => ⟨⟨s, hm⟩, ((f s).2.1 hm).2⟩⟩
    obtain rfl : t = s := Subtype.ext (((f t).2.1 hm).2.symm.trans h)
    exact hm

theorem multiFields_eq_updated (S : Space X Sig A) :
    {F | ∃ G, MultiRelative S G ∧ multiField S G = F} =
      updated (ForcedFields.D S) Prod.fst (fun p => S.cons p.1 p.2) (fun p => S.ans p.1 p.2) {x | S.base x} := by
  ext F
  constructor
  · rintro ⟨G, hG, rfl⟩
    refine ⟨{p | S.base p.1 ∧ p.2 ∈ G p.1}, fun p hp => ⟨hp.1, (hG _ hp.1).2 _ hp.2⟩, ?_, ?_⟩
    · exact Set.ext fun x => ⟨fun ⟨p, hp, h⟩ => h ▸ hp.1, fun hx => let ⟨σ, hσ⟩ := (hG x hx).1; ⟨(x, σ), ⟨hx, hσ⟩, rfl⟩⟩
    · exact Set.ext fun a => ⟨fun ⟨p, ⟨⟨hb, hσ⟩, hc⟩, h⟩ => ⟨p.1, hb, p.2, hσ, hc, h⟩,
        fun ⟨x, hb, σ, hσ, hc, h⟩ => ⟨(x, σ), ⟨⟨hb, hσ⟩, hc⟩, h⟩⟩
  · rintro ⟨Γ, hΓ, hi, rfl⟩
    refine ⟨fun x => {σ | (x, σ) ∈ Γ}, fun x hx => ⟨?_, fun σ hσ => (hΓ hσ).2⟩, ?_⟩
    · obtain ⟨⟨_, σ⟩, hp, rfl⟩ := hi.ge hx
      exact ⟨σ, hp⟩
    · exact Set.ext fun a => ⟨fun ⟨x, _, σ, hσ, hc, h⟩ => ⟨(x, σ), ⟨hσ, hc⟩, h⟩,
        fun ⟨p, ⟨hp, hc⟩, h⟩ => ⟨p.1, (hΓ hp).1, p.2, hp, hc, h⟩⟩

theorem readFibres_eq (S : Space X Sig A) :
    gFibres (ForcedFields.D S) Prod.fst (fun p => S.cons p.1 p.2) (fun p => S.ans p.1 p.2) {x | S.base x} =
        readFibres S ∧
      gAmb (ForcedFields.D S) Prod.fst (fun p => S.cons p.1 p.2) (fun p => S.ans p.1 p.2) {x | S.base x} =
        {a | S.Possible a} := by
  have key {x : X} (hx : S.base x) :
      fibreField (ForcedFields.D S) Prod.fst (fun p => S.ans p.1 p.2) x = {a | ∃ σ, S.within x σ ∧ S.ans x σ = a} := by
    ext a
    constructor
    · rintro ⟨⟨_, σ⟩, ⟨⟨_, hw⟩, rfl⟩, h⟩; exact ⟨σ, hw, h⟩
    · rintro ⟨σ, hw, h⟩; exact ⟨(x, σ), ⟨⟨hx, hw⟩, rfl⟩, h⟩
  refine ⟨Set.ext fun B => ⟨?_, ?_⟩, Set.ext fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨x, ⟨hx, hc⟩, rfl⟩; exact ⟨x, hx, fun σ hw => hc (x, σ) ⟨hx, hw⟩ rfl, key hx⟩
  · rintro ⟨x, hx, hc, rfl⟩; exact ⟨x, ⟨hx, by rintro ⟨_, σ⟩ ⟨_, hw⟩ rfl; exact hc σ hw⟩, key hx⟩
  · rintro ⟨p, ⟨⟨hx, hw⟩, _, hc⟩, h⟩; exact ⟨p.1, hx, p.2, hw, hc, h⟩
  · rintro ⟨x, hx, σ, hw, hc, h⟩; exact ⟨(x, σ), ⟨⟨hx, hw⟩, hx, hc⟩, h⟩

theorem updated_eq_attainable {D : Set M} {α : M → V} {e : M → Prop} {q : M → A} {S : Set V} (he : ∀ m ∈ D, e m) :
    lowerS D α e S = S ∧ updated D α e q S = attainable D α q S := by
  refine ⟨Set.ext fun w => ⟨And.left, fun h => ⟨h, fun m hm _ => he m hm⟩⟩, Set.ext fun F => exists_congr fun Γ =>
    and_congr_right fun hΓ => ?_⟩
  rw [show Family.restrict Γ e = Γ from Set.ext fun m => ⟨And.left, fun hm => ⟨hm, he m (hΓ hm)⟩⟩]

end Cascade.Sufficiency.PointDetermination.Ladder
