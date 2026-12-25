import Cascade.Answer.Readings
import CascadeMemory.Answer.Readings.FieldsOfReadings
import CascadeMemory.Supply.RetainedImage.ForcedFields

open Cascade.Supply.RetainedImage (ForcedFields.D ForcedFields.R)
open Cascade.Sufficiency.PointDetermination (ext)
open Cascade.Answer.Readings.FieldsOfReadings (MultiRelative multiField)


/-!
# Uniform, family-fixed and set-valued readings

* `uniformInvariant_fixedInvariant`: uniform invariance through any observation implies family-fixed invariance.
* `uniformInvariant_id_iff`, `uniformInvariant_const_iff`: through the identity, uniform invariance is
  completion-relative invariance, and through a constant observation it is family-fixed invariance.  Between them it
  weakens as the observation is coarsened (`Space.UniformInvariant.of_resolves`).
* `fixedInvariant_not_uniformInvariant_fst`: family-fixed invariance does not imply uniform invariance, here through
  an observation that is not injective; `Examples.ForcedAndRelativeFields.exDiffer_strict_id` has the identity.
* `invariant_iff_multi`: completion-relative invariance is unchanged if a reading may choose a
  nonempty *set* of meanings within the contract at each member (the field pooling them); under invariance every such
  field is the set of possible answers (`multiField_eq_possible`).
* `invariant_not_hereditary`, `invariant_not_upward`: invariance is preserved neither by
  shrinking the stratum nor by enlarging it.
* `invariant_iff_fixedImage`: the reading space is a family of (member, reading) pairs viewed by the first projection,
  and invariance is uniqueness of the outcome union over all subfamilies with the full stratum as image, as in
  `Cascade.Supply.RetainedImage.fixed_image_exact_iff`.  An answer is forced iff the whole fibre of some stratum member
  outputs it (`Cascade.Supply.RetainedImage.ForcedFields.forced_iff`).

In `Forced ⊆ field M ⊆ Possible` the lower bound need not be attained: no answer may be forced although every relative
reading has a nonempty field (`Cascade.Supply.RetainedImage.ForcedFields.lower_unattained`).
-/

namespace Cascade.Answer.Readings.UniformInvariance
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}

/-! ## The hierarchy of uniform readings -/

theorem uniformInvariant_fixedInvariant {Y : Type} {S : Space X Sig A} (π : X → Y)
    (h : S.UniformInvariant π) : S.FixedInvariant :=
  fun σ σ' hσ hσ' => h _ _ (fixed_relative hσ) (fixed_relative hσ') (fixed_factors π σ)
    (fixed_factors π σ')

theorem uniformInvariant_id_iff {S : Space X Sig A} : S.UniformInvariant id ↔ S.Invariant :=
  ⟨fun h M M' hM hM' => h M M' hM hM' ⟨M, fun _ => rfl⟩ ⟨M', fun _ => rfl⟩,
   fun h => invariant_uniformInvariant id h⟩

theorem uniformInvariant_const_iff {S : Space X Sig A} :
    S.UniformInvariant (fun _ : X => ()) ↔ S.FixedInvariant := by
  constructor
  · exact uniformInvariant_fixedInvariant _
  · rintro h M M' hM hM' ⟨g, hg⟩ ⟨g', hg'⟩
    have e1 : M = fun _ => g () := funext hg
    have e2 : M' = fun _ => g' () := funext hg'
    subst e1 e2
    exact h _ _ hM hM'

/-! ## Multi-valued readings -/

theorem multiField_singleton (S : Space X Sig A) (M : X → Sig) :
    multiField S (fun x => {M x}) = S.field M := by
  ext a
  rw [field_mem_iff]
  constructor
  · rintro ⟨x, hb, σ, hσ, hc, he⟩
    rw [Set.mem_singleton_iff] at hσ; subst hσ; exact ⟨x, hb, hc, he⟩
  · rintro ⟨x, hb, hc, he⟩; exact ⟨x, hb, M x, rfl, hc, he⟩

theorem multiRelative_singleton {S : Space X Sig A} {M : X → Sig} (hM : S.Relative M) :
    MultiRelative S (fun x => {M x}) :=
  fun x hb => ⟨⟨M x, rfl⟩, fun σ hσ => by rw [Set.mem_singleton_iff] at hσ; subst hσ; exact hM x hb⟩

theorem multiField_eq_possible {S : Space X Sig A} (hi : S.Invariant) {G : X → Set Sig}
    (hG : MultiRelative S G) : multiField S G = {a | S.Possible a} := by
  ext a
  constructor
  · rintro ⟨x, hb, σ, hσ, hc, he⟩; exact ⟨x, hb, σ, (hG x hb).2 σ hσ, hc, he⟩
  · intro hp
    obtain ⟨x, hb, hf⟩ := invariant_iff.mp hi a hp
    obtain ⟨σ, hσ⟩ := (hG x hb).1
    obtain ⟨hc, he⟩ := hf σ ((hG x hb).2 σ hσ)
    exact ⟨x, hb, σ, hσ, hc, he⟩

theorem invariant_iff_multi {S : Space X Sig A} :
    S.Invariant ↔
      ∀ G G', MultiRelative S G → MultiRelative S G' → multiField S G = multiField S G' := by
  constructor
  · intro hi G G' hG hG'
    rw [multiField_eq_possible hi hG, multiField_eq_possible hi hG']
  · intro hm M M' hM hM'
    rw [← multiField_singleton, ← multiField_singleton]
    exact hm _ _ (multiRelative_singleton hM) (multiRelative_singleton hM')

/-! ## Invariance and the stratum -/

/-- `exThree` with member `0` removed from the stratum. -/
def exThreeNo0 : Space (Fin 3) Bool Ans := { exThree with base := fun x => x ≠ 0 }

theorem invariant_not_hereditary : exThree.Invariant ∧ ¬ exThreeNo0.Invariant := by
  refine ⟨invariant_not_pointwise.1, fun h => ?_⟩
  rw [invariant_iff] at h
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hp : exThreeNo0.Possible .yes :=
    ⟨2, h20, true, trivial, Or.inr rfl, by simp [exThreeNo0, exThree]⟩
  obtain ⟨x, hx, hf⟩ := h .yes hp
  have h1 := hf true trivial
  have h2 := hf false trivial
  rcases x with ⟨_ | _ | _ | n, hn⟩
  · exact hx rfl
  · simp [exThreeNo0, exThree] at h1
  · simp [exThreeNo0, exThree] at h2
  · omega

/-- Two members: `0` answers `yes` under every reading; `1` is admitted only when the slot holds and
then answers `no`. -/
def exUp : Space (Fin 2) Bool Ans where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun x σ => x = 0 ∨ σ = true
  ans := fun x _ => if x = 0 then .yes else .no

/-- The same space judged on the stratum `{0}` only. -/
def exUp0 : Space (Fin 2) Bool Ans := { exUp with base := fun x => x = 0 }

theorem invariant_not_upward : exUp0.Invariant ∧ ¬ exUp.Invariant := by
  constructor
  · rw [invariant_iff]
    rintro a ⟨x, hx, σ, -, -, he⟩
    refine ⟨0, rfl, fun σ' _ => ⟨Or.inl rfl, ?_⟩⟩
    change x = 0 at hx
    subst hx
    simpa [exUp0, exUp] using he
  · intro h
    rw [invariant_iff] at h
    have hp : exUp.Possible .no := ⟨1, trivial, true, trivial, Or.inr rfl, by simp [exUp]⟩
    obtain ⟨x, -, hf⟩ := h .no hp
    have h1 := hf true trivial
    have h2 := hf false trivial
    rcases x with ⟨_ | _ | n, hn⟩
    · simp [exUp] at h1
    · simp [exUp] at h2
    · omega

/-! ## The reading space as a fixed-image family -/

theorem invariant_iff_fixedImage (S : Space X Sig A) :
    S.Invariant ↔ ∀ G ⊆ ForcedFields.D S, ∀ H ⊆ ForcedFields.D S,
      Prod.fst '' G = {x | S.base x} → Prod.fst '' H = {x | S.base x} →
      ext (ForcedFields.R S) G = ext (ForcedFields.R S) H := by
  rw [invariant_iff_multi]
  have toMulti : ∀ G ⊆ ForcedFields.D S, Prod.fst '' G = {x | S.base x} →
      MultiRelative S (fun x => {σ | (x, σ) ∈ G}) ∧
        multiField S (fun x => {σ | (x, σ) ∈ G}) = ext (ForcedFields.R S) G := by
    intro G hG him
    refine ⟨fun x hb => ?_, ?_⟩
    · have : x ∈ Prod.fst '' G := by rw [him]; exact hb
      obtain ⟨⟨y, σ⟩, hp, rfl⟩ := this
      exact ⟨⟨σ, hp⟩, fun τ hτ => (hG hτ).2⟩
    · ext a
      constructor
      · rintro ⟨x, -, σ, hσ, hc, he⟩; exact ⟨(x, σ), hσ, hc, he⟩
      · rintro ⟨⟨x, σ⟩, hp, hc, he⟩; exact ⟨x, (hG hp).1, σ, hp, hc, he⟩
  constructor
  · intro hm G hG H hH hGi hHi
    obtain ⟨g1, g2⟩ := toMulti G hG hGi
    obtain ⟨h1, h2⟩ := toMulti H hH hHi
    rw [← g2, ← h2]; exact hm _ _ g1 h1
  · intro hf Gm Hm hGm hHm
    let toSet : (X → Set Sig) → Set (X × Sig) := fun K => {p | S.base p.1 ∧ p.2 ∈ K p.1}
    have back : ∀ K, MultiRelative S K → toSet K ⊆ ForcedFields.D S ∧
        Prod.fst '' toSet K = {x | S.base x} ∧ ext (ForcedFields.R S) (toSet K) = multiField S K := by
      intro K hK
      refine ⟨fun p hp => ⟨hp.1, (hK p.1 hp.1).2 _ hp.2⟩, ?_, ?_⟩
      · ext x
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp.1
        · intro hb
          obtain ⟨σ, hσ⟩ := (hK x hb).1
          exact ⟨(x, σ), ⟨hb, hσ⟩, rfl⟩
      · ext a
        constructor
        · rintro ⟨⟨x, σ⟩, ⟨hb, hσ⟩, hc, he⟩; exact ⟨x, hb, σ, hσ, hc, he⟩
        · rintro ⟨x, hb, σ, hσ, hc, he⟩; exact ⟨(x, σ), ⟨hb, hσ⟩, hc, he⟩
    obtain ⟨a1, a2, a3⟩ := back Gm hGm
    obtain ⟨b1, b2, b3⟩ := back Hm hHm
    rw [← a3, ← b3]; exact hf _ a1 _ b1 a2 b2

/-! ## Family-fixed without uniform invariance, through a non-injective observation -/

/-- Members are pairs; the slot holds exactly when the reading equals the first coordinate. -/
def exPair : Space (Bool × Bool) Bool Unit where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun x σ => (σ = x.1)
  ans := fun _ _ => ()

theorem fixedInvariant_not_uniformInvariant_fst :
    ¬ Function.Injective (Prod.fst : Bool × Bool → Bool) ∧
      exPair.FixedInvariant ∧ ¬ exPair.UniformInvariant Prod.fst := by
  have hfix : ∀ τ : Bool, exPair.field (fun _ => τ) = {()} := by
    intro τ
    ext u
    rw [Set.mem_singleton_iff, field_mem_iff]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨(τ, τ), trivial, rfl, Subsingleton.elim _ _⟩⟩
  refine ⟨fun h => ?_, fun σ σ' _ _ => by rw [hfix σ, hfix σ'], fun h => ?_⟩
  · have : ((true, false) : Bool × Bool) = (true, true) := h rfl
    cases this
  · have e := h (fun x => !x.1) (fun _ => true) (fun _ _ => trivial) (fun _ _ => trivial)
      ⟨fun b => !b, fun _ => rfl⟩ ⟨fun _ => true, fun _ => rfl⟩
    have hm : () ∈ exPair.field (fun _ => true) := by rw [hfix]; exact Set.mem_singleton _
    rw [← e, field_mem_iff] at hm
    obtain ⟨x, -, hc, -⟩ := hm
    cases h1 : x.1 <;> simp [exPair, h1] at hc

end Cascade.Answer.Readings.UniformInvariance
