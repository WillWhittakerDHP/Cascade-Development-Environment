import Organization.Correspondence
import Organization.Indispensable
import Cascade.Assembly

/-!
# When is co-participation a kernel?

For a correspondence `C : A → B → Prop`, co-participation `Organization.Incidence.ShareW C`
relates two fine elements sharing a coarse element.

* `kernel_on_covered_iff_trans`: `ShareW C` is the kernel of a map on covered elements iff it is transitive; the map
  `a ↦ {a' | ShareW C a a'}` will do.  `partialKernel_iff_trans` adds that it is empty off the covered elements.
  `shareW_eq_ker_iff_trans`: over a covering correspondence, `ShareW C` is
  `Cascade.Relational.ker h` for some `h` iff it is transitive.
* `trans_of_difunctional`: co-participation is transitive in a difunctional correspondence.  The converse fails
  (`Examples.NonDifunctional.trans_not_difunctional`).  Difunctionality is the back condition `CBack C Eq`
  (`difunctional_iff_cback_eq`).
* `exact_iff_exchangeInto`, `exact_iff_middleExchange`: when co-participation is a (partial) kernel of `h`, composite
  exactness of `transR` is `ExchangeInto` for `h`, and over a covering correspondence it is `MiddleExchange` for `h`.
  For the graph of a map this is the right-hand side of `Cascade.Relational.push_comp_exact_iff` (`graph_case`).
* `Examples.SeamZones.seam_eq_inZone`: `Seam.C` is `OverlappingZones.inZone` up to `Bool ≃ Fin 2`;
  co-participation there is not transitive, hence a kernel of no map.
-/

namespace Cascade.Organization.Correspondence.CoParticipation
open Cascade.Relational _root_.Organization.Incidence _root_.Organization.Correspondence

variable {A B : Type}

/-- Covered fine elements. -/
def Cov (C : A → B → Prop) (a : A) : Prop := ∃ b, C a b

/-- Transitivity of a homogeneous relation. -/
def Trans' (R : A → A → Prop) : Prop := ∀ a b c, R a b → R b c → R a c

theorem shareW_refl {C : A → B → Prop} {a : A} (h : Cov C a) : ShareW C a a :=
  let ⟨b, hb⟩ := h; ⟨b, hb, hb⟩

theorem cov_left {C : A → B → Prop} {a a' : A} : ShareW C a a' → Cov C a :=
  fun ⟨b, h, _⟩ => ⟨b, h⟩

theorem cov_right {C : A → B → Prop} {a a' : A} : ShareW C a a' → Cov C a' :=
  fun ⟨b, _, h⟩ => ⟨b, h⟩

/-! ## Transitivity -/

theorem kernel_on_covered_iff_trans (C : A → B → Prop) :
    (∃ (ν : Type) (h : A → ν), ∀ a a', Cov C a → Cov C a' → (ShareW C a a' ↔ h a = h a')) ↔
      Trans' (ShareW C) := by
  constructor
  · rintro ⟨ν, h, hk⟩ a b c hab hbc
    exact (hk a c (cov_left hab) (cov_right hbc)).2
      (((hk a b (cov_left hab) (cov_right hab)).1 hab).trans
        ((hk b c (cov_left hbc) (cov_right hbc)).1 hbc))
  · intro ht
    refine ⟨Set A, fun a => {x | ShareW C a x}, fun a a' ha ha' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · ext x
      exact ⟨fun hx => ht _ _ _ (shareW_symm C h) hx, fun hx => ht _ _ _ h hx⟩
    · have : a' ∈ {x | ShareW C a' x} := shareW_refl ha'
      have h' : {x | ShareW C a x} = {x | ShareW C a' x} := h
      rw [← h'] at this; exact this

theorem partialKernel_iff_trans (C : A → B → Prop) :
    (∃ (ν : Type) (h : A → ν), ∀ a a', ShareW C a a' ↔ Cov C a ∧ Cov C a' ∧ h a = h a') ↔
      Trans' (ShareW C) := by
  rw [← kernel_on_covered_iff_trans]
  constructor
  · rintro ⟨ν, h, hk⟩
    exact ⟨ν, h, fun a a' ha ha' => (hk a a').trans ⟨fun x => x.2.2, fun x => ⟨ha, ha', x⟩⟩⟩
  · rintro ⟨ν, h, hk⟩
    refine ⟨ν, h, fun a a' => ⟨fun hs => ⟨cov_left hs, cov_right hs, ?_⟩, fun ⟨ha, ha', he⟩ => ?_⟩⟩
    · exact (hk a a' (cov_left hs) (cov_right hs)).1 hs
    · exact (hk a a' ha ha').2 he

theorem shareW_eq_ker_iff_trans {C : A → B → Prop} (hc : Organization.Grain.Covers C) :
    (∃ (ν : Type) (h : A → ν), ShareW C = ker h) ↔ Trans' (ShareW C) := by
  rw [← kernel_on_covered_iff_trans]
  constructor
  · rintro ⟨ν, h, he⟩
    exact ⟨ν, h, fun a a' _ _ => by rw [he]; rfl⟩
  · rintro ⟨ν, h, hk⟩
    exact ⟨ν, h, funext fun a => funext fun a' => propext (hk a a' (hc a) (hc a'))⟩

/-! ## Difunctional correspondences -/

theorem trans_of_difunctional {C : A → B → Prop} (hd : Cascade.Assembly.Difunctional C) :
    Trans' (ShareW C) := by
  rintro a a' a'' ⟨b, h1, h2⟩ ⟨b', h3, h4⟩
  exact ⟨b', hd a a' b b' h1 h2 h3, h4⟩

theorem difunctional_iff_cback_eq (C : A → B → Prop) :
    Cascade.Assembly.Difunctional C ↔ CBack C Eq := by
  constructor
  · rintro hd b b' c z ⟨y, h1, h2⟩ rfl hz
    exact ⟨b, rfl, hd b b' y z h1 h2 hz⟩
  · intro hb x x' y y' h1 h2 h3
    obtain ⟨c', rfl, hc⟩ := hb x x' x' y' ⟨y, h1, h2⟩ rfl h3
    exact hc

namespace Examples.NonDifunctional
open Cascade.Assembly

theorem trans_not_difunctional :
    Trans' (ShareW NonDifunctional.K) ∧ ¬ Difunctional NonDifunctional.K ∧
      Trans' (ShareM NonDifunctional.K) := by
  refine ⟨fun a _ c _ _ => ⟨true, ?_, ?_⟩, NonDifunctional.not_difunctional,
    fun x _ z _ _ => ⟨false, ?_, ?_⟩⟩ <;> simp [NonDifunctional.K]

theorem shareW_eq_ker_const : ShareW NonDifunctional.K = ker (fun _ : Bool => ()) := by
  funext a a'; apply propext; exact ⟨fun _ => rfl, fun _ => ⟨true, by simp [NonDifunctional.K],
    by simp [NonDifunctional.K]⟩⟩

end Examples.NonDifunctional

/-! ## Composite exactness as an exchange -/

section Exchange
variable {C : A → B → Prop} {R R' : A → A → Prop}

/-- Left factor of a transported composite: `Cᵒᵖ ; R`. -/
def LeftF {A V B : Type} (C : A → B → Prop) (R : A → V → Prop) (x : B) (b : V) : Prop := ∃ a, C a x ∧ R a b
/-- Right factor of a transported composite: `R' ; C`. -/
def RightF {V A B : Type} (C : A → B → Prop) (R' : V → A → Prop) (b : V) (z : B) : Prop := ∃ c, R' b c ∧ C c z

theorem transR_comp_eq_comp :
    transR C (fun a c => comp R R' a c) = comp (LeftF C R) (RightF C R') := by
  funext x z; apply propext
  exact ⟨fun ⟨a, c, hx, hz, b, hr, hr'⟩ => ⟨b, ⟨a, hx, hr⟩, ⟨c, hr', hz⟩⟩,
    fun ⟨b, ⟨a, hx, hr⟩, ⟨c, hr', hz⟩⟩ => ⟨a, c, hx, hz, b, hr, hr'⟩⟩

theorem exact_iff_exchangeInto {ν : Type} {h : A → ν}
    (hk : ∀ a a', ShareW C a a' ↔ Cov C a ∧ Cov C a' ∧ h a = h a') :
    (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
      ExchangeInto (fun x b => LeftF C R x b ∧ Cov C b) h (fun b z => Cov C b ∧ RightF C R' b z)
        (transR C (fun a c => comp R R' a c)) := by
  rw [transR_exact_iff_via, exchangeInto_iff_via]
  constructor
  · rintro H x z ⟨b', ⟨b, ⟨hl, hb⟩, he⟩, ⟨hb', hr⟩⟩
    exact H x z ⟨b', ⟨b, hl, (hk b b').2 ⟨hb, hb', he⟩⟩, hr⟩
  · rintro H x z ⟨b', ⟨b, hl, hs⟩, hr⟩
    obtain ⟨hb, hb', he⟩ := (hk b b').1 hs
    exact H x z ⟨b', ⟨b, ⟨hl, hb⟩, he⟩, ⟨hb', hr⟩⟩

theorem exact_iff_middleExchange {ν : Type} {h : A → ν} (hk : ShareW C = ker h) :
    (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
      MiddleExchange (LeftF C R) h (RightF C R') := by
  rw [transR_exact_iff_via, middleExchange_iff_via, ← hk, ← transR_comp_eq_comp]; rfl

theorem graph_case (f : A → B) :
    (∀ x z, comp (transR (fun a b => f a = b) R) (transR (fun a b => f a = b) R') x z →
        transR (fun a b => f a = b) (fun a c => comp R R' a c) x z) ↔
      MiddleExchange (coR f R) f (Rco f R') := by
  have hk : ShareW (fun a b => f a = b) = ker f := by
    funext a a'; apply propext
    exact ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨f a, rfl, h.symm⟩⟩
  rw [exact_iff_middleExchange hk]; rfl

end Exchange

/-! ## The seam -/

namespace Examples.SeamZones
open Organization.Indispensable.OverlappingZones

/-- The identification of regions: `false ↦ 0`, `true ↦ 1`. -/
def b2f : Bool → Fin 2 := fun c => if c then 1 else 0

theorem b2f_bijective : Function.Bijective b2f := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · revert x y h; decide
  · revert z; decide

theorem seam_eq_inZone (x : Fin 3) (c : Bool) : Seam.C x c ↔ inZone x (b2f c) = true := by
  unfold Seam.C inZone b2f; revert x c; decide

theorem seam_shareW_not_trans :
    ShareW Seam.C 0 1 ∧ ShareW Seam.C 1 2 ∧ ¬ ShareW Seam.C 0 2 ∧ ¬ Trans' (ShareW Seam.C) := by
  have h01 : ShareW Seam.C 0 1 := ⟨false, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  have h12 : ShareW Seam.C 1 2 := ⟨true, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have n02 : ¬ ShareW Seam.C 0 2 := by
    rintro ⟨c, h1, h2⟩; unfold Seam.C at h1 h2; revert c h1 h2; decide
  exact ⟨h01, h12, n02, fun ht => n02 (ht _ _ _ h01 h12)⟩

theorem seam_no_kernel :
    Organization.Grain.Covers Seam.C ∧
    ¬ (∃ (ν : Type) (h : Fin 3 → ν), ∀ a a', Cov Seam.C a → Cov Seam.C a' →
        (ShareW Seam.C a a' ↔ h a = h a')) ∧
    ¬ Cascade.Assembly.Difunctional Seam.C := by
  refine ⟨fun x => ?_, fun h => seam_shareW_not_trans.2.2.2 ((kernel_on_covered_iff_trans _).1 h),
    fun h => Seam.seam_not_cback ((difunctional_iff_cback_eq _).1 h)⟩
  exact ⟨decide (x ≠ 0), by unfold Seam.C; revert x; decide⟩

end Examples.SeamZones

end Cascade.Organization.Correspondence.CoParticipation
