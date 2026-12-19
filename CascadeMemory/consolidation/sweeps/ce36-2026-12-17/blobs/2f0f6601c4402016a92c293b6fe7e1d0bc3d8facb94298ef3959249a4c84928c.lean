import Organization.Correspondence
import Organization.Indispensable
import Cascade.Assembly

/-!
# A003 (A) — When is co-participation a kernel?

For a correspondence `C : A → B → Prop`, co-participation `Organization.Incidence.ShareW C`
relates two fine elements sharing a coarse element.

* `kernel_on_covered_iff_trans` (A1): `ShareW C` is the kernel of a map on covered elements iff
  it is transitive.  `shareW_eq_ker_iff_trans`: over a covering correspondence, `ShareW C` is
  literally `Cascade.Relational.ker h` for some `h` iff it is transitive.
* `trans_of_difunctional` (A2), `difunctional_iff_cback_eq` (difunctional = `CBack C Eq`),
  `NonDif.trans_not_difunctional` (A2 converse fails, on `Cascade.Assembly.NonDifunctional.K`).
* `exact_iff_exchangeInto` / `exact_iff_middleExchange` (A3): when co-participation is a
  (partial) kernel of `h`, composite exactness of `transR` is `ExchangeInto … h …`, and over a
  covering correspondence it is `MiddleExchange … h …`; the graph case gives Book I's
  `push_comp_exact_iff` shape.
* `SeamZones.seam_eq_inZone` (A4): `Seam.C` is `OverlappingZones.inZone` up to `Bool ≃ Fin 2`;
  co-participation there is not transitive, hence a kernel of no map.
-/

namespace A003.CoParticipation
open Cascade.Relational Organization.Incidence Organization.Correspondence

variable {A B : Type}

/-- Covered fine elements. -/
def Cov (C : A → B → Prop) (a : A) : Prop := ∃ b, C a b

/-- Transitivity of a homogeneous relation (spelled out, to avoid any API ambiguity). -/
def Trans' (R : A → A → Prop) : Prop := ∀ a b c, R a b → R b c → R a c

theorem shareW_symm {C : A → B → Prop} {a a' : A} : ShareW C a a' → ShareW C a' a :=
  fun ⟨b, h, h'⟩ => ⟨b, h', h⟩

theorem shareW_refl {C : A → B → Prop} {a : A} (h : Cov C a) : ShareW C a a :=
  let ⟨b, hb⟩ := h; ⟨b, hb, hb⟩

theorem cov_left {C : A → B → Prop} {a a' : A} : ShareW C a a' → Cov C a :=
  fun ⟨b, h, _⟩ => ⟨b, h⟩

theorem cov_right {C : A → B → Prop} {a a' : A} : ShareW C a a' → Cov C a' :=
  fun ⟨b, _, h⟩ => ⟨b, h⟩

/-! ## A1 -/

/-- **A1.** Co-participation is the kernel of some map on covered elements iff it is transitive.
(The witness map is `a ↦ {a' | ShareW C a a'}`; no choice is used.) -/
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
      exact ⟨fun hx => ht _ _ _ (shareW_symm h) hx, fun hx => ht _ _ _ h hx⟩
    · have : a' ∈ {x | ShareW C a' x} := shareW_refl ha'
      have h' : {x | ShareW C a x} = {x | ShareW C a' x} := h
      rw [← h'] at this; exact this

/-- **A1, global form.** Equivalently: `ShareW C a a' ↔ Cov a ∧ Cov a' ∧ h a = h a'` for some `h`
(co-participation is the kernel of `h` restricted to the covered elements, and empty elsewhere). -/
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

/-- **A1 over a covering correspondence**: `ShareW C` is literally `ker h` for some `h` iff it is
transitive. -/
theorem shareW_eq_ker_iff_trans {C : A → B → Prop} (hc : Organization.Grain.Covers C) :
    (∃ (ν : Type) (h : A → ν), ShareW C = ker h) ↔ Trans' (ShareW C) := by
  rw [← kernel_on_covered_iff_trans]
  constructor
  · rintro ⟨ν, h, he⟩
    exact ⟨ν, h, fun a a' _ _ => by rw [he]; rfl⟩
  · rintro ⟨ν, h, hk⟩
    exact ⟨ν, h, funext fun a => funext fun a' => propext (hk a a' (hc a) (hc a'))⟩

/-! ## A2 -/

/-- **A2.** Difunctional correspondences have transitive co-participation. -/
theorem trans_of_difunctional {C : A → B → Prop} (hd : Cascade.Assembly.Difunctional C) :
    Trans' (ShareW C) := by
  rintro a a' a'' ⟨b, h1, h2⟩ ⟨b', h3, h4⟩
  exact ⟨b', hd a a' b b' h1 h2 h3, h4⟩

/-- **The precise strengthening**: difunctionality is the correspondence back condition for the
identity relation — `C` is saturated by its own co-participation. -/
theorem difunctional_iff_cback_eq (C : A → B → Prop) :
    Cascade.Assembly.Difunctional C ↔ CBack C Eq := by
  constructor
  · rintro hd b b' c z ⟨y, h1, h2⟩ rfl hz
    exact ⟨b, rfl, hd b b' y z h1 h2 hz⟩
  · intro hb x x' y y' h1 h2 h3
    obtain ⟨c', rfl, hc⟩ := hb x x' x' y' ⟨y, h1, h2⟩ rfl h3
    exact hc

/-- Difunctionality as one inclusion: `ShareW C ; C ⊆ C`. -/
theorem difunctional_iff_shareW_comp (C : A → B → Prop) :
    Cascade.Assembly.Difunctional C ↔ ∀ a a' b, ShareW C a a' → C a' b → C a b := by
  constructor
  · rintro hd a a' b ⟨y, h1, h2⟩ h3; exact hd a a' y b h1 h2 h3
  · intro h x x' y y' h1 h2 h3; exact h x x' y' ⟨y, h1, h2⟩ h3

namespace NonDif
open Cascade.Assembly

/-- **A2, the converse fails.** On the release's `NonDifunctional.K` (`a = true`, `a' = false`,
`b = true`, `b' = false`: `K a b`, `K a' b`, `K a' b'`, not `K a b'`), co-participation is total,
hence transitive, and `K` is not difunctional.  Co-participation on the other side
(`ShareM`) is total as well. -/
theorem trans_not_difunctional :
    Trans' (ShareW NonDifunctional.K) ∧ ¬ Difunctional NonDifunctional.K ∧
      Trans' (ShareM NonDifunctional.K) := by
  refine ⟨fun a _ c _ _ => ⟨true, ?_, ?_⟩, NonDifunctional.not_difunctional,
    fun x _ z _ _ => ⟨false, ?_, ?_⟩⟩ <;> simp [NonDifunctional.K]

/-- The total co-participation is the kernel of a constant map (A1 applied). -/
theorem shareW_eq_ker_const : ShareW NonDifunctional.K = ker (fun _ : Bool => ()) := by
  funext a a'; apply propext; exact ⟨fun _ => rfl, fun _ => ⟨true, by simp [NonDifunctional.K],
    by simp [NonDifunctional.K]⟩⟩

end NonDif

/-! ## A3 -/

section A3
variable {C : A → B → Prop} {R R' : A → A → Prop}

/-- Left factor of the transported composite: `Cᵒᵖ ; R`. -/
def LeftF (C : A → B → Prop) (R : A → A → Prop) (x : B) (b : A) : Prop := ∃ a, C a x ∧ R a b
/-- Right factor of the transported composite: `R' ; C`. -/
def RightF (C : A → B → Prop) (R' : A → A → Prop) (b : A) (z : B) : Prop := ∃ c, R' b c ∧ C c z

/-- The transported composite is the composite of the two factors (definitional regrouping). -/
theorem transR_comp_eq_comp :
    transR C (fun a c => comp R R' a c) = comp (LeftF C R) (RightF C R') := by
  funext x z; apply propext
  exact ⟨fun ⟨a, c, hx, hz, b, hr, hr'⟩ => ⟨b, ⟨a, hx, hr⟩, ⟨c, hr', hz⟩⟩,
    fun ⟨b, ⟨a, hx, hr⟩, ⟨c, hr', hz⟩⟩ => ⟨a, c, hx, hz, b, hr, hr'⟩⟩

/-- **A3, general (partial kernel).** If co-participation is the kernel of `h` on covered elements
(and empty elsewhere, as it always is), composite exactness of transport is
`ExchangeInto` for `h`, with the two factors restricted to covered middles. -/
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

/-- **A3, covering case.** Over a covering correspondence whose co-participation is `ker h`,
composite exactness of transport is exactly `MiddleExchange (Cᵒᵖ;R) h (R';C)`. -/
theorem exact_iff_middleExchange {ν : Type} {h : A → ν} (hk : ShareW C = ker h) :
    (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
      MiddleExchange (LeftF C R) h (RightF C R') := by
  rw [transR_exact_iff_via, middleExchange_iff_via, ← hk, ← transR_comp_eq_comp]; rfl

/-- **A1 + A3**: over a covering correspondence with transitive co-participation there is one map
`h` such that, for every pair `R, R'`, composite exactness is middle exchange for `h`. -/
theorem exists_middleExchange_of_trans (hc : Organization.Grain.Covers C)
    (ht : Trans' (ShareW C)) :
    ∃ (ν : Type) (h : A → ν), ∀ R R' : A → A → Prop,
      (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
        MiddleExchange (LeftF C R) h (RightF C R') := by
  obtain ⟨ν, h, hk⟩ := (shareW_eq_ker_iff_trans hc).2 ht
  exact ⟨ν, h, fun R R' => exact_iff_middleExchange hk⟩

/-- **The graph case is Book I's**: for the graph of `f`, A3 gives exactly the right-hand side of
`Cascade.Relational.push_comp_exact_iff` (after `transR_graph`). -/
theorem graph_case (f : A → B) :
    (∀ x z, comp (transR (fun a b => f a = b) R) (transR (fun a b => f a = b) R') x z →
        transR (fun a b => f a = b) (fun a c => comp R R' a c) x z) ↔
      MiddleExchange (coR f R) f (Rco f R') := by
  have hk : ShareW (fun a b => f a = b) = ker f := by
    funext a a'; apply propext
    exact ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨f a, rfl, h.symm⟩⟩
  rw [exact_iff_middleExchange hk]; rfl

end A3

/-! ## A4 -/

namespace SeamZones
open Organization.Indispensable.OverlappingZones

/-- The evident identification of regions: `false ↦ 0`, `true ↦ 1`. -/
def b2f : Bool → Fin 2 := fun c => if c then 1 else 0

theorem b2f_bijective : Function.Bijective b2f := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · revert x y h; decide
  · revert z; decide

/-- **A4.** `Seam.C` is `OverlappingZones.inZone` (as a relation) up to `Bool ≃ Fin 2`; the
fine carriers are both `Fin 3` (`Por` is an abbreviation for `Fin 3`). -/
theorem seam_eq_inZone (x : Fin 3) (c : Bool) : Seam.C x c ↔ inZone x (b2f c) = true := by
  unfold Seam.C inZone b2f; revert x c; decide

/-- Co-participation in the seam (equivalently, in the zones) is not transitive: `0` and `1` share
region `false`, `1` and `2` share region `true`, `0` and `2` share nothing. -/
theorem seam_shareW_not_trans :
    ShareW Seam.C 0 1 ∧ ShareW Seam.C 1 2 ∧ ¬ ShareW Seam.C 0 2 ∧ ¬ Trans' (ShareW Seam.C) := by
  have h01 : ShareW Seam.C 0 1 := ⟨false, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  have h12 : ShareW Seam.C 1 2 := ⟨true, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have n02 : ¬ ShareW Seam.C 0 2 := by
    rintro ⟨c, h1, h2⟩; unfold Seam.C at h1 h2; revert c h1 h2; decide
  exact ⟨h01, h12, n02, fun ht => n02 (ht _ _ _ h01 h12)⟩

/-- Hence the seam's co-participation is the kernel of no map on covered elements (A1), the
seam is not difunctional (A2 / `difunctional_iff_cback_eq` with `Seam.seam_not_cback`), though it
covers. -/
theorem seam_no_kernel :
    Organization.Grain.Covers Seam.C ∧
    ¬ (∃ (ν : Type) (h : Fin 3 → ν), ∀ a a', Cov Seam.C a → Cov Seam.C a' →
        (ShareW Seam.C a a' ↔ h a = h a')) ∧
    ¬ Cascade.Assembly.Difunctional Seam.C := by
  refine ⟨fun x => ?_, fun h => seam_shareW_not_trans.2.2.2 ((kernel_on_covered_iff_trans _).1 h),
    fun h => Seam.seam_not_cback ((difunctional_iff_cback_eq _).1 h)⟩
  exact ⟨decide (x ≠ 0), by unfold Seam.C; revert x; decide⟩

/-- The same for the zones relation itself, transported along `seam_eq_inZone`. -/
theorem inZone_shareW_not_trans : ¬ Trans' (ShareW (fun x z => inZone x z = true)) := by
  intro ht
  have := ht 0 1 2 ⟨0, by decide, by decide⟩ ⟨1, by decide, by decide⟩
  obtain ⟨z, h1, h2⟩ := this
  revert z h1 h2; decide

end SeamZones

end A003.CoParticipation
