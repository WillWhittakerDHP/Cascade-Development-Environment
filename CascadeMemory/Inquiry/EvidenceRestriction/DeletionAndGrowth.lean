import CascadeMemory.Inquiry.EvidenceRestriction.Counterexamples

/-!
# Descent under no evidence, arbitrary deletion, and growth

For all targets into a nontrivial type, and `I` an interface on the inside values:
with no evidence, descent holds exactly when `I` retains components; when any set of admitted pairs may be
deleted, exactly when the admitted pairs of each fibre form a star, which is stronger than Ferrers fibres; and
if `(I, J)` is compatible and any further pairs compatible with it may be admitted, exactly when the pairs still
missing between equal interface values form a star in each fibre.  A set of pairs is a star when all have one inside
value or all have one reading (`fiberStar_iff`).

Growth can break descent and can restore it: with a constant interface it holds for one pair, fails for the diagonal and
holds for the full square (`descent_not_monotone_in_growth`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent

open Organization.Correspondence.Wholes (Pres1)

variable {X Y V B : Type*} {R : X → Y → Prop} {I : X → V} {J : Y → V}

theorem descent_unrestricted_iff_retainsComp [Nontrivial B] (R : X → Y → Prop) (I : X → V) :
    (∀ q : X → B, ExtDet R q → IfaceDet R I q) ↔ RetainsComp R I := by
  classical
  constructor
  · intro h x x' y y' hxy hx'y' hI
    obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne B
    have := h (fun z => if StableDescent.Comp R (Sum.inl x) (Sum.inl z) then b₀ else b₁)
      (fun a a' z ha ha' => by
        have hc := comp_of_common_reading ha ha'
        simp only [show StableDescent.Comp R (Sum.inl x) (Sum.inl a) ↔
            StableDescent.Comp R (Sum.inl x) (Sum.inl a') from
          ⟨(·.trans hc), (·.trans hc.symm)⟩]) x x' y y' hxy hx'y' hI
    by_contra hn
    exact hb (by simpa [hn, show StableDescent.Comp R (Sum.inl x) (Sum.inl x) from .refl _] using this)
  · intro h q hq x x' y y' hxy hx'y' hI
    refine ((comp_invariant (Sum.elim (fun a => q a = q x) fun z => ∀ a, R a z → q a = q x)
      (fun a z haz => ?_) (h x x' y y' hxy hx'y' hI)).1 rfl).symm
    exact ⟨fun ha b hb => (hq b a z hb haz).trans ha, fun hz => hz a haz⟩

/-- Any two admitted pairs in one interface fibre share their inside value or their reading. -/
def FiberStar (R : X → Y → Prop) (I : X → V) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → x = x' ∨ y = y'

theorem fiberStar_iff : FiberStar R I ↔ ∀ v,
    (∀ x x' y y', R x y → R x' y' → I x = v → I x' = v → x = x') ∨
      ∀ x x' y y', R x y → R x' y' → I x = v → I x' = v → y = y' := by
  refine ⟨fun h v => ?_, fun h x x' y y' hxy hx'y' hI => ?_⟩
  · by_contra! hn
    obtain ⟨⟨a, b, c, d, hac, hbd, ha, hb, hab⟩, e, f, i, j, hei, hfj, he, hf, hij⟩ := hn
    have := h a b c d hac hbd (ha.trans hb.symm)
    have := h a e c i hac hei (ha.trans he.symm)
    have := h a f c j hac hfj (ha.trans hf.symm)
    have := h b e d i hbd hei (hb.trans he.symm)
    have := h b f d j hbd hfj (hb.trans hf.symm)
    grind
  · exact (h (I x)).imp (fun h => h x x' y y' hxy hx'y' rfl hI.symm)
      fun h => h x x' y y' hxy hx'y' rfl hI.symm

theorem descent_all_subrelations_iff_fiberStar [Nontrivial B] (R : X → Y → Prop) (I : X → V) :
    (∀ R' : X → Y → Prop, (∀ x y, R' x y → R x y) → ∀ q : X → B, ExtDet R' q → IfaceDet R' I q) ↔
      FiberStar R I := by
  classical
  constructor
  · intro h x x' y y' hxy hx'y' hI
    by_contra! hn
    obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne B
    have := h (fun a z => a = x ∧ z = y ∨ a = x' ∧ z = y') (by grind)
      (fun a => if a = x then b₀ else b₁) (by unfold ExtDet; grind)
      x x' y y' (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) hI
    simp [hn.1.symm, hb] at this
  · intro h R' hR q hq x x' y y' hxy hx'y' hI
    obtain rfl | rfl := h x x' y y' (hR _ _ hxy) (hR _ _ hx'y') hI
    · rfl
    · exact hq x x' y hxy hx'y'

theorem FiberStar.fiberFerrers (h : FiberStar R I) : FiberFerrers R I := by
  intro x x' y y' hxy hx'y' hI
  obtain rfl | rfl := h x x' y y' hxy hx'y' hI
  exacts [.inl hx'y', .inl hxy]

theorem FiberFerrers.commonValue (h : FiberFerrers R I) : Counterexamples.FiberCommonValue R I :=
  fun x x' y y' hxy hx'y' hI => (h x x' y y' hxy hx'y' hI).elim (⟨x, hxy, ·⟩) (⟨x', ·, hx'y'⟩)

theorem E2_not_fiberStar : ¬ FiberStar E2 (fun _ => ()) := fun h => by
  simpa using h 0 1 0 1 (Nat.le_refl 0) (Nat.le_refl 1) rfl

theorem descent_all_growths_iff_fiberStar [Nontrivial B] (hc : Pres1 R I J) :
    (∀ R' : X → Y → Prop, (∀ x y, R x y → R' x y) → Pres1 R' I J → ∀ q : X → B, DescentStable R' I q) ↔
      FiberStar (fun x y => I x = J y ∧ ¬ R x y) I := by
  simp only [descent_all_targets_iff_fiberFerrers]
  constructor
  · rintro h x x' y y' ⟨hy, hn⟩ ⟨hy', hn'⟩ hI
    by_contra! hne
    have := h (fun a z => R a z ∨ a = x ∧ z = y' ∨ a = x' ∧ z = y) (fun _ _ => .inl)
      (by unfold Pres1 at *; grind) x x' y' y (.inr (.inl ⟨rfl, rfl⟩)) (.inr (.inr ⟨rfl, rfl⟩)) hI
    grind
  · intro h R' hR hc' x x' y y' hxy hx'y' hI
    by_contra! hn
    have := h x x' y' y ⟨hI.trans (hc' _ _ hx'y'), fun h => hn.1 (hR _ _ h)⟩
      ⟨hI.symm.trans (hc' _ _ hxy), fun h => hn.2 (hR _ _ h)⟩ hI
    grind

theorem descent_not_monotone_in_growth [Nontrivial B] :
    (∀ q : Fin 2 → B, DescentStable (fun x y : Fin 2 => x = 0 ∧ y = 0) (fun _ => ()) q) ∧
      (¬ ∀ q : Fin 2 → B, DescentStable E1 (fun _ => ()) q) ∧
      ∀ q : Fin 2 → B, DescentStable (fun _ _ : Fin 2 => True) (fun _ => ()) q := by
  simp only [descent_all_targets_iff_fiberFerrers]
  refine ⟨?_, ?_, fun _ _ _ _ _ _ _ => .inl trivial⟩ <;> simp only [FiberFerrers, E1] <;> decide

end Cascade.Inquiry.EvidenceRestriction.StableDescent
