import Research.EditCausation

/-!
# Bridge: RR18.FlatHalpernPearl (Bool roots) and EditCausation (multivalued roots)

B036 critic-1.  `cfg`, `UpdHP`, `ModHP`, `OrigHP` below are verbatim copies of the definitions in
`Research/Organized/FlatHalpernPearl.lean` at exp:3b4f40628651b0b8d5038f1ba2b40792215af987
(namespace `RR18.FlatHalpernPearl`), renamed into this namespace.  We prove that at `α := fun _ => Bool`
they coincide with `EditCausation.UpdatedCause`, `ModifiedCause`, `OriginalCause` for the effect
`fun x => C x = true`.

We also show that two-valuedness is sufficient but not necessary for the exact-certificate
correspondence (a single three-valued coordinate always satisfies it).
-/

set_option autoImplicit false

namespace FlatHPEditBridge

open EditCausation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Verbatim copy of `RR18.FlatHalpernPearl.cfg`. -/
def cfg (a : ι → Bool) (i : ι) (v : Bool) (W : Finset ι) (w : ι → Bool) : ι → Bool :=
  fun j => if j = i then v else if j ∈ W then w j else a j

/-- Verbatim copy of `RR18.FlatHalpernPearl.OrigHP`. -/
def OrigHP (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) : Prop :=
  C a = true ∧ ∃ W : Finset ι, i ∉ W ∧ ∃ w : ι → Bool, ∃ v : Bool,
    C (cfg a i v W w) = false ∧ C (cfg a i (a i) W w) = true

/-- Verbatim copy of `RR18.FlatHalpernPearl.UpdHP`. -/
def UpdHP (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) : Prop :=
  C a = true ∧ ∃ W : Finset ι, i ∉ W ∧ ∃ w : ι → Bool, ∃ v : Bool,
    C (cfg a i v W w) = false ∧ ∀ W' ⊆ W, C (cfg a i (a i) W' w) = true

/-- Verbatim copy of `RR18.FlatHalpernPearl.ModHP`. -/
def ModHP (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) : Prop :=
  C a = true ∧ ∃ W : Finset ι, i ∉ W ∧ ∃ v : Bool, C (cfg a i v W a) = false

theorem cfg_actual_eq_patch (a : ι → Bool) (i : ι) (W : Finset ι) (w : ι → Bool) (hiW : i ∉ W) :
    cfg a i (a i) W w = patch (α := fun _ => Bool) a (fun j => if j ∈ W then w j else a j) W := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [cfg, patch, hiW]
  · by_cases hjW : j ∈ W <;> simp [cfg, patch, hj, hjW]

/-- **UpdHP (Bool) is UpdatedCause at `α := fun _ => Bool`.** -/
theorem updHP_iff_updatedCause (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) :
    UpdHP C a i ↔ UpdatedCause (α := fun _ => Bool) (fun x => C x = true) a i := by
  constructor
  · rintro ⟨ha, W, hiW, w, v, hfail, hhold⟩
    -- contingency b: w on W, a elsewhere (in particular a at i)
    refine ⟨ha, fun j => if j ∈ W then w j else a j, v, by simp [hiW], ?_, fun S hS => ?_⟩
    · have : Function.update (fun j => if j ∈ W then w j else a j) i v = cfg a i v W w := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [cfg]
        · simp [cfg, Function.update_of_ne hj, hj]
      simp only [this, hfail]; decide
    · -- S ⊆ diff a b ⊆ W
      have hSW : S ⊆ W := by
        intro j hj
        have := hS hj
        rw [mem_diff] at this
        by_contra hjW
        simp [hjW] at this
      have hiS : i ∉ S := fun h => hiW (hSW h)
      have h := hhold S hSW
      have : cfg a i (a i) S w = patch (α := fun _ => Bool) a (fun j => if j ∈ W then w j else a j) S := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [cfg, patch, hiS]
        · by_cases hjS : j ∈ S
          · simp [cfg, patch, hj, hjS, hSW hjS]
          · simp [cfg, patch, hj, hjS]
      rw [← this]; exact h
  · rintro ⟨ha, b, x', hbi, hfail, hall⟩
    refine ⟨ha, diff (α := fun _ => Bool) a b, by simp [hbi], b, x', ?_, fun W' hW' => ?_⟩
    · have : cfg a i x' (diff (α := fun _ => Bool) a b) b = Function.update b i x' := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [cfg]
        · by_cases hjd : b j = a j
          · simp [cfg, hj, Function.update_of_ne hj, hjd]
          · simp [cfg, hj, Function.update_of_ne hj, hjd]
      rw [this]; simpa using hfail
    · have hiW' : i ∉ W' := fun h => by simpa [hbi] using hW' h
      have : cfg a i (a i) W' b = patch (α := fun _ => Bool) a b W' := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [cfg, patch, hiW']
        · simp [cfg, patch, hj]
      rw [this]; exact hall W' hW'

/-- **ModHP (Bool) is ModifiedCause at `α := fun _ => Bool`.** -/
theorem modHP_iff_modifiedCause (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) :
    ModHP C a i ↔ ModifiedCause (α := fun _ => Bool) (fun x => C x = true) a i := by
  have key : ∀ (W : Finset ι) (v : Bool), cfg a i v W a = Function.update a i v := by
    intro W v; funext j
    by_cases hj : j = i
    · subst hj; simp [cfg]
    · by_cases hjW : j ∈ W <;> simp [cfg, hj, hjW, Function.update_of_ne hj]
  constructor
  · rintro ⟨ha, W, -, v, hv⟩
    exact ⟨ha, v, by rw [← key W v]; simp [hv]⟩
  · rintro ⟨ha, v, hv⟩
    exact ⟨ha, ∅, by simp, v, by rw [key]; simpa using hv⟩

/-- **OrigHP (Bool) is OriginalCause at `α := fun _ => Bool`.** -/
theorem origHP_iff_originalCause (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) :
    OrigHP C a i ↔ OriginalCause (α := fun _ => Bool) (fun x => C x = true) a i := by
  constructor
  · rintro ⟨ha, W, hiW, w, v, hfail, hhold⟩
    refine ⟨ha, cfg a i (a i) W w, v, by simp [cfg], hhold, ?_⟩
    have : Function.update (cfg a i (a i) W w) i v = cfg a i v W w := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [cfg]
      · simp [cfg, Function.update_of_ne hj, hj]
    rw [this]; simp [hfail]
  · rintro ⟨ha, b, x', hbi, hb, hfail⟩
    refine ⟨ha, Finset.univ.erase i, by simp, b, x', ?_, ?_⟩
    · have : cfg a i x' (Finset.univ.erase i) b = Function.update b i x' := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [cfg]
        · simp [cfg, hj, Function.update_of_ne hj]
      rw [this]; simpa using hfail
    · have : cfg a i (a i) (Finset.univ.erase i) b = b := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [cfg, hbi]
        · simp [cfg, hj]
      rw [this]; exact hb

/-! ## Two-valuedness is sufficient, not necessary -/

/-- One coordinate with three values: the exact-certificate correspondence holds for every effect. -/
theorem single_fin3_correspondence (f : (Unit → Fin 3) → Prop) (a : Unit → Fin 3) :
    UpdatedCause (α := fun _ => Fin 3) f a () ↔
      ∃ S, Minimal (ExactCertifies (α := fun _ => Fin 3) f a) S ∧ () ∈ S := by
  refine ⟨fun h => ?_, mem_minimal_exactCertificate_imp_updatedCause⟩
  obtain ⟨b, ⟨hnb, -⟩, -⟩ := (updatedCause_iff_mem_minimalDefeatingEdit _ a ()).1 h
  -- ∅ is not a certificate (b defeats f), univ is (it forces y = a, and f a holds)
  have ha : f a := h.1
  have hne : ¬ ExactCertifies (α := fun _ => Fin 3) f a ∅ := fun hc => hnb (hc b (by simp))
  have huniv : ExactCertifies (α := fun _ => Fin 3) f a {()} := by
    intro y hy
    have : y = a := by funext u; cases u; exact hy () (by simp)
    rw [this]; exact ha
  refine ⟨{()}, ⟨huniv, fun T hT _ => ?_⟩, by simp⟩
  intro u _
  cases u
  by_contra hT'
  have : T = ∅ := by
    ext u; cases u; simp [hT']
  exact hne (this ▸ hT)

/-- And the actual value need not be two-valued: `TwoValued` fails there. -/
theorem single_fin3_not_twoValued :
    ¬ TwoValued (α := fun (_ : Unit) => Fin 3) (fun _ => (0 : Fin 3)) := by
  intro h
  exact absurd (h () 1 2 (by decide) (by decide)) (by decide)

end FlatHPEditBridge
