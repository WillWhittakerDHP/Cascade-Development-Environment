import CascadeMemory.Language.Identifications.CoherentAssignment

/-!
# When every pattern-preserving correspondence is coherent

In a network of descriptions let `p i x` be the pattern of the constituent `x` of `i`.  If the bijections along the
edges keep patterns, so does transport along every walk (`Walk.transport_pattern`): holonomy moves constituents only
within their pattern, and is the identity at a description whose constituents have distinct patterns, or are told
apart by a finer record that the bijections keep.

If some pattern-preserving choice of bijections exists, then all of them have identity holonomy, so that identifiers
exist (`Network.exists_ident_iff_holonomy`), iff in every connected component that contains a cycle each description
has at most one constituent of each pattern (`forall_holonomy_iff`).  Loops and pairs of parallel edges count as cycles.
With one pattern for all constituents this covers arbitrary bijections, and then asks for at most one constituent in
each description of such a component.  Without a pattern-preserving choice, as when two linked descriptions have
different pattern counts (`Network.card_filter_eq_of_pattern`), the left side holds vacuously.
-/

set_option autoImplicit false

universe u w

namespace Cascade.Language.Identifications.CoherentAssignment

variable {ι : Type u} {X : ι → Type u} {Ed : Type w} {src tgt : Ed → ι} {P : Type*} {p : ∀ i, X i → P}

theorem Walk.transport_pattern {σ : ∀ e, X (src e) ≃ X (tgt e)} (hσ : ∀ e x, p (tgt e) (σ e x) = p (src e) x)
    {i j : ι} (w : Walk src tgt i j) (x : X i) : p j (transport σ w x) = p i x := by
  induction w with
  | nil => rfl
  | fwd e w ih => exact (ih _).trans (hσ e x)
  | bwd e w ih => exact (ih _).trans (by simpa using (hσ e ((σ e).symm x)).symm)

namespace PatternPreserving

/-- A walk that does not use the edge `e`. -/
abbrev Avoiding (src tgt : Ed → ι) (e : Ed) : ι → ι → Type (max u w) :=
  Walk (fun d : {d // d ≠ e} => src d) (fun d : {d // d ≠ e} => tgt d)

/-- The edge `e` lies on a cycle: its ends are joined without it.  A loop does, and so do two parallel edges. -/
def OnCycle (src tgt : Ed → ι) (e : Ed) : Prop := Nonempty (Avoiding src tgt e (tgt e) (src e))

private def length : {i j : ι} → Walk src tgt i j → ℕ
  | _, _, .nil _ => 0
  | _, _, .fwd _ w => length w + 1
  | _, _, .bwd _ w => length w + 1

private lemma split (σ : ∀ e, X (src e) ≃ X (tgt e)) (e : Ed) {i j : ι} (w : Walk src tgt i j) :
    Nonempty (Avoiding src tgt e i j) ∨
    (Nonempty (Avoiding src tgt e i (src e)) ∧ ∃ (u : Walk src tgt i (src e)) (v : Walk src tgt (tgt e) j),
      length u + length v < length w ∧ ∀ x, w.transport σ x = v.transport σ (σ e (u.transport σ x))) ∨
    (Nonempty (Avoiding src tgt e i (tgt e)) ∧ ∃ (u : Walk src tgt i (tgt e)) (v : Walk src tgt (src e) j),
      length u + length v < length w ∧ ∀ x, w.transport σ x = v.transport σ ((σ e).symm (u.transport σ x))) := by
  induction w with
  | nil i => exact .inl ⟨.nil i⟩
  | fwd d w ih =>
    by_cases hd : d = e
    · subst hd
      exact .inr (.inl ⟨⟨.nil _⟩, .nil _, w, by simp [length], fun _ => rfl⟩)
    · have step : ∀ {k}, Avoiding src tgt e (tgt d) k → Avoiding src tgt e (src d) k :=
        fun a => Walk.fwd (src := fun d : {d // d ≠ e} => src d) ⟨d, hd⟩ a
      obtain ⟨⟨a⟩⟩ | ⟨⟨a⟩, u, v, hl, h⟩ | ⟨⟨a⟩, u, v, hl, h⟩ := ih
      · exact .inl ⟨step a⟩
      · exact .inr (.inl ⟨⟨step a⟩, .fwd d u, v, by simp only [length]; omega, fun _ => h _⟩)
      · exact .inr (.inr ⟨⟨step a⟩, .fwd d u, v, by simp only [length]; omega, fun _ => h _⟩)
  | bwd d w ih =>
    by_cases hd : d = e
    · subst hd
      exact .inr (.inr ⟨⟨.nil _⟩, .nil _, w, by simp [length], fun _ => rfl⟩)
    · have step : ∀ {k}, Avoiding src tgt e (src d) k → Avoiding src tgt e (tgt d) k :=
        fun a => Walk.bwd (src := fun d : {d // d ≠ e} => src d) ⟨d, hd⟩ a
      obtain ⟨⟨a⟩⟩ | ⟨⟨a⟩, u, v, hl, h⟩ | ⟨⟨a⟩, u, v, hl, h⟩ := ih
      · exact .inl ⟨step a⟩
      · exact .inr (.inl ⟨⟨step a⟩, .bwd d u, v, by simp only [length]; omega, fun _ => h _⟩)
      · exact .inr (.inr ⟨⟨step a⟩, .bwd d u, v, by simp only [length]; omega, fun _ => h _⟩)

private lemma exists_lift (e : Ed) {i j : ι} (a : Avoiding src tgt e i j) : ∃ w : Walk src tgt i j,
    ∀ σ : ∀ e, X (src e) ≃ X (tgt e), w.transport σ = Walk.transport (fun d : {d // d ≠ e} => σ d) a := by
  induction a with
  | nil i => exact ⟨.nil i, fun _ => rfl⟩
  | fwd d _ ih => exact ih.imp' (.fwd d.1) fun _ h σ => congrArg (Equiv.trans _) (h σ)
  | bwd d _ ih => exact ih.imp' (.bwd d.1) fun _ h σ => congrArg (Equiv.trans _) (h σ)

theorem forall_holonomy_iff
    (hne : ∃ σ : ∀ e, X (src e) ≃ X (tgt e), ∀ e x, p (tgt e) (σ e x) = p (src e) x) :
    (∀ σ : ∀ e, X (src e) ≃ X (tgt e), (∀ e x, p (tgt e) (σ e x) = p (src e) x) →
        ∀ i (w : Walk src tgt i i), w.transport σ = Equiv.refl (X i)) ↔
      ∀ e, OnCycle src tgt e → ∀ j, Nonempty (Walk src tgt (src e) j) → Function.Injective (p j) := by
  classical
  constructor
  · obtain ⟨σ, hσ⟩ := hne
    rintro h e ⟨a⟩ j ⟨v⟩
    suffices Function.Injective (p (src e)) by
      have hv : p j ∘ v.transport σ = p (src e) := funext (v.transport_pattern hσ)
      exact ((v.transport σ).injective_comp _).1 (hv ▸ this)
    -- otherwise exchange two constituents of one pattern before crossing `e`
    intro x y hxy
    let τ : ∀ e, X (src e) ≃ X (tgt e) := Function.update σ e ((Equiv.swap x y).trans (σ e))
    have hτ : ∀ d x, p (tgt d) (τ d x) = p (src d) x := fun d z => by
      obtain rfl | hd := eq_or_ne d e
      · simp only [τ, Function.update_self, Equiv.trans_apply, hσ, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      · simpa [τ, hd] using hσ d z
    obtain ⟨w, hw⟩ := exists_lift (X := X) e a
    have hwτ : w.transport τ = w.transport σ := by
      rw [hw, hw]; congr 1; funext d; exact Function.update_of_ne d.2 ..
    have h1 := Equiv.congr_fun (h σ hσ _ (.fwd e w)) y
    have h2 := Equiv.congr_fun (h τ hτ _ (.fwd e w)) x
    simp only [Walk.transport, hwτ, Equiv.trans_apply, Equiv.refl_apply] at h1 h2
    simpa [τ, h1] using h2.symm
  · intro h σ hσ
    have triv : ∀ {i} (w : Walk src tgt i i), Function.Injective (p i) → w.transport σ = Equiv.refl _ :=
      fun w hi => Equiv.ext fun x => hi (w.transport_pattern hσ x)
    suffices ∀ n i (w : Walk src tgt i i), length w = n → w.transport σ = Equiv.refl (X i) from
      fun i w => this _ i w rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i w hn
    subst hn
    cases w with
    | nil => rfl
    | fwd e w =>
      by_cases he : OnCycle src tgt e
      · exact triv _ (h e he _ ⟨.nil _⟩)
      obtain ha | ⟨ha, -⟩ | ⟨-, u, v, hl, hw⟩ := split σ e w
      · exact (he ha).elim
      · exact (he ha).elim
      · ext x
        simp [Walk.transport, hw, ih _ (by simp only [length]; omega) _ u rfl,
          ih _ (by simp only [length]; omega) _ v rfl]
    | bwd e w =>
      by_cases he : OnCycle src tgt e
      · exact triv _ (h e he _ ⟨.fwd e (.nil _)⟩)
      obtain ⟨⟨a⟩⟩ | ⟨-, u, v, hl, hw⟩ | ⟨⟨a⟩, -⟩ := split σ e w
      · exact (he ⟨a.reverse⟩).elim
      · ext x
        simp [Walk.transport, hw, ih _ (by simp only [length]; omega) _ u rfl,
          ih _ (by simp only [length]; omega) _ v rfl]
      · exact (he ⟨a.reverse⟩).elim

end PatternPreserving
end Cascade.Language.Identifications.CoherentAssignment
