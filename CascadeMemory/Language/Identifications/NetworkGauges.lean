import CascadeMemory.Histories.Records.Alignments
import CascadeMemory.Language.Identifications.PatternPreservingChoices

/-!
# Common labellings of a network of descriptions

* In a network of bijections whose descriptions are all reached from one of them, it is enough to check holonomy on
  one closed walk for each edge off a spanning tree (`holonomy_iff_fundamental`, for any choice of walks from that one).
* On a connected network every identifier assignment is a common labelling of the descriptions, the converse of
  `Network.isIdent_of_gauge` (`exists_gauge_of_isIdent`).
* Transport is a functor from walks to bijections (`Walk.transport_append`, `Walk.transport_reverse`), and
  coherence is its having no holonomy.  If the bijections keep patterns, and pattern-preserving labellings
  `h i : X i ≃ M` of the descriptions by one model are fixed, the bijections become permutations of `M`, and coherence
  says that this cocycle is a coboundary of permutations that keep the patterns `q` of `M`
  (`exists_ident_iff_coboundary`).
* For links that are arbitrary relations, identifiers exist iff every composite correspondence, between two descriptions
  or within one, is a partial bijection (`exists_ident_iff_biUnique`).
* When every pair across two sources is specified as equal or unequal, identifiers are the global names that represent
  the alignment exactly (`isIdent_cross_iff`), so they exist iff it is difunctional (`exists_ident_cross_iff`).
* Two limits: discarding loops in the conflict graph loses contradictions (`colorable_without_ident`), and determinacy
  over the choices of correspondence is neither necessary nor sufficient for determinacy over the assignments of one
  choice (`determinate_unsettled`, `settled_not_determinate`).
-/

set_option autoImplicit false

universe u v w

namespace Cascade.Language.Identifications.CoherentAssignment

theorem isIdent_cross_iff {N₁ N₂ : Type*} {I : Sort*} (ρ : N₁ → N₂ → Prop) (f : N₁ ⊕ N₂ → I) :
    IsIdent (fun a b => ∃ n m, a = .inl n ∧ b = .inr m ∧ ρ n m)
        (fun a b => ∃ n m, a = .inl n ∧ b = .inr m ∧ ¬ ρ n m) f ↔
      ∀ n m, ρ n m ↔ f (.inl n) = f (.inr m) := by
  refine ⟨fun h n m => ⟨fun k => h.1 _ _ ⟨n, m, rfl, rfl, k⟩,
    fun k => by_contra fun k' => h.2 _ _ ⟨n, m, rfl, rfl, k'⟩ k⟩, fun h => ⟨?_, ?_⟩⟩
  · rintro _ _ ⟨n, m, rfl, rfl, k⟩; exact (h n m).1 k
  · rintro _ _ ⟨n, m, rfl, rfl, k⟩ k'; exact k ((h n m).2 k')

theorem exists_ident_cross_iff {N₁ N₂ : Type} (ρ : N₁ → N₂ → Prop) :
    (∃ (I : Type) (f : N₁ ⊕ N₂ → I), IsIdent (fun a b => ∃ n m, a = .inl n ∧ b = .inr m ∧ ρ n m)
      (fun a b => ∃ n m, a = .inl n ∧ b = .inr m ∧ ¬ ρ n m) f) ↔ Assembly.Difunctional ρ := by
  simp only [isIdent_cross_iff, ← Assembly.eqRep_iff_difunctional]
  exact ⟨fun ⟨I, f, h⟩ => ⟨I, f ∘ .inl, f ∘ .inr, h⟩, fun ⟨I, f, g, h⟩ => ⟨I, Sum.elim f g, h⟩⟩

namespace Network

open Relation

variable {ι : Type u} {X : ι → Type u} {Ed : Type w} {src tgt : Ed → ι}

section Bijections

variable (σ : ∀ e, X (src e) ≃ X (tgt e))

theorem holonomy_iff_fundamental {r : ι} (w : ∀ i, Walk src tgt r i) :
    (∀ i (c : Walk src tgt i i), c.transport σ = Equiv.refl (X i)) ↔
      ∀ e, w (tgt e) ≠ (w (src e)).append (.fwd e (.nil _)) → w (src e) ≠ (w (tgt e)).append (.bwd e (.nil _)) →
        ((w (src e)).append (.fwd e (w (tgt e)).reverse)).transport σ = Equiv.refl (X r) := by
  refine ⟨fun h e _ _ => h _ _, fun h => ?_⟩
  have edge : ∀ e x, σ e ((w (src e)).transport σ x) = (w (tgt e)).transport σ x := fun e x => by
    by_cases h1 : w (tgt e) = (w (src e)).append (.fwd e (.nil _))
    · rw [h1, Walk.transport_append]; rfl
    by_cases h2 : w (src e) = (w (tgt e)).append (.bwd e (.nil _))
    · rw [h2, Walk.transport_append]; exact (σ e).apply_symm_apply _
    have := Equiv.congr_fun (h e h1 h2) x
    rw [Walk.transport_append] at this
    simpa [Walk.transport, Walk.transport_reverse] using congrArg ((w (tgt e)).transport σ) this
  have walk : ∀ {i j} (c : Walk src tgt i j) x, c.transport σ ((w i).transport σ x) = (w j).transport σ x := by
    intro i j c x
    induction c with
    | nil => rfl
    | fwd e c ih => exact (congrArg _ (edge e x)).trans ih
    | bwd e c ih => exact (congrArg _ ((σ e).symm_apply_eq.2 (edge e x).symm)).trans ih
  exact fun i c => Equiv.ext fun x => by simpa using walk c (((w i).transport σ).symm x)

theorem exists_gauge_of_isIdent (hc : ∀ i j, Nonempty (Walk src tgt i j)) {I : Type v} {f : (Σ i, X i) → I}
    (hf : IsIdent (NetE src tgt σ) WithinD f) :
    ∃ g : ∀ i, X i ≃ Set.range f, (∀ e x, g (tgt e) (σ e x) = g (src e) x) ∧ ∀ i x, f ⟨i, x⟩ = g i x := by
  refine ⟨fun i => Equiv.ofBijective (fun x => ⟨f ⟨i, x⟩, _, rfl⟩) ⟨fun x y h => ?_, ?_⟩,
    fun e x => Subtype.ext (hf.1 _ _ ⟨e, x, rfl, rfl⟩).symm, fun _ _ => rfl⟩
  · by_contra hne
    exact hf.2 ⟨i, x⟩ ⟨i, y⟩ ⟨rfl, fun h' => hne (sigma_mk_injective h')⟩ (congrArg Subtype.val h)
  · rintro ⟨_, ⟨j, y⟩, rfl⟩
    obtain ⟨c⟩ := hc j i
    exact ⟨c.transport σ y, Subtype.ext (eq_of_eqvGen hf.1 ((eqvGen_iff_exists_walk σ y _).2 ⟨c, rfl⟩)).symm⟩

theorem exists_pattern_labelling {P : Type*} {p : ∀ i, X i → P} (hσ : ∀ e x, p (tgt e) (σ e x) = p (src e) x) (r : ι)
    (hc : ∀ i, Nonempty (Walk src tgt i r)) : ∃ h : ∀ i, X i ≃ X r, ∀ i x, p r (h i x) = p i x := by
  have key : ∀ {i j} (w : Walk src tgt i j) (x : X i), p j (w.transport σ x) = p i x := by
    intro i j w
    induction w with
    | nil => exact fun _ => rfl
    | fwd e w ih => exact fun x => (ih _).trans (hσ e x)
    | bwd e w ih => exact fun x => (ih _).trans (by simpa using (hσ e ((σ e).symm x)).symm)
  exact ⟨fun i => (hc i).some.transport σ, fun i => key _⟩

theorem exists_ident_iff_coboundary {P M : Type*} {p : ∀ i, X i → P} {q : M → P}
    (hσ : ∀ e x, p (tgt e) (σ e x) = p (src e) x) (h : ∀ i, X i ≃ M) (hh : ∀ i x, q (h i x) = p i x) :
    (∃ (I : Type u) (f : (Σ i, X i) → I), IsIdent (NetE src tgt σ) WithinD f) ↔
      ∃ k : ι → Equiv.Perm M, (∀ i m, q (k i m) = q m) ∧
        ∀ e, (h (src e)).symm.trans ((σ e).trans (h (tgt e))) = k (tgt e) * (k (src e))⁻¹ := by
  constructor
  · rw [exists_ident_iff_holonomy]
    intro hol
    let s : Setoid ι := ⟨fun i j => Nonempty (Walk src tgt i j),
      fun i => ⟨.nil i⟩, fun ⟨a⟩ => ⟨a.reverse⟩, fun ⟨a⟩ ⟨b⟩ => ⟨a.append b⟩⟩
    let r : ι → ι := fun i => (Quotient.mk s i).out
    let w : ∀ i, Walk src tgt (r i) i := fun i => (Quotient.mk_out (s := s) i).some
    have key : ∀ {a b i j} (_ : a = b) (u : Walk src tgt a i) (v : Walk src tgt b j) (c : Walk src tgt i j) x,
        h b ((v.transport σ).symm (c.transport σ x)) = h a ((u.transport σ).symm x) := by
      rintro a _ i j rfl u v c x
      have := Equiv.congr_fun (hol a (u.append (c.append v.reverse))) ((u.transport σ).symm x)
      rw [Walk.transport_append, Walk.transport_append, Equiv.apply_symm_apply] at this
      refine congrArg _ ((v.transport σ).symm_apply_eq.2 ?_)
      rw [← Equiv.refl_apply ((u.transport σ).symm x), ← this, Walk.transport_reverse]
    refine ⟨fun i => (h (r i)).symm.trans (((w i).transport σ).trans (h i)), fun i m => ?_, fun e => ?_⟩
    · simp only [Equiv.trans_apply, hh, (w i).transport_pattern hσ]
      rw [← hh, Equiv.apply_symm_apply]
    · ext m
      have := key (congrArg Quotient.out (Quotient.sound (s := s) ⟨.fwd e (.nil _)⟩) : r (src e) = r (tgt e))
        (w (src e)) (w (tgt e))
        (.fwd e (.nil _)) ((h (src e)).symm m)
      change h (tgt e) (σ e _) = h (tgt e) ((w (tgt e)).transport σ ((h (r (tgt e))).symm
        (h (r (src e)) (((w (src e)).transport σ).symm ((h (src e)).symm m)))))
      rw [← this]
      simp [Walk.transport, r]
  · rintro ⟨k, -, hk⟩
    have := isIdent_of_gauge σ (fun i => (h i).trans (k i).symm) fun e x => by
      have := Equiv.congr_fun (hk e) (h (src e) x)
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.mul_apply] at this
      simp [this]
    exact (exists_ident_iff _ _).2 (not_eqvGen_of_isIdent this)

end Bijections

theorem exists_ident_iff_biUnique (E : (Σ i, X i) → (Σ i, X i) → Prop) :
    (∃ (I : Type u) (f : (Σ i, X i) → I), IsIdent E WithinD f) ↔
      ∀ i j, Relator.BiUnique fun (x : X i) (y : X j) => EqvGen E ⟨i, x⟩ ⟨j, y⟩ := by
  rw [exists_ident_iff]
  constructor
  · intro h
    have eq : ∀ {i} {x y : X i}, EqvGen E ⟨i, x⟩ ⟨i, y⟩ → x = y := fun {i x y} hE => by
      by_contra hne
      exact h ⟨_, x⟩ ⟨_, y⟩ ⟨rfl, fun h' => hne (sigma_mk_injective h')⟩ hE
    exact fun i j => ⟨fun _ _ _ h1 h2 => eq (h1.trans _ _ _ (h2.symm _ _)),
      fun _ _ _ h1 h2 => eq ((h1.symm _ _).trans _ _ _ h2)⟩
  · rintro h ⟨i, x⟩ ⟨j, y⟩ ⟨hij, hne⟩ hE
    obtain rfl : i = j := hij
    exact hne (congrArg _ ((h i i).2 (.refl _) hE))

/-! ## Limits -/

theorem colorable_without_ident : ∃ E D : Unit → Unit → Prop,
    (conflictGraph E D).Colorable 1 ∧ ∀ (I : Type v) (f : Unit → I), ¬ IsIdent E D f :=
  ⟨fun _ _ => False, fun _ _ => True,
    ⟨.mk (fun _ => 0) fun {a b} h => (h.ne (Subsingleton.elim (α := Quot _) a b)).elim⟩,
    fun _ _ h => h.2 () () trivial rfl⟩

theorem determinate_unsettled {src tgt : Empty → Bool} (S : Empty → Set (Unit ≃ Unit)) (c : Empty → Unit ≃ Unit) :
    let Id {I : Type} := IsIdent (I := I) (NetE (X := fun _ => Unit) src tgt c) WithinD
    Consistent (X := fun _ => Unit) (src := src) (tgt := tgt) S c ∧
      Determinate (X := fun _ => Unit) (src := src) (tgt := tgt) S ⟨true, ()⟩ ⟨false, ()⟩ ∧
      ∃ f g : (Σ _ : Bool, Unit) → Bool, Id f ∧ Id g ∧ f ⟨true, ()⟩ = f ⟨false, ()⟩ ∧ g ⟨true, ()⟩ ≠ g ⟨false, ()⟩ := by
  have id : ∀ {I : Type} (f : (Σ _ : Bool, Unit) → I) (c : Empty → Unit ≃ Unit),
      IsIdent (NetE (X := fun _ => Unit) src tgt c) WithinD f := fun f c =>
    ⟨fun _ _ ⟨e, _⟩ => e.elim, fun _ _ h => (h.2 (Sigma.ext h.1 HEq.rfl)).elim⟩
  refine ⟨⟨fun e => e.elim, _, _, id Sigma.fst c⟩, .inr fun c' _ h => ?_, fun _ => true, Sigma.fst,
    id _ c, id _ c, rfl, by simp⟩
  exact absurd (eq_of_eqvGen (id Sigma.fst c').1 h) (by simp)

open Examples.TwistedTriangle in
theorem settled_not_determinate :
    (∀ c : Choice, (∀ (I : Type) f, IsIdent (I := I) (TE c) TD f → f ⟨.A, 0⟩ = f ⟨.C, 0⟩) ∨
      ∀ (I : Type) f, IsIdent (I := I) (TE c) TD f → f ⟨.A, 0⟩ ≠ f ⟨.C, 0⟩) ∧
    ¬ Determinate S2 (⟨.A, 0⟩ : Σ d, Parts d) ⟨.C, 0⟩ := by
  refine ⟨fun c => ?_, S2_not_determinate⟩
  have hc : ∀ {I : Type} {f : (Σ d, Parts d) → I}, IsIdent (TE c) TD f → f ⟨.C, 0⟩ = f ⟨.A, c .CA 0⟩ :=
    fun hf => hf.1 _ _ ⟨.CA, 0, rfl, rfl⟩
  by_cases h : c .CA 0 = (0 : Fin 2)
  · exact .inl fun I f hf => by rw [hc hf, h]
  · refine .inr fun I f hf => ?_
    rw [hc hf]
    exact hf.2 _ _ ⟨rfl, fun h' => h (sigma_mk_injective h').symm⟩

end Cascade.Language.Identifications.CoherentAssignment.Network
