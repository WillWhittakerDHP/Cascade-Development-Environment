import ASIDyn.Dynamics02.Math.Common

/-!
# ASIDyn.Dynamics02.Math.Assemble — two independently cut histories on one clock, assembled

Module path `ASIDyn.Dynamics02.Math.Assemble` (Governor layout clarification for Dynamics02, so that the private leaves lie
outside the accepted library's `ASIMath.+` glob).  Declarations stay in the namespace `ASIMath.Dynamics.TimeSubdivision`.

STATUS: Private candidate of the isolated ASI extension (Dynamics02; not accepted, not promoted; Cascade
unchanged).  Real time; two dynamics `D₁ : Dyn ℝ V₁`, `D₂ : Dyn ℝ V₂`, retained descriptions `π₁`, `π₂` and a
supplied connector relation `C : K₁ → K₂ → Prop` read on the retained values, as in the existing `pairDyn`.
Only the segment and formation laws of `pairDyn` are used; no event branch.

## The missing connection, supplied here

The existing `Align.seg` assumes equal interval endpoints and `pair_assemble` consumes a supplied alignment.
Here the alignment is DERIVED from two separately supplied words `w₁`, `w₂` on the same span:

* `align_cells`: the two component words on the common cells are aligned (`Align`) with the joint word
  `cPair`, at the retained values of the actual presents (the junction key equalities `Align.seg` asks for
  come from the component realizations, not from an assumption).
* `PCompat C a w₁ w₂` (**the pointwise connector premise at the declared keys**): wherever a segment of `w₁`
  and a segment of `w₂` overlap, their supplied profiles are `C`-related at every instant of the overlap.
  It is a premise.  `pcompat_refines`: it passes to subdivisions.  `jcompat_common`: it gives the existing
  `JCompat` of the joint word on the common cells.  `pcompat_of_carriers`: it follows from a pointwise
  relation, on the span, between two carrying behaviours.
* Strength of the premise.  `PCompat` also covers the single instant shared by a segment of one word and the
  NEXT segment of the other, so on arbitrary (unrealized) profile lists it can be strictly stronger than
  `JCompat` of the common cells (`Adverse.pcompat_stronger_unrealized`).  For realized words it is not:
  `pcompat_of_ccompat_carried`.  And it is necessary: `pcompat_of_joint` (every joint realization of the
  derived joint word forces it).
* `common_assemble` (**Target A through the existing constructors**): from component realizations of `w₁`
  and `w₂` with their supplied start and end presents, the derived `Align`, the derived `JCompat`, the
  restricted component realizations, the joint realization by the existing `pair_assemble`, and the joint
  run by the existing `realizes_run`.  Both components start and end at the presents supplied.
* `common_joint_carrier` (**Target A with the actual presents kept**): with named component witnesses, ONE
  joint behaviour `t ↦ (g₁ t, g₂ t)` carries the joint word on the common cells, where each `gᵢ` agrees with
  every supplied witness of component `i` on that witness's own original interval.  So the joint present at
  each common cut — a cut of `w₁`, of `w₂`, or of both — pairs the components' actual presents there.
* `carries_pair`, `carries_unpair`, `common_recover` (**the converse**): a joint carrier of the common
  cells projects to component carriers, which rejoin to the two ORIGINAL presentations `w₁` and `w₂`.
* `common_assemble_same_cuts`: when the cuts already agree, the derived alignment is an alignment of the
  supplied pieces themselves and the joint realization is `pair_assemble` on it.
* `align_pieces_unique`, `common_assemble_supplied`, `common_assemble_inherited` (**the inherited case from
  the inherited premises**): a SUPPLIED `Align` of two event-free words forces equal cuts and its joint list
  is the derived joint word; for strictly increasing cuts, with the supplied `JCompat` and the realizations,
  `PCompat` holds, the common subdivision returns the inputs unchanged, and the derived route gives the
  joint realization on the supplied joint list.
* `joint_refit`: with component `SegFit` (existing `segFit_pair`), a formed joint present with the same joint
  retained start value has a joint realization of the same joint word whose components realize both original
  presentations.  It is a fitted witness from a different start.

* `instant_joint_iff`, `pcompat_start`: the one-instant case is the existing formed joint unit, where the
  premise is vacuous and start compatibility is a separate hypothesis; with positive span the premise
  already gives it.

Downstream (comment pointer only, no import): `ASIDyn.Dynamics02.Interp.Thermal` instantiates
`common_assemble`, `common_joint_carrier` and `common_recover` on the accepted thermal joint suffix.

Not claimed: that `PCompat` holds for given histories (it can fail strictly inside a cell although it holds
at every listed cut — see `Adverse`); anything about events, event times or different event orders.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TimeSubdivision

open ASIMath ASIMath.TimedInput

noncomputable section

/-! ## The connector premise -/

section Premise

variable {K₁ K₂ : Type}

/-- **The pointwise connector premise at the declared keys.**  On every overlap of a segment of the first
word and a segment of the second, the two supplied profiles are `C`-related at every instant. -/
def PCompat (C : K₁ → K₂ → Prop) (a : ℝ) (w₁ : SegWord K₁) (w₂ : SegWord K₂) : Prop :=
  ∀ {s₁ e₁ : ℝ} {q₁ : ℝ → K₁} {s₂ e₂ : ℝ} {q₂ : ℝ → K₂}, Cell a w₁ s₁ e₁ q₁ → Cell a w₂ s₂ e₂ q₂ →
    ∀ t, s₁ ≤ t → t ≤ e₁ → s₂ ≤ t → t ≤ e₂ → C (q₁ t) (q₂ t)

/-- Compatibility of the two profiles of every common cell, throughout the closed cell. -/
def CCompat (C : K₁ → K₂ → Prop) : ℝ → CWord K₁ K₂ → Prop
  | _, [] => True
  | a, (c, q₁, q₂) :: cs => (∀ t, a ≤ t → t ≤ c → C (q₁ t) (q₂ t)) ∧ CCompat C c cs

variable {C : K₁ → K₂ → Prop}

/-- The connector premise passes to subdivisions of either word. -/
theorem pcompat_refines {a : ℝ} {w₁ u₁ : SegWord K₁} {w₂ u₂ : SegWord K₂} (h : PCompat C a w₁ w₂)
    (r₁ : Refines a u₁ w₁) (r₂ : Refines a u₂ w₂) : PCompat C a u₁ u₂ := by
  intro s₁ e₁ q₁ s₂ e₂ q₂ c₁ c₂ t h1 h2 h3 h4
  obtain ⟨s₁', e₁', q₁', c₁', l1, l2, g1⟩ := refines_cell_within r₁ c₁
  obtain ⟨s₂', e₂', q₂', c₂', m1, m2, g2⟩ := refines_cell_within r₂ c₂
  rw [g1 t h1 h2, g2 t h3 h4]
  exact h c₁' c₂' t (le_trans l1 h1) (le_trans h2 l2) (le_trans m1 h3) (le_trans h4 m2)

/-- On common cells the premise is compatibility of each cell's two profiles. -/
theorem ccompat_of_pcompat : ∀ {cs : CWord K₁ K₂} {a : ℝ}, PCompat C a (cLeft cs) (cRight cs) →
    CCompat C a cs
  | [], _, _ => trivial
  | (c, q₁, q₂) :: cs, a, h => by
      refine ⟨fun t h1 h2 => ?_, ccompat_of_pcompat (cs := cs) ?_⟩
      · exact h (s₁ := a) (e₁ := c) (q₁ := q₁) (s₂ := a) (e₂ := c) (q₂ := q₂)
          (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) t h1 h2 h1 h2
      · intro s₁ e₁ r₁ s₂ e₂ r₂ c₁ c₂
        exact h (Or.inr c₁) (Or.inr c₂)

/-- Cell compatibility is the existing `JCompat` of the joint word's pieces. -/
theorem jcompat_of_ccompat : ∀ {cs : CWord K₁ K₂} {a : ℝ}, CCompat C a cs →
    JCompat C (pieces a (cPair cs))
  | [], _, _ => trivial
  | (_, _, _) :: cs, _, h => ⟨h.1, jcompat_of_ccompat (cs := cs) h.2⟩

/-- Conversely, the existing `JCompat` of the joint word's pieces is cell compatibility. -/
theorem ccompat_of_jcompat : ∀ {cs : CWord K₁ K₂} {a : ℝ}, JCompat C (pieces a (cPair cs)) →
    CCompat C a cs
  | [], _, _ => trivial
  | (_, _, _) :: cs, _, h => ⟨h.1, ccompat_of_jcompat (cs := cs) h.2⟩

/-- **`JCompat` of the derived joint word** from the connector premise on the two supplied words. -/
theorem jcompat_common {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁) (h₂ : Asc a w₂)
    (he : endT a w₁ = endT a w₂) (hC : PCompat C a w₁ w₂) :
    JCompat C (pieces a (cPair (common w₁ w₂))) :=
  jcompat_of_ccompat (ccompat_of_pcompat
    (pcompat_refines hC (common_refines_left h₁ h₂ he) (common_refines_right h₁ h₂ he)))

end Premise

/-! ## Carriers and the connector -/

section Carriers

variable {V₁ V₂ K₁ K₂ : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂}
  {C : K₁ → K₂ → Prop}

/-- On each cell a carrier has the cell's profile, and the cell lies inside the word's span. -/
theorem carries_cell {V K : Type} {D : Dyn ℝ V} {π : V → K} {g : ℝ → V} :
    ∀ {w : SegWord K} {a s e : ℝ} {r : ℝ → K}, Carries D π g a w → Cell a w s e r →
      a ≤ s ∧ e ≤ endT a w ∧ Agree s e (fun t => π (g t)) r
  | [], _, _, _, _, _, hc => False.elim hc
  | (_, _) :: w, _, _, _, _, h, hc => by
      rcases hc with ⟨rfl, rfl, rfl⟩ | hc
      · exact ⟨le_refl _, carries_le_endT (w := w) h.2.2.2, h.2.2.1⟩
      · obtain ⟨h1, h2, h3⟩ := carries_cell (w := w) h.2.2.2 hc
        exact ⟨le_trans h.1 h1, h2, h3⟩

/-- The connector premise from a pointwise relation between two carrying behaviours on the span. -/
theorem pcompat_of_carriers {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {g₁ : ℝ → V₁} {g₂ : ℝ → V₂}
    (c₁ : Carries D₁ π₁ g₁ a w₁) (c₂ : Carries D₂ π₂ g₂ a w₂)
    (h : ∀ t, a ≤ t → t ≤ endT a w₁ → C (π₁ (g₁ t)) (π₂ (g₂ t))) : PCompat C a w₁ w₂ := by
  intro s₁ e₁ q₁ s₂ e₂ q₂ k₁ k₂ t h1 h2 h3 h4
  obtain ⟨l₁, m₁, a₁⟩ := carries_cell c₁ k₁
  obtain ⟨-, -, a₂⟩ := carries_cell c₂ k₂
  have e₁' : π₁ (g₁ t) = q₁ t := a₁ t h1 h2
  have e₂' : π₂ (g₂ t) = q₂ t := a₂ t h3 h4
  rw [← e₁', ← e₂']
  exact h t (le_trans l₁ h1) (le_trans h2 m₁)

/-- **The derived alignment.**  Carriers of the two component words on common cells give the existing
`Align` of their pieces with the joint pieces, at the retained values of the carriers' presents. -/
theorem align_cells : ∀ {cs : CWord K₁ K₂} {a : ℝ} {g₁ : ℝ → V₁} {g₂ : ℝ → V₂},
    Carries D₁ π₁ g₁ a (cLeft cs) → Carries D₂ π₂ g₂ a (cRight cs) →
      Align (π₁ (g₁ a)) (π₂ (g₂ a)) (π₁ (g₁ (endT a (cLeft cs)))) (π₂ (g₂ (endT a (cRight cs))))
        (pieces a (cLeft cs)) (pieces a (cRight cs)) (pieces a (cPair cs))
  | [], _, _, _, _, _ => Align.nil rfl rfl
  | (c, q₁, q₂) :: cs, a, g₁, g₂, h₁, h₂ => by
      obtain ⟨hab, -, hag₁, hR₁⟩ := h₁
      obtain ⟨-, -, hag₂, hR₂⟩ := h₂
      have ea₁ : q₁ a = π₁ (g₁ a) := (hag₁ a (le_refl a) hab).symm
      have ea₂ : q₂ a = π₂ (g₂ a) := (hag₂ a (le_refl a) hab).symm
      have ec₁ : π₁ (g₁ c) = q₁ c := hag₁ c hab (le_refl c)
      have ec₂ : π₂ (g₂ c) = q₂ c := hag₂ c hab (le_refl c)
      have ih := align_cells (cs := cs) hR₁ hR₂
      rw [ec₁, ec₂] at ih
      exact Align.seg rfl rfl ea₁ ea₂ ih

/-- **Pairing carriers.**  Component carriers of the common cells whose profiles are compatible on every
cell pair into one carrier of the joint word in `pairDyn`. -/
theorem carries_pair : ∀ {cs : CWord K₁ K₂} {a : ℝ} {g₁ : ℝ → V₁} {g₂ : ℝ → V₂},
    Carries D₁ π₁ g₁ a (cLeft cs) → Carries D₂ π₂ g₂ a (cRight cs) → CCompat C a cs →
      C (π₁ (g₁ a)) (π₂ (g₂ a)) →
      Carries (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (fun t => (g₁ t, g₂ t)) a (cPair cs)
  | [], _, _, _, h₁, h₂, _, hC => ⟨h₁, h₂, hC⟩
  | (c, q₁, q₂) :: cs, a, g₁, g₂, h₁, h₂, hc, _ => by
      obtain ⟨hab, hp₁, hag₁, hR₁⟩ := h₁
      obtain ⟨-, hp₂, hag₂, hR₂⟩ := h₂
      have e₁ : ∀ t, a ≤ t → t ≤ c → π₁ (g₁ t) = q₁ t := hag₁
      have e₂ : ∀ t, a ≤ t → t ≤ c → π₂ (g₂ t) = q₂ t := hag₂
      have hCt : ∀ t, a ≤ t → t ≤ c → C (π₁ (g₁ t)) (π₂ (g₂ t)) := by
        intro t h1 h2
        rw [e₁ t h1 h2, e₂ t h1 h2]
        exact hc.1 t h1 h2
      exact ⟨hab, ⟨hp₁, hp₂, hCt⟩, fun t h1 h2 => Prod.ext (e₁ t h1 h2) (e₂ t h1 h2),
        carries_pair (cs := cs) hR₁ hR₂ hc.2 (hCt c hab (le_refl c))⟩

/-- **Projecting a joint carrier.**  A carrier of the joint word in `pairDyn` projects to component
carriers of the two component words on the same cells, and the cells' profiles are compatible. -/
theorem carries_unpair : ∀ {cs : CWord K₁ K₂} {a : ℝ} {g : ℝ → V₁ × V₂},
    Carries (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) g a (cPair cs) →
      Carries D₁ π₁ (fun t => (g t).1) a (cLeft cs) ∧ Carries D₂ π₂ (fun t => (g t).2) a (cRight cs) ∧
        CCompat C a cs
  | [], _, _, h => ⟨h.1, h.2.1, trivial⟩
  | (c, q₁, q₂) :: cs, a, g, h => by
      obtain ⟨hab, hp, hag, hR⟩ := h
      obtain ⟨i₁, i₂, i₃⟩ := carries_unpair (cs := cs) hR
      have e₁ : ∀ t, a ≤ t → t ≤ c → π₁ (g t).1 = q₁ t :=
        fun t h1 h2 => congrArg Prod.fst (hag t h1 h2)
      have e₂ : ∀ t, a ≤ t → t ≤ c → π₂ (g t).2 = q₂ t :=
        fun t h1 h2 => congrArg Prod.snd (hag t h1 h2)
      refine ⟨⟨hab, hp.1, e₁, i₁⟩, ⟨hab, hp.2.1, e₂, i₂⟩, fun t h1 h2 => ?_, i₃⟩
      rw [← e₁ t h1 h2, ← e₂ t h1 h2]
      exact hp.2.2 t h1 h2

/-- On common cells, compatible profiles give compatible carriers at every instant of the span. -/
theorem ccompat_span : ∀ {cs : CWord K₁ K₂} {a : ℝ} {g₁ : ℝ → V₁} {g₂ : ℝ → V₂},
    Carries D₁ π₁ g₁ a (cLeft cs) → Carries D₂ π₂ g₂ a (cRight cs) → CCompat C a cs → cs ≠ [] →
      ∀ t, a ≤ t → t ≤ endT a (cLeft cs) → C (π₁ (g₁ t)) (π₂ (g₂ t))
  | [], _, _, _, _, _, _, hne => absurd rfl hne
  | (c, q₁, q₂) :: cs, a, g₁, g₂, h₁, h₂, hc, _ => by
      intro t h1 h2
      by_cases ht : t ≤ c
      · have e₁ : π₁ (g₁ t) = q₁ t := h₁.2.2.1 t h1 ht
        have e₂ : π₂ (g₂ t) = q₂ t := h₂.2.2.1 t h1 ht
        rw [e₁, e₂]
        exact hc.1 t h1 ht
      · have hct : c ≤ t := le_of_lt (not_le.mp ht)
        by_cases hne : cs = []
        · subst hne
          exact absurd h2 ht
        · exact ccompat_span (cs := cs) h₁.2.2.2 h₂.2.2.2 hc.2 hne t hct h2

end Carriers

/-! ## Target A: the derived alignment and the joint history -/

section Assemble

variable {V₁ V₂ K₁ K₂ : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂}
  {C : K₁ → K₂ → Prop}

/-- **The one-instant case is the existing formed joint unit.**  For two empty words the common subdivision
is empty and a joint realization is exactly a formed joint present: both components formed and their
retained values `C`-related.  The connector premise `PCompat` is vacuous here, which is why the assembly
theorems take compatibility of the start as a separate hypothesis. -/
theorem instant_joint_iff {a : ℝ} {x y : V₁ × V₂} :
    Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂)
        (pieces a (cPair (common ([] : SegWord K₁) ([] : SegWord K₂)))) x y ↔
      x = y ∧ D₁.Φ x.1 ∧ D₂.Φ x.2 ∧ C (π₁ x.1) (π₂ x.2) := by
  rw [common_nil_left]
  exact Iff.rfl

/-- **With positive span the start is compatible by the premise.**  For two nonempty words realized from
`x₁` and `x₂`, the connector premise at the start instant gives compatibility of the start presents. -/
theorem pcompat_start {a b₁ b₂ : ℝ} {q₁ : ℝ → K₁} {q₂ : ℝ → K₂} {w₁ : SegWord K₁} {w₂ : SegWord K₂}
    (hC : PCompat C a ((b₁, q₁) :: w₁) ((b₂, q₂) :: w₂)) {x₁ y₁ : V₁} {x₂ y₂ : V₂}
    (r₁ : Realizes D₁ π₁ (pieces a ((b₁, q₁) :: w₁)) x₁ y₁)
    (r₂ : Realizes D₂ π₂ (pieces a ((b₂, q₂) :: w₂)) x₂ y₂) : C (π₁ x₁) (π₂ x₂) := by
  obtain ⟨p₁, hab₁, -, hpa₁, hag₁, -⟩ := r₁
  obtain ⟨p₂, hab₂, -, hpa₂, hag₂, -⟩ := r₂
  have e₁ : π₁ x₁ = q₁ a := by
    rw [← hpa₁]
    exact hag₁ a (le_refl a) hab₁
  have e₂ : π₂ x₂ = q₂ a := by
    rw [← hpa₂]
    exact hag₂ a (le_refl a) hab₂
  rw [e₁, e₂]
  exact hC (s₁ := a) (e₁ := b₁) (q₁ := q₁) (s₂ := a) (e₂ := b₂) (q₂ := q₂) (Or.inl ⟨rfl, rfl, rfl⟩)
    (Or.inl ⟨rfl, rfl, rfl⟩) a (le_refl a) hab₁ (le_refl a) hab₂

/-- **Common subdivision, alignment and joint realization from two independently cut histories.**
Two ascending words on the same span, each realized between its supplied presents, with the pointwise
connector premise and a compatible start.  Then, on the derived common cells: the existing `Align` witness;
the existing `JCompat`; each component realized between the SAME supplied presents; ONE joint realization
of the joint word by the existing `pair_assemble`; and an actual joint run over the span by the existing
`realizes_run`. -/
theorem common_assemble {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁) (h₂ : Asc a w₂)
    (he : endT a w₁ = endT a w₂) {x₁ y₁ : V₁} {x₂ y₂ : V₂}
    (r₁ : Realizes D₁ π₁ (pieces a w₁) x₁ y₁) (r₂ : Realizes D₂ π₂ (pieces a w₂) x₂ y₂)
    (hC : PCompat C a w₁ w₂) (hx : C (π₁ x₁) (π₂ x₂)) :
    Align (π₁ x₁) (π₂ x₂) (π₁ y₁) (π₂ y₂) (pieces a (cLeft (common w₁ w₂)))
        (pieces a (cRight (common w₁ w₂))) (pieces a (cPair (common w₁ w₂))) ∧
      JCompat C (pieces a (cPair (common w₁ w₂))) ∧
      Realizes D₁ π₁ (pieces a (cLeft (common w₁ w₂))) x₁ y₁ ∧
      Realizes D₂ π₂ (pieces a (cRight (common w₁ w₂))) x₂ y₂ ∧
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (pieces a (cPair (common w₁ w₂)))
        (x₁, x₂) (y₁, y₂) ∧
      Run (pairDyn D₁ D₂ π₁ π₂ C) a (endT a w₁) (x₁, x₂) (y₁, y₂) := by
  have r₁' := (realizes_refines_iff (common_refines_left h₁ h₂ he)).2 r₁
  have r₂' := (realizes_refines_iff (common_refines_right h₁ h₂ he)).2 r₂
  have hjc : JCompat C (pieces a (cPair (common w₁ w₂))) := jcompat_common h₁ h₂ he hC
  obtain ⟨g₁, c₁, rfl, rfl⟩ := realizes_carrier r₁'
  obtain ⟨g₂, c₂, rfl, rfl⟩ := realizes_carrier r₂'
  have hal := align_cells c₁ c₂
  have hJ := pair_assemble hal hjc r₁' r₂' rfl rfl hx
  refine ⟨hal, hjc, r₁', r₂', hJ, ?_⟩
  rw [← (common_endT h₁ h₂ he).2.2]
  exact word_run hJ

/-- **The joint behaviour through the actual presents.**  With named component witnesses there are
component behaviours `g₁`, `g₂`, each agreeing with every supplied witness on that witness's own original
closed interval and having the supplied start and end, that carry the original words and whose pairing
carries the joint word on the derived common cells in `pairDyn`.  At every common cut the joint present is
`(g₁ c, g₂ c)`: for a component that has this cut it is the present its realization threaded there, for the
other it is the value at `c` of the witness of its segment containing `c`. -/
theorem common_joint_carrier {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁)
    (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂) {ps₁ : List (ℝ → V₁)} {ps₂ : List (ℝ → V₂)}
    {x₁ y₁ : V₁} {x₂ y₂ : V₂} (r₁ : WReal D₁ π₁ a w₁ ps₁ x₁ y₁) (r₂ : WReal D₂ π₂ a w₂ ps₂ x₂ y₂)
    (hC : PCompat C a w₁ w₂) (hx : C (π₁ x₁) (π₂ x₂)) :
    ∃ (g₁ : ℝ → V₁) (g₂ : ℝ → V₂), WAgree g₁ a w₁ ps₁ ∧ WAgree g₂ a w₂ ps₂ ∧ g₁ a = x₁ ∧ g₂ a = x₂ ∧
      g₁ (endT a w₁) = y₁ ∧ g₂ (endT a w₂) = y₂ ∧ Carries D₁ π₁ g₁ a w₁ ∧ Carries D₂ π₂ g₂ a w₂ ∧
      Carries (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (fun t => (g₁ t, g₂ t)) a
        (cPair (common w₁ w₂)) := by
  have R₁ := common_refines_left h₁ h₂ he
  have R₂ := common_refines_right h₁ h₂ he
  obtain ⟨g₁, wa₁, e₁, f₁, c₁, c₁'⟩ := wreal_restrict r₁ R₁
  obtain ⟨g₂, wa₂, e₂, f₂, c₂, c₂'⟩ := wreal_restrict r₂ R₂
  refine ⟨g₁, g₂, wa₁, wa₂, e₁, e₂, f₁, f₂, c₁, c₂,
    carries_pair c₁' c₂' (ccompat_of_pcompat (pcompat_refines hC R₁ R₂)) ?_⟩
  rw [e₁, e₂]
  exact hx

/-- **Recovering both original presentations from a joint carrier of the common cells.**  The component
projections of the joint behaviour carry the two ORIGINAL words (rejoined at the original boundaries), so
each original presentation is realized between the components of the joint start and end presents. -/
theorem common_recover {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁) (h₂ : Asc a w₂)
    (he : endT a w₁ = endT a w₂) {g : ℝ → V₁ × V₂}
    (h : Carries (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) g a (cPair (common w₁ w₂))) :
    Carries D₁ π₁ (fun t => (g t).1) a w₁ ∧ Carries D₂ π₂ (fun t => (g t).2) a w₂ ∧
      Realizes D₁ π₁ (pieces a w₁) (g a).1 (g (endT a (cPair (common w₁ w₂)))).1 ∧
      Realizes D₂ π₂ (pieces a w₂) (g a).2 (g (endT a (cPair (common w₁ w₂)))).2 := by
  obtain ⟨i₁, i₂, -⟩ := carries_unpair h
  have k₁ := carries_rejoin (common_refines_left h₁ h₂ he) i₁
  have k₂ := carries_rejoin (common_refines_right h₁ h₂ he) i₂
  have hE := (common_endT h₁ h₂ he).2.2
  refine ⟨k₁, k₂, ?_, ?_⟩
  · rw [hE]
    exact carries_realizes k₁
  · rw [hE, he]
    exact carries_realizes k₂

/-- **Cuts that already agree: the inherited supplied-alignment case.**  If the two words have the same
cut list, the common subdivision adds no cut; the derived `Align` is an alignment of the SUPPLIED pieces
with the joint pieces, and the joint realization is the existing `pair_assemble` applied to it. -/
theorem common_assemble_same_cuts {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁)
    (h₂ : Asc a w₂) (hcuts : cuts w₁ = cuts w₂) {x₁ y₁ : V₁} {x₂ y₂ : V₂}
    (r₁ : Realizes D₁ π₁ (pieces a w₁) x₁ y₁) (r₂ : Realizes D₂ π₂ (pieces a w₂) x₂ y₂)
    (hC : PCompat C a w₁ w₂) (hx : C (π₁ x₁) (π₂ x₂)) :
    cLeft (common w₁ w₂) = w₁ ∧ cRight (common w₁ w₂) = w₂ ∧
      Align (π₁ x₁) (π₂ x₂) (π₁ y₁) (π₂ y₂) (pieces a w₁) (pieces a w₂)
        (pieces a (cPair (common w₁ w₂))) ∧
      JCompat C (pieces a (cPair (common w₁ w₂))) ∧
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (pieces a (cPair (common w₁ w₂)))
        (x₁, x₂) (y₁, y₂) := by
  have he : endT a w₁ = endT a w₂ := by
    show endL a (cuts w₁) = endL a (cuts w₂)
    rw [hcuts]
  obtain ⟨hal, hjc, -, -, -, -⟩ := common_assemble h₁ h₂ he r₁ r₂ hC hx
  obtain ⟨e₁, e₂⟩ := common_of_cuts_eq w₁ w₂ hcuts
  rw [e₁, e₂] at hal
  exact ⟨e₁, e₂, hal, hjc, pair_assemble hal hjc r₁ r₂ rfl rfl hx⟩

/-- **For realized words the premise is no stronger than cell compatibility.**  `PCompat` also relates a
segment of one word to the NEXT segment of the other at the single cut instant they share, which cell
compatibility of the common cells does not mention.  For words that are carried (realized) the two retained
profiles of one component agree at such an instant, so cell compatibility of the common cells already gives
`PCompat`. -/
theorem pcompat_of_ccompat_carried {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁)
    (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂) {g₁ : ℝ → V₁} {g₂ : ℝ → V₂}
    (c₁ : Carries D₁ π₁ g₁ a w₁) (c₂ : Carries D₂ π₂ g₂ a w₂) (hc : CCompat C a (common w₁ w₂)) :
    PCompat C a w₁ w₂ := by
  have c₁' := carries_restrict (common_refines_left h₁ h₂ he) c₁
  have c₂' := carries_restrict (common_refines_right h₁ h₂ he) c₂
  have hE := (common_endT h₁ h₂ he).1
  intro s₁ e₁ q₁ s₂ e₂ q₂ k₁ k₂ t t1 t2 t3 t4
  obtain ⟨l₁, m₁, a₁⟩ := carries_cell c₁ k₁
  obtain ⟨-, -, a₂⟩ := carries_cell c₂ k₂
  have e₁' : π₁ (g₁ t) = q₁ t := a₁ t t1 t2
  have e₂' : π₂ (g₂ t) = q₂ t := a₂ t t3 t4
  rw [← e₁', ← e₂']
  have hw : w₁ ≠ [] := by
    rintro rfl
    exact k₁
  have hne : common w₁ w₂ ≠ [] := by
    intro hnil
    have h0 : endT a (cLeft (common w₁ w₂)) = a := by
      rw [hnil]
      rfl
    exact absurd (hE.symm.trans h0) (ne_of_gt (asc_lt_endT h₁ hw))
  exact ccompat_span c₁' c₂' hc hne t (le_trans l₁ t1) (by rw [hE]; exact le_trans t2 m₁)

/-- **The premise is necessary.**  Any joint realization of the derived joint word forces `PCompat` on the
two original words.  With `common_assemble`: for realized components, `PCompat` (with a compatible start)
is exactly the condition for a joint realization of the common cells. -/
theorem pcompat_of_joint {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁) (h₂ : Asc a w₂)
    (he : endT a w₁ = endT a w₂) {x y : V₁ × V₂}
    (h : Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (pieces a (cPair (common w₁ w₂))) x y) :
    PCompat C a w₁ w₂ := by
  obtain ⟨g, hc, -, -⟩ := realizes_carrier h
  obtain ⟨-, -, hcc⟩ := carries_unpair hc
  obtain ⟨k₁, k₂, -, -⟩ := common_recover h₁ h₂ he hc
  exact pcompat_of_ccompat_carried h₁ h₂ he k₁ k₂ hcc

/-- **A supplied alignment is the derived one.**  An existing `Align` of the pieces of two event-free words
with a joint list `m` forces the two cut lists to be equal, and `m` IS the joint word on the common cells. -/
theorem align_pieces_unique : ∀ (w₁ : SegWord K₁) (w₂ : SegWord K₂) (a : ℝ) {k₁ l₁ : K₁} {k₂ l₂ : K₂}
    {m : List (KPiece ℝ (K₁ × K₂))}, Align k₁ k₂ l₁ l₂ (pieces a w₁) (pieces a w₂) m →
      cuts w₁ = cuts w₂ ∧ m = pieces a (cPair (common w₁ w₂))
  | [], [], _, _, _, _, _, _, h => by
      cases h
      rw [common_nil_left]
      exact ⟨rfl, rfl⟩
  | [], (_, _) :: _, _, _, _, _, _, _, h => by cases h
  | (_, _) :: _, [], _, _, _, _, _, _, h => by cases h
  | (b₁, q₁) :: w₁, (b₂, q₂) :: w₂, _, _, _, _, _, _, h => by
      cases h with
      | seg ha hb hq₁ hq₂ hal =>
          subst hb
          obtain ⟨ec, em⟩ := align_pieces_unique w₁ w₂ _ hal
          rw [common_eq]
          exact ⟨by simp [ec], by rw [em]; rfl⟩

/-- **The inherited supplied-alignment case, from the inherited premises.**  For two event-free words with
strictly increasing cuts, given what the existing `pair_assemble` consumes — a SUPPLIED `Align` with joint
list `m`, `JCompat C m` and the component realizations — the cut lists agree, `m` is the joint word on the
common cells, the connector premise `PCompat` holds, and the common subdivision returns the two words
unchanged.  `common_assemble_inherited` then runs the derived route to the joint realization on `m`. -/
theorem common_assemble_supplied {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁)
    (h₂ : Asc a w₂) {k₁ l₁ : K₁} {k₂ l₂ : K₂} {m : List (KPiece ℝ (K₁ × K₂))}
    (hal : Align k₁ k₂ l₁ l₂ (pieces a w₁) (pieces a w₂) m) (hjc : JCompat C m) {x₁ y₁ : V₁}
    {x₂ y₂ : V₂} (r₁ : Realizes D₁ π₁ (pieces a w₁) x₁ y₁) (r₂ : Realizes D₂ π₂ (pieces a w₂) x₂ y₂) :
    cuts w₁ = cuts w₂ ∧ m = pieces a (cPair (common w₁ w₂)) ∧ PCompat C a w₁ w₂ ∧
      cLeft (common w₁ w₂) = w₁ ∧ cRight (common w₁ w₂) = w₂ := by
  obtain ⟨hcuts, hm⟩ := align_pieces_unique w₁ w₂ a hal
  subst hm
  have he : endT a w₁ = endT a w₂ := by
    show endL a (cuts w₁) = endL a (cuts w₂)
    rw [hcuts]
  obtain ⟨g₁, c₁, -, -⟩ := realizes_carrier r₁
  obtain ⟨g₂, c₂, -, -⟩ := realizes_carrier r₂
  obtain ⟨e₁, e₂⟩ := common_of_cuts_eq w₁ w₂ hcuts
  exact ⟨hcuts, rfl, pcompat_of_ccompat_carried h₁ h₂ he c₁ c₂ (ccompat_of_jcompat hjc), e₁, e₂⟩

/-- **The derived route reproduces the inherited one.**  From the premises of the existing `pair_assemble`
for two event-free words with strictly increasing cuts (supplied `Align` and `JCompat`, component
realizations, start keys, compatible start), the derived route — `common_assemble_supplied`, then
`common_assemble_same_cuts` — yields the joint realization on the SUPPLIED joint list `m`: the same
proposition `pair_assemble` concludes. -/
theorem common_assemble_inherited {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (h₁ : Asc a w₁)
    (h₂ : Asc a w₂) {k₁ l₁ : K₁} {k₂ l₂ : K₂} {m : List (KPiece ℝ (K₁ × K₂))}
    (hal : Align k₁ k₂ l₁ l₂ (pieces a w₁) (pieces a w₂) m) (hjc : JCompat C m) {x₁ y₁ : V₁}
    {x₂ y₂ : V₂} (r₁ : Realizes D₁ π₁ (pieces a w₁) x₁ y₁) (r₂ : Realizes D₂ π₂ (pieces a w₂) x₂ y₂)
    (hk₁ : π₁ x₁ = k₁) (hk₂ : π₂ x₂ = k₂) (hx : C k₁ k₂) :
    Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m (x₁, x₂) (y₁, y₂) := by
  obtain ⟨hcuts, hm, hP, -, -⟩ := common_assemble_supplied h₁ h₂ hal hjc r₁ r₂
  subst hm
  subst hk₁ hk₂
  exact (common_assemble_same_cuts h₁ h₂ hcuts r₁ r₂ hP hx).2.2.2.2

/-- **Fitting a joint continuation through both original presentations.**  Under component `SegFit`
(joint fitting is the existing `segFit_pair`), every formed joint present with the joint retained start value
of a joint realization of the common cells has a joint realization of the same joint word, with the same
joint retained end value, whose components realize the two ORIGINAL words.  This is a fitted witness from a
different start; it does not keep the original hidden data or end presents. -/
theorem joint_refit (hs₁ : SegFit D₁ π₁) (hs₂ : SegFit D₂ π₂) {a : ℝ} {w₁ : SegWord K₁}
    {w₂ : SegWord K₂} (h₁ : Asc a w₁) (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂) {x y : V₁ × V₂}
    (h : Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (pieces a (cPair (common w₁ w₂))) x y)
    (x' : V₁ × V₂) (hx' : (pairDyn D₁ D₂ π₁ π₂ C).Φ x')
    (hπ : pairKey π₁ π₂ x' = pairKey π₁ π₂ x) :
    ∃ y' : V₁ × V₂,
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (pieces a (cPair (common w₁ w₂))) x' y' ∧
      pairKey π₁ π₂ y' = pairKey π₁ π₂ y ∧
      Realizes D₁ π₁ (pieces a w₁) x'.1 y'.1 ∧ Realizes D₂ π₂ (pieces a w₂) x'.2 y'.2 := by
  obtain ⟨y', hR, hy'⟩ :=
    segword_lift (segFit_pair hs₁ hs₂) x' (realizes_krun _ x y h) hx' hπ
  obtain ⟨g, hc, hgx, hgy⟩ := realizes_carrier hR
  obtain ⟨-, -, k₁, k₂⟩ := common_recover h₁ h₂ he hc
  rw [hgx, hgy] at k₁ k₂
  exact ⟨y', hR, hy', k₁, k₂⟩

end Assemble

end

end ASIMath.Dynamics.TimeSubdivision
