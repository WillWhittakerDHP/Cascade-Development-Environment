import Mathlib.Combinatorics.Hall.Finite

/-!
# Selecting one compatible label at each case

`K r x` says that the label `r` is compatible with the case `x`, and `q` is one question.  Let every case have a
compatible label.

* `selector_iff_representatives`: compatible labels can be selected so that every answer possible with a label is still
  given at a case assigned that label, exactly when the realized label-answer pairs have distinct representatives among
  the cases.
* `selector_iff_hall`: with finitely many realized pairs, each with finitely many cases, this is Hall's condition.
* `uniform_selector_iff`: a fixed selection of compatible labels preserves the answers after every restriction of the
  cases exactly when each case has no compatible label but the selected one.
-/
namespace Cascade.Answer.Field.LabelSelection

variable {X R A : Type*}

/-- The label-answer pairs actually realized on the cases `X`. -/
def RealizedPair (K : R → X → Prop) (q : X → A) :=
  {p : R × A // ∃ x, K p.1 x ∧ q x = p.2}

/-- Every value possible with a label occurs at a case assigned that label. -/
def PreservesFields (K : R → X → Prop) (q : X → A) (o : X → R) : Prop :=
  ∀ r x, K r x → ∃ y, o y = r ∧ q y = q x

theorem selector_iff_representatives (K : R → X → Prop) (q : X → A)
    (cover : ∀ x, ∃ r, K r x) :
    (∃ o : X → R, (∀ x, K (o x) x) ∧ PreservesFields K q o) ↔
    ∃ s : RealizedPair K q → X, Function.Injective s ∧
      ∀ p, K p.val.1 (s p) ∧ q (s p) = p.val.2 := by
  classical
  constructor
  · rintro ⟨o, hlegal, hp⟩
    have witness (p : RealizedPair K q) :
        ∃ y, o y = p.val.1 ∧ q y = p.val.2 := by
      obtain ⟨x, hk, hx⟩ := p.property
      obtain ⟨y, hy, hq⟩ := hp _ x hk
      exact ⟨y, hy, hq.trans hx⟩
    choose s hs using witness
    refine ⟨s, ?_, ?_⟩
    · intro p t heq
      apply Subtype.ext
      exact Prod.ext ((hs p).1.symm.trans ((congrArg o heq).trans (hs t).1))
        ((hs p).2.symm.trans ((congrArg q heq).trans (hs t).2))
    · intro p
      exact ⟨(hs p).1 ▸ hlegal (s p), (hs p).2⟩
  · rintro ⟨s, hinj, hs⟩
    let o (x : X) : R := if h : ∃ p, s p = x then h.choose.val.1 else (cover x).choose
    have assigned (p : RealizedPair K q) : o (s p) = p.val.1 := by
      have h : ∃ t, s t = s p := ⟨p, rfl⟩
      simp only [o, dite_eq_left h]
      rw [hinj h.choose_spec]
    refine ⟨o, ?_, ?_⟩
    · intro x
      by_cases h : ∃ p, s p = x
      · rw [← h.choose_spec, assigned]
        exact (hs h.choose).1
      · simpa only [o, dite_eq_right h] using (cover x).choose_spec
    · intro r x hk
      let p : RealizedPair K q := ⟨(r, q x), x, hk, rfl⟩
      exact ⟨s p, assigned p, (hs p).2⟩

theorem uniform_selector_iff (K : R → X → Prop) (q : X → A) (o : X → R)
    (legal : ∀ x, K (o x) x) :
    (∀ (G : X → Prop) r x, G x → K r x →
      ∃ y, G y ∧ o y = r ∧ q y = q x) ↔
    ∀ r x, K r x ↔ o x = r := by
  constructor
  · intro h r x
    constructor
    · intro hk
      obtain ⟨y, hy, hr, _⟩ := h (fun z => z = x) r x rfl hk
      cases hy
      exact hr
    · rintro rfl
      exact legal x
  · intro h G r x hx hk
    exact ⟨x, hx, (h r x).1 hk, rfl⟩

theorem selector_iff_hall (K : R → X → Prop) (q : X → A)
    (cover : ∀ x, ∃ r, K r x) [Finite (RealizedPair K q)] [DecidableEq X]
    (witnesses : RealizedPair K q → Finset X)
    (mem_iff : ∀ p x, x ∈ witnesses p ↔ K p.val.1 x ∧ q x = p.val.2) :
    (∃ o : X → R, (∀ x, K (o x) x) ∧ PreservesFields K q o) ↔
    ∀ u : Finset (RealizedPair K q), u.card ≤ (u.biUnion witnesses).card := by
  rw [selector_iff_representatives K q cover,
    Finset.all_card_le_biUnion_card_iff_existsInjective' witnesses]
  simp only [mem_iff]
end Cascade.Answer.Field.LabelSelection
