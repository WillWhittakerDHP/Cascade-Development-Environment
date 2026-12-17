import Mathlib.Combinatorics.Hall.Finite

/-! For one prescribed question, when can a policy-compatible label be selected at
each case without losing any of the answer values possible under any label? -/
namespace PreparationRecovery

variable {X R A : Type*}

/-- The label-answer pairs actually realized on a given case family (the type X). -/
def RealizedPair (K : R → X → Prop) (q : X → A) :=
  {p : R × A // ∃ x, K p.1 x ∧ q x = p.2}

/-- Every value possible with a label occurs at a case assigned that label. -/
def PreservesFields (K : R → X → Prop) (q : X → A) (o : X → R) : Prop :=
  ∀ r x, K r x → ∃ y, o y = r ∧ q y = q x

/-- A label may overlap many others. Preserving one question's fields requires one
distinct representative per realized label-answer pair, besides coverage. -/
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

/-- A fixed selector preserving even one question's fields after *every* later
restriction must already implement the whole original report relation on cases. -/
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

/-- When the possible witnesses are supplied as finite lists without repetition,
Hall's inequalities decide whether preserving the reported fields is possible. -/
theorem selector_iff_hall (K : R → X → Prop) (q : X → A)
    (cover : ∀ x, ∃ r, K r x) [Finite (RealizedPair K q)] [DecidableEq X]
    (witnesses : RealizedPair K q → Finset X)
    (mem_iff : ∀ p x, x ∈ witnesses p ↔ K p.val.1 x ∧ q x = p.val.2) :
    (∃ o : X → R, (∀ x, K (o x) x) ∧ PreservesFields K q o) ↔
    ∀ u : Finset (RealizedPair K q), u.card ≤ (u.biUnion witnesses).card := by
  rw [selector_iff_representatives K q cover,
    Finset.all_card_le_biUnion_card_iff_existsInjective' witnesses]
  simp only [mem_iff]
end PreparationRecovery
