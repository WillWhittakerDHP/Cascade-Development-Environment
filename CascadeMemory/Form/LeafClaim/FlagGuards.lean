import CascadeMemory.Form.LeafClaim.FlagExactness

/-!
# What the guard of the flag translation excludes

Dropping either half of the guard on same-site atoms can make the compiled procedure report a determined yes over an
empty source family (`open_parts`, `whole_source`): the premise's test is satisfiable, its test with the negated
question is not, and no situation satisfies the premise.  The guard is not necessary for equal satisfiability
(`guard_not_necessary`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.FlagTranslation.Guards
open _root_.Form _root_.Form.Pres CodedFragment PortionFormulas

/-- The tests of the premise `φ` with the question `tt` and with its negation say "determined yes", though no
situation satisfies `φ`. -/
def FalseYes (P : Pres) (φ : SF) : Prop :=
  P.sat (test P (.and φ .tt) (.and φ .tt)) = true ∧ P.sat (test P (.and φ .tt) (.and φ (.not .tt))) = false ∧
    ¬ ∃ G w, P.Completes G ∧ φ.holds P G w

theorem sat_of_eval {P : Pres} (hs : P.struct = true) {G : Comp} (hG : P.completesB G = true) {f : ℕ → ℕ → Bool}
    {φ : Lf} (h : φ.eval (atomB P G f) = true) : P.sat φ = true := by
  have hG := (P.completesB_iff G).1 hG
  exact (P.sat_iff hs φ).2 ⟨G, _, hG, (holds_iff_atomB hG φ).2 h⟩

theorem falseYes {P : Pres} (hs : P.struct = true) {φ : SF} (h : P.sat (test P (.and φ .tt) (.and φ .tt)) = true)
    (hn : ¬ ∃ G w, P.Completes G ∧ φ.holds P G w) : FalseYes P φ := by
  refine ⟨h, Bool.eq_false_iff.2 fun h => ?_, hn⟩
  obtain ⟨G, v, -, h, -⟩ := (P.sat_iff hs _).1 h
  exact h.2 trivial

/-- The open holder `2` has the declared part `3`, and connections from `1` cross the boundary of `2` only into `3`. -/
def P₁ : Pres := ⟨[1, 2, 3], [(3, 2)], [2], [2], [], [], [(1, 3)], []⟩
def φ₁ : SF := .and (.same [0] 1 2) (.not (.same [0] 1 3))

theorem open_parts : P₁.wellDeclared = true ∧ (∃ G, P₁.Completes G) ∧ FalseYes P₁ φ₁ ∧
    (φ₁.sames.all fun t => P₁.isPoint t.2.1) = true ∧ frag0 P₁ φ₁ = false := by
  have hG : P₁.completesB ⟨[1, 3], some, [(1, 3)]⟩ = true := by decide
  refine ⟨by decide, ⟨_, (P₁.completesB_iff _).1 hG⟩, falseYes (by decide)
    (sat_of_eval (by decide) hG (f := fun a x => x == 2 && a ≤ 1) (by decide)) ?_, by decide, by decide⟩
  rintro ⟨G, w, hG, ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', h2⟩, hw⟩, hn⟩
  have hl := hG.edges f hf
  have ho1 := P₁.mem_refs_of_isHolder (hG.own _ hl.1 o ho).1
  have ho2 := P₁.mem_refs_of_isHolder (hG.own _ hl.2 o' ho').1
  have hlic := hG.lic f hf
  rw [ho, ho'] at hlic
  have : ∀ o ∈ P₁.refs, ∀ o' ∈ P₁.refs, 1 ∈ P₁.ups o → 2 ∈ P₁.ups o' → P₁.lic (some o) (some o') = true →
      3 ∈ P₁.ups o' := by decide
  exact hn ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', this o ho1 o' ho2 h1 h2 hlic⟩, hw⟩

/-- The source `1` is a closed whole with the parts `2` and `3`; the target `4` is open. -/
def P₂ : Pres := ⟨[1, 2, 3, 4], [(2, 1), (3, 1)], [4], [], [], [], [], []⟩
def φ₂ : SF := .and (.same [0] 1 4) (.and (.not (.same [0] 2 4)) (.not (.same [0] 3 4)))

theorem whole_source : P₂.wellDeclared = true ∧ (∃ G, P₂.Completes G) ∧ FalseYes P₂ φ₂ ∧
    (φ₂.sames.all fun t => (opensBelow P₂ t.2.2).all fun h => !P₂.hasChild h) = true ∧ frag0 P₂ φ₂ = false := by
  have hG : P₂.completesB ⟨[2, 3, 5], fun a => if a = 5 then some 4 else some a, [(2, 5)]⟩ = true := by decide
  refine ⟨by decide, ⟨_, (P₂.completesB_iff _).1 hG⟩, falseYes (by decide)
    (sat_of_eval (by decide) hG (f := fun a x => x == 4 && a ≤ 1) (by decide)) ?_, by decide, by decide⟩
  rintro ⟨G, w, hG, ⟨f, hf, ⟨o, ho, h1⟩, h2⟩, hn, hn'⟩
  have hh := (hG.own _ (hG.edges f hf).1 o ho).1
  have : ∀ o ∈ P₂.refs, P₂.isHolder o = true → 1 ∈ P₂.ups o → 2 ∈ P₂.ups o ∨ 3 ∈ P₂.ups o := by decide
  rcases this o (P₂.mem_refs_of_isHolder hh) hh h1 with h | h
  · exact hn ⟨f, hf, ⟨o, ho, h⟩, h2⟩
  · exact hn' ⟨f, hf, ⟨o, ho, h⟩, h2⟩

theorem guard_not_necessary : frag0 P₂ (.same [0] 1 4) = false ∧
    P₂.sat (test P₂ (.same [0] 1 4) (.same [0] 1 4)) = true ∧
    ∃ G w, P₂.Completes G ∧ SF.holds P₂ G w (.same [0] 1 4) := by
  have hG : P₂.completesB ⟨[2, 3, 5], fun a => if a = 5 then some 4 else some a, [(2, 5)]⟩ = true := by decide
  refine ⟨by decide, sat_of_eval (by decide) hG (f := fun a x => x == 4 && a ≤ 1) (by decide), _, fun _ _ => true,
    (P₂.completesB_iff _).1 hG, (2, 5), by simp, ?_, ?_, fun _ _ => rfl⟩ <;> rw [← denB_iff] <;> decide

end Cascade.Form.LeafClaim.FlagTranslation.Guards
