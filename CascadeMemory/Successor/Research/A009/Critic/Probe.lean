import Research.A009.Obstruct

open B050.Remedy (cell)


/-!
# A009 critic-1 probes

1. `Infinite`: an infinite live family where every case is point-settleable with ONE reading,
   no obstruction certificate exists (every nonempty A-inseparable part has a common response),
   and yet nothing is settleable at ANY allowance. So the obstruction certificate is sound but
   not complete, and the point/uniform gap is unbounded.
2. `complete_of_finite_access`: for a finite access set (given by a list), absence of an
   obstruction suffices for settlement within `l.length` readings. So for finite access the
   certificate is exact.
3. `EmptyCases`: boundary behaviour with an empty response type.

(B011 formalizer-3: proof-only repair for build 1.0.1+lean4.36.0 — in `settleable_of_classes`,
`[]` case, `rw [List.length_nil]` inserted before `rw [settleable_zero_iff]`. No statement changed.)
-/

namespace A009.Settle.Critic

open Inquiry.Resolution A009.Settle

/-! ## 1. Infinite family: no obstruction, still never settleable -/

namespace Infinite

def R (x y : ℕ) : Prop := x = y
def t (i x : ℕ) : Bool := decide (x = i)

theorem point : PointSettleable R t Set.univ 1 (Set.univ : Set ℕ) := by
  intro x _
  refine ⟨.ask x (fun _ => .stop x), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro x' ⟨-, h⟩
  simpa [t, R] using h

theorem no_obstruction (Δ : Set ℕ) (hne : Δ.Nonempty) (hsep : Inseparable t Set.univ Δ) :
    Δ ∈ mentionSome R := by
  obtain ⟨d, hd⟩ := hne
  refine ⟨d, fun x hx => ?_⟩
  have := hsep d trivial x hx d hd
  simpa [t, R] using this

theorem not_settles_infinite :
    ∀ (σ : Strat ℕ Bool ℕ) (n : ℕ) (Γ : Set ℕ), σ.Within Set.univ n → Γ.Infinite →
      ¬ settles R t σ Γ
  | .stop y, _, Γ, _, hΓ, hs => by
      obtain ⟨a, ha, b, hb, hab⟩ := hΓ.nontrivial
      exact hab ((hs a ha).trans (hs b hb).symm)
  | .ask _ _, 0, _, hw, _, _ => hw.elim
  | .ask i k, n + 1, Γ, hw, hΓ, hs => by
      refine not_settles_infinite (k false) n (cell t Γ i false) (hw.2 false) ?_ (hs false)
      have : cell t Γ i false = Γ \ {i} := by
        ext x; simp [cell, t]
      rw [this]
      exact hΓ.diff (Set.finite_singleton i)

theorem never (n : ℕ) : ¬ Settleable R t Set.univ n (Set.univ : Set ℕ) := by
  rintro ⟨σ, hw, hs⟩
  exact not_settles_infinite σ n _ hw Set.infinite_univ hs

end Infinite

/-! ## 2. Finite access: the obstruction certificate is complete -/

variable {X Y ι O : Type}

theorem settleable_of_classes (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) [Nonempty Y] :
    ∀ (l : List ι) (Γ : Set X), (∀ i ∈ l, i ∈ A) →
      (∀ x ∈ Γ, {x' | x' ∈ Γ ∧ ∀ i ∈ l, t i x' = t i x} ∈ mentionSome R) →
      Settleable R t A l.length Γ
  | [], Γ, _, h => by
      rw [List.length_nil, settleable_zero_iff]
      by_cases hΓ : Γ.Nonempty
      · obtain ⟨x, hx⟩ := hΓ
        obtain ⟨y, hy⟩ := h x hx
        exact ⟨y, fun x' hx' => hy x' ⟨hx', by simp⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hΓ
        subst hΓ
        exact ⟨Classical.arbitrary Y, fun _ h => h.elim⟩
  | i :: l, Γ, hA, h => by
      rw [List.length_cons, settleable_succ_iff]
      refine Or.inr ⟨i, hA i (by simp), fun o => ?_⟩
      refine settleable_of_classes R t A l _ (fun j hj => hA j (by simp [hj])) ?_
      rintro x ⟨hxΓ, hxo⟩
      obtain ⟨y, hy⟩ := h x hxΓ
      refine ⟨y, ?_⟩
      rintro x' ⟨⟨hx'Γ, hx'o⟩, hx'l⟩
      refine hy x' ⟨hx'Γ, ?_⟩
      intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact hx'o.trans hxo.symm
      · exact hx'l j hj

/-- Completeness of the obstruction certificate for finite access. -/
theorem complete_of_finite_access (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) [Nonempty Y]
    (l : List ι) (hl : ∀ i, i ∈ A ↔ i ∈ l) (Γ : Set X)
    (hno : ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t A Δ → Δ ∈ mentionSome R) :
    Settleable R t A l.length Γ := by
  refine settleable_of_classes R t A l Γ (fun i hi => (hl i).2 hi) ?_
  intro x hx
  refine hno _ (fun x' hx' => hx'.1) ⟨x, hx, fun _ _ => rfl⟩ ?_
  intro i hi a ha b hb
  have hi' := (hl i).1 hi
  exact (ha.2 i hi').trans (hb.2 i hi').symm

/-! ## 3. Boundary: empty response type, empty outcome type -/

namespace EmptyCases

/-- With no responses at all, even the empty inquiry is not settleable at zero readings... -/
theorem empty_Y_zero : ¬ Settleable (fun (_ : Empty) (_ : Empty) => True)
    (fun (_ : Unit) (x : Empty) => (x.elim : Empty)) (Set.univ : Set Unit) 0 (∅ : Set Empty) := by
  rw [settleable_zero_iff]
  rintro ⟨y, -⟩
  exact y.elim

/-- ...but with an empty outcome type it is settleable at one reading: a test with no outcomes
is a vacuous "strategy" with no leaves. This breaks the reading `Settleable n ↔ mentionSome`
monotonicity intuition only at the degenerate boundary (X = O = Y = ∅). -/
theorem empty_Y_one : Settleable (fun (_ : Empty) (_ : Empty) => True)
    (fun (_ : Unit) (x : Empty) => (x.elim : Empty)) (Set.univ : Set Unit) 1 (∅ : Set Empty) :=
  ⟨.ask () (fun o => o.elim), ⟨trivial, fun o => o.elim⟩, fun o => o.elim⟩

end EmptyCases

end A009.Settle.Critic
