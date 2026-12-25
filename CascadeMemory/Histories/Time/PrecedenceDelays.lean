import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Delays between occurrences known only by precedence

`r x y` says that `x` is before `y`.  A dating `σ` respects `r` if it gives `x` an earlier date than `y` whenever
`r x y` (`Respects`).

* Countably many occurrences have a dating in a dense linear order with more than one element that respects `r`
  exactly when no chain of `r` returns to its start (`exists_respects_iff`).
* Suppose that some dating in an ordered field respects `r`.  If a chain of `r` leads from `a` to `b`, the delays
  `σ b - σ a` are all the positive numbers (`delays_eq_Ioi`).  If no chain relates two occurrences, every delay between
  them is possible (`delays_eq_univ`).  So precedence fixes the sign of a delay or nothing of it.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Relation Set

variable {E K : Type*} {r : E → E → Prop} {a b : E}

/-- The dating gives the earlier of two related occurrences the earlier date. -/
def Respects [LT K] (r : E → E → Prop) (σ : E → K) : Prop := ∀ x y, r x y → σ x < σ y

theorem Respects.transGen [Preorder K] {σ : E → K} (h : Respects r σ) (hab : TransGen r a b) : σ a < σ b := by
  induction hab with
  | single h' => exact h _ _ h'
  | tail _ h' ih => exact ih.trans (h _ _ h')

theorem exists_respects_iff [Countable E] [LinearOrder K] [DenselyOrdered K] [Nontrivial K] :
    (∃ σ : E → K, Respects r σ) ↔ ∀ x, ¬ TransGen r x x := by
  refine ⟨fun ⟨σ, h⟩ x hx => (h.transGen hx).false, fun h => ?_⟩
  let _ : PartialOrder E :=
    { le := ReflTransGen r
      le_refl := fun _ => .refl
      le_trans := fun _ _ _ => .trans
      le_antisymm := fun x y h1 h2 => by
        rcases reflTransGen_iff_eq_or_transGen.1 h1 with e | h1
        · exact e.symm
        · exact (h x (h1.trans_left h2)).elim }
  have : Countable (LinearExtension E) := ‹Countable E›
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense (α := LinearExtension E) (β := K)
  refine ⟨fun x => f (toLinearExtension x), fun x y hxy => f.strictMono (lt_of_le_of_ne ?_ ?_)⟩
  · exact toLinearExtension.monotone (ReflTransGen.single hxy)
  · rintro (e : x = y)
    exact h x (.single (e ▸ hxy))

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem delays_eq_Ioi (hr : ∃ σ : E → K, Respects r σ) (h : TransGen r a b) :
    {δ | ∃ σ : E → K, Respects r σ ∧ σ b - σ a = δ} = Ioi 0 := by
  ext δ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact sub_pos.2 (hσ.transGen h)
  · intro (hδ : 0 < δ)
    obtain ⟨σ, hσ⟩ := hr
    have h0 := sub_pos.2 (hσ.transGen h)
    refine ⟨fun x => δ / (σ b - σ a) * σ x, fun x y hxy => mul_lt_mul_of_pos_left (hσ x y hxy) (div_pos hδ h0), ?_⟩
    rw [← mul_sub, div_mul_cancel₀ _ h0.ne']

private theorem exists_shift {σ : E → K} (hσ : Respects r σ) (hab : ¬ ReflTransGen r a b) {c : K} (hc : 0 ≤ c) :
    ∃ τ : E → K, Respects r τ ∧ τ a - τ b = σ a - σ b + c := by
  classical
  refine ⟨fun x => if ReflTransGen r a x then σ x + c else σ x, fun x y hxy => ?_, ?_⟩
  · have := hσ x y hxy
    dsimp only
    split_ifs with h1 h2 h2
    · linarith
    · exact (h2 (h1.tail hxy)).elim
    · linarith
    · exact this
  · simp only [ReflTransGen.refl, if_true, hab, if_false]
    exact add_sub_right_comm ..

theorem delays_eq_univ (hr : ∃ σ : E → K, Respects r σ) (hab : ¬ ReflTransGen r a b) (hba : ¬ ReflTransGen r b a) :
    {δ | ∃ σ : E → K, Respects r σ ∧ σ b - σ a = δ} = univ := by
  refine eq_univ_of_forall fun δ => ?_
  obtain ⟨σ, hσ⟩ := hr
  rcases le_total (σ b - σ a) δ with h | h
  · obtain ⟨τ, h1, h2⟩ := exists_shift hσ hba (sub_nonneg.2 h)
    exact ⟨τ, h1, by linarith⟩
  · obtain ⟨τ, h1, h2⟩ := exists_shift hσ hab (sub_nonneg.2 h)
    exact ⟨τ, h1, by linarith⟩

end Cascade.Histories.Time
