import Cascade.Excursion
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.ENat.Lattice

/-!
# One algebra of paths for weight, cost and connection

Passages take values in a complete lattice with an addition: along a path values are added, across paths
they are joined.  Where addition distributes over joins the value obeys the usual recursion (`value_eq`), and maps that
keep sums and joins carry values to values (`map_value`).  Sets of weights that may vary with the
configuration `ω` are one such algebra.  There the value from `a` to `c` is the set of weights of walks at `ω`
(`mem_value_iff`), so `a` and `c` are connected when it is nonempty.  The least cost of a walk is again a path value, in
`ℕ∞` ordered downwards, where joins are infima and an unconnected pair costs `⊤` (`least_cost`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.PathValues

open scoped Pointwise

variable {V Q Q' : Type} [AddMonoid Q] [CompleteLattice Q] [AddMonoid Q'] [CompleteLattice Q']

/-- The sum of the passages from `a` through the listed vertices. -/
def along (A : V → V → Q) : V → List V → Q
  | _, [] => 0
  | a, m :: l => A a m + along A m l

/-- The join of the sums along all paths from `a` to `c`. -/
def value (A : V → V → Q) (a c : V) : Q := ⨆ l : {l : List V // l.getLastD a = c}, along A a l

theorem map_value (f : Q →+ Q') (hf : ∀ s, f (sSup s) = sSup (f '' s)) (A : V → V → Q) (a c : V) :
    f (value A a c) = value (fun x y => f (A x y)) a c := by
  have h : ∀ l a, f (along A a l) = along (fun x y => f (A x y)) a l := by
    intro l
    induction l with
    | nil => exact fun _ => map_zero f
    | cons m l ih => exact fun a => by simp only [along, map_add, ih]
  rw [value, iSup, hf, ← Set.range_comp]
  exact congrArg sSup (congrArg Set.range (funext fun l => h l a))

theorem value_eq [IsAddQuantale Q] (A : V → V → Q) (a c : V) :
    value A a c = (⨆ _ : a = c, 0) ⊔ ⨆ m, A a m + value A m c := by
  simp only [value, AddQuantale.add_iSup_distrib]
  apply le_antisymm
  · refine iSup_le fun ⟨l, hl⟩ => ?_
    cases l with
    | nil => exact le_sup_of_le_left (le_iSup_of_le hl le_rfl)
    | cons m l =>
      exact le_sup_of_le_right (le_iSup_of_le m (le_iSup_of_le ⟨l, (List.getLastD_cons ..).symm.trans hl⟩ le_rfl))
  · refine sup_le (iSup_le fun h => le_iSup_of_le ⟨[], h⟩ le_rfl) (iSup_le fun m => iSup_le fun l => ?_)
    exact le_iSup_of_le ⟨m :: l, (List.getLastD_cons ..).trans l.2⟩ le_rfl

instance {Ω M : Type} [AddMonoid M] : IsAddQuantale (Ω → Set M) where
  add_sSup_distrib x s := by
    ext ω k
    simp only [Pi.add_apply, Set.mem_add, sSup_apply, iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
    aesop
  sSup_add_distrib s y := by
    ext ω k
    simp only [Pi.add_apply, Set.mem_add, sSup_apply, iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
    aesop

/-- The weights of the passages at each configuration, as values. -/
def weights {Ω : Type} (F : Ω → ℕ → V → V → Prop) : V → V → Ω → Set ℕ :=
  fun x y ω => {j | F ω j x y}

theorem mem_value_iff {Ω : Type} (F : Ω → ℕ → V → V → Prop) (a c : V) (ω : Ω) (k : ℕ) :
    k ∈ value (weights F) a c ω ↔ WSteps (F ω) k a c := by
  have h : ∀ l a k, k ∈ along (weights F) a l ω → WSteps (F ω) k a (l.getLastD a) := by
    intro l
    induction l with
    | nil => intro a k h; obtain rfl : k = 0 := h; exact .nil a
    | cons m l ih =>
      rintro a k ⟨i, hi, j, hj, rfl⟩
      rw [List.getLastD_cons]
      exact .cons hi (ih m j hj)
  simp only [value, iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨l, rfl⟩, hl⟩; exact h l a k hl
  · intro w
    induction w with
    | nil a => exact ⟨⟨[], rfl⟩, rfl⟩
    | @cons j k a m b e _ ih =>
      obtain ⟨⟨l, hl⟩, h⟩ := ih
      exact ⟨⟨m :: l, (List.getLastD_cons ..).trans hl⟩, j, e, k, h, rfl⟩

theorem least_cost (F : ℕ → V → V → Prop) (a c : V) :
    OrderDual.toDual (⨅ k ∈ {k | WSteps F k a c}, (k : ℕ∞)) =
      value (fun x y => OrderDual.toDual (⨅ j ∈ {j | F j x y}, (j : ℕ∞))) a c := by
  let f : (Unit → Set ℕ) →+ ℕ∞ᵒᵈ :=
    { toFun S := OrderDual.toDual (⨅ k ∈ S (), (k : ℕ∞))
      map_zero' := by simp
      map_add' S T := by
        refine congrArg OrderDual.toDual (le_antisymm ?_ (le_iInf₂ ?_))
        · change _ ≤ (⨅ i ∈ S (), (i : ℕ∞)) + ⨅ j ∈ T (), (j : ℕ∞)
          simp only [ENat.iInf_add]
          refine le_iInf₂ fun i hi => ?_
          simp only [ENat.add_iInf]
          exact le_iInf₂ fun j hj => (iInf₂_le _ (Set.add_mem_add hi hj)).trans (Nat.cast_add i j).le
        · rintro _ ⟨i, hi, j, hj, rfl⟩
          exact (add_le_add (iInf₂_le i hi) (iInf₂_le j hj)).trans (Nat.cast_add i j).ge }
  have h := map_value f (fun s => ?_) (weights fun _ => F) a c
  · have e : value (weights fun _ : Unit => F) a c () = {k | WSteps F k a c} :=
      Set.ext (mem_value_iff _ a c ())
    rw [← e]; exact h
  · rw [sSup_image]
    have hf (S b) : f S ≤ b ↔ ∀ k ∈ S (), b.ofDual ≤ (k : ℕ∞) := le_iInf₂_iff (a := b.ofDual)
    refine eq_of_forall_ge_iff fun b => ?_
    simp only [iSup₂_le_iff, hf]
    simp only [sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
    aesop

end Cascade.Excursion.PathValues
