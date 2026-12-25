import CascadeMemory.Form.Splits.Hull.ProductHull
import CascadeMemory.Form.Splits.RelativeSplits
import CascadeMemory.DutyAssignment.Contribution.ButFor

/-!
# One gate at the root when the admitted family splits

A relative splitting of `Cᶜ` is a presentation of `C` as a disjunction of group-local conditions
(`relSplits_compl_iff_disj`).  Suppose every coordinate has an admitted verdict-changing flip
(`Equipped`).  If `C` is a conjunction along `r` and a disjunction along `s`, and the admitted family
splits along `r`, then one of the two partitions is the one-group partition (`eq_top_of_and_or`).  The full
family splits along every partition, so a total criterion with every coordinate essential never has both a proper
conjunction and a proper disjunction at the root, for any number of coordinates and any value types.  An
exclusive-or presentation is excluded in the same way (`rel_of_and_xor`).  A product structure of the
admitted family along another cut does not suffice (`OtherCut.both_gates`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

open Cascade.DutyAssignment.Contribution (Equipped)

variable {ι : Type} {X : ι → Type}

theorem relSplits_compl_iff_disj {κ : Type} (blk : ι → κ) (Γ C : Set (∀ i, X i)) :
    RelSplits blk Γ Cᶜ ↔
      ∃ P : κ → (∀ i, X i) → Prop, (∀ k, Local blk k (P k)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∃ k, P k x := by
  constructor <;> rintro ⟨P, hl, h⟩ <;>
    refine ⟨fun k x => ¬ P k x, fun k x y e => not_congr (hl k x y e), fun x hx => ?_⟩
  · rw [← not_forall, ← h x hx, Set.mem_compl_iff, not_not]
  · rw [Set.mem_compl_iff, h x hx, not_exists]

theorem equipped_compl {Γ C : Set (∀ i, X i)} {i : ι} (h : Equipped Γ C i) : Equipped Γ Cᶜ i :=
  let ⟨x, hΓ, hx, y, hy, hxy, hyC⟩ := h
  ⟨y, hy, hyC, x, hΓ, fun j hj => (hxy j hj).symm, not_not.2 hx⟩

theorem mem_of_agree {κ : Type} {blk : ι → κ} {C : Set (∀ i, X i)} (h : Splits blk C) {x : ∀ i, X i}
    (hx : ∀ k, ∃ z ∈ C, Agree blk k x z) : x ∈ C :=
  ProductHull.hull_min blk h subset_rfl hx

theorem exists_square {r : Setoid ι} {Γ C : Set (∀ i, X i)} (hΓ : SplitsS r Γ)
    (hA : RelSplits (Quotient.mk r) Γ C) {i j : ι} (hi : Equipped Γ C i) (hj : Equipped Γ C j)
    (hij : ¬ r i j) :
    ∃ z ∈ Γ ∩ C, ∃ u ∈ Γ \ C, ∃ v ∈ Γ \ C, ∃ w ∈ Γ \ C, (∀ l, l ≠ i → u l = z l) ∧
      (∀ l, l ≠ j → v l = z l) ∧ (∀ l, l ≠ j → w l = u l) ∧ ∀ l, l ≠ i → w l = v l := by
  classical
  have hD := (relSplits_iff_of_splits _ hΓ C).1 hA
  obtain ⟨y, hy, hyC, n, hn, hyn, hnC⟩ := hi
  obtain ⟨y', hy', hy'C, n', hn', hyn', hn'C⟩ := hj
  have hne : Quotient.mk r j ≠ Quotient.mk r i := fun e => hij (Quotient.exact e.symm)
  let m (a b : ∀ l, X l) : ∀ l, X l := fun l => if Quotient.mk r l = Quotient.mk r i then a l else b l
  have hm (a b : ∀ l, X l) (S : Set (∀ l, X l)) (hS : SplitsS r S) (ha : a ∈ S) (hb : b ∈ S) :
      m a b ∈ S := mem_of_agree hS fun k => by
    by_cases hk : k = Quotient.mk r i
    · exact ⟨a, ha, fun l hl => if_pos (hl.trans hk)⟩
    · exact ⟨b, hb, fun l hl => if_neg (by rwa [hl])⟩
  have e1 (t : ∀ l, X l) : m (m n t) y = n := funext fun l => by
    by_cases h : Quotient.mk r l = Quotient.mk r i
    · simp [m, h]
    · simpa [m, h] using hyn l (fun e => h (e ▸ rfl))
  have e2 : m y' (m y n') = n' := funext fun l => by
    by_cases h : Quotient.mk r l = Quotient.mk r i
    · simpa [m, h] using hyn' l (fun e => hne (e ▸ h))
    · simp [m, h]
  refine ⟨m y y', ⟨hm _ _ _ hΓ hy hy', (hm _ _ _ hD ⟨hyC, hy⟩ ⟨hy'C, hy'⟩).1⟩,
    m n y', ⟨hm _ _ _ hΓ hn hy', fun h => hnC ?_⟩, m y n', ⟨hm _ _ _ hΓ hy hn', fun h => hn'C ?_⟩,
    m n n', ⟨hm _ _ _ hΓ hn hn', fun h => hnC ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact e1 y' ▸ (hm _ _ _ hD ⟨h, hm _ _ _ hΓ hn hy'⟩ ⟨hyC, hy⟩).1
  · exact e2 ▸ (hm _ _ _ hD ⟨hy'C, hy'⟩ ⟨h, hm _ _ _ hΓ hy hn'⟩).1
  · exact e1 n' ▸ (hm _ _ _ hD ⟨h, hm _ _ _ hΓ hn hn'⟩ ⟨hyC, hy⟩).1
  all_goals intro l hl; simp only [m]; split_ifs <;> try rfl
  · exact (hyn l hl).symm
  · exact (hyn' l hl).symm
  · exact (hyn' l hl).symm
  · exact (hyn l hl).symm

theorem rel_of_and_or {r s : Setoid ι} {Γ C : Set (∀ i, X i)} (hΓ : SplitsS r Γ)
    (hA : RelSplits (Quotient.mk r) Γ C) (hO : RelSplits (Quotient.mk s) Γ Cᶜ) {i j : ι}
    (hi : Equipped Γ C i) (hj : Equipped Γ C j) : r i j ∨ s i j := by
  by_contra! h
  obtain ⟨z, hz, u, hu, v, hv, -, -, hzu, hzv, -⟩ := exists_square hΓ hA hi hj h.1
  refine (ProductHull.relSplits_iff_hull _ Γ Cᶜ).1 hO z hz.1 (fun k => ?_) hz.2
  by_cases hk : k = Quotient.mk s i
  · exact ⟨v, ⟨hv.2, hv.1⟩, fun l hl => (hzv l fun e => h.2 (Quotient.exact (by rw [← hk, ← hl, e]))).symm⟩
  · exact ⟨u, ⟨hu.2, hu.1⟩, fun l hl => (hzu l fun e => hk (by rw [← hl, e])).symm⟩

theorem eq_top_or_eq_top {r s : Setoid ι} (key : ∀ i j, r i j ∨ s i j) : r = ⊤ ∨ s = ⊤ := by
  by_contra! h
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ r a b := by
    by_contra! h'; exact h.1 (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => h' a b⟩)
  have hs (x : ι) : s x a := (key x a).elim (fun hx => s.trans
    ((key x b).resolve_left fun hb => hab (r.trans (r.symm hx) hb))
    (s.symm ((key a b).resolve_left hab))) id
  exact h.2 (Setoid.ext fun x y => ⟨fun _ => trivial, fun _ => s.trans (hs x) (s.symm (hs y))⟩)

theorem eq_top_of_and_or {r s : Setoid ι} {Γ C : Set (∀ i, X i)} (hΓ : SplitsS r Γ)
    (hA : RelSplits (Quotient.mk r) Γ C) (hO : RelSplits (Quotient.mk s) Γ Cᶜ)
    (hf : ∀ i, Equipped Γ C i) : r = ⊤ ∨ s = ⊤ :=
  eq_top_or_eq_top fun i j => rel_of_and_or hΓ hA hO (hf i) (hf j)

theorem rel_of_and_xor {r : Setoid ι} {Γ C : Set (∀ i, X i)} (hΓ : SplitsS r Γ)
    (hA : RelSplits (Quotient.mk r) Γ C) {i j : ι} (hi : Equipped Γ C i) (hj : Equipped Γ C j)
    {P Q : (∀ i, X i) → Prop} (hP : ∀ x y, (∀ l, l ≠ j → x l = y l) → (P x ↔ P y))
    (hQ : ∀ x y, (∀ l, l ≠ i → x l = y l) → (Q x ↔ Q y)) (hC : ∀ x ∈ Γ, x ∈ C ↔ ¬ (P x ↔ Q x)) :
    r i j := by
  by_contra h
  obtain ⟨z, hz, u, hu, v, hv, w, hw, hzu, hzv, hwu, hwv⟩ := exists_square hΓ hA hi hj h
  have h1 := (hC z hz.1).1 hz.2
  have h2 := mt (hC u hu.1).2 hu.2
  have h3 := mt (hC v hv.1).2 hv.2
  have h4 := mt (hC w hw.1).2 hw.2
  rw [hQ u z hzu] at h2; rw [hP v z hzv] at h3; rw [hP w u hwu, hQ w v hwv] at h4
  tauto

/-! A family that is a product along `{0} | {1,2}` only, with a conjunction along `{1} | {0,2}` and a
disjunction along `{2} | {0,1}`. -/
namespace Examples.OtherCut

open RelativeSplit

def Γ : Set (Bool × Bool × Bool) := {x | ¬ (x.2.1 = true ∧ x.2.2 = true)}

def T (x : Bool × Bool × Bool) : Bool := !x.2.1 && (!x.1 || x.2.2)

theorem both_gates : Assembly.Rect Γ ∧ AndSplit2 Γ T ∧ OrSplit3 Γ T ∧
    Flip1 Γ T ∧ Flip2 Γ T ∧ Flip3 Γ T := by
  refine ⟨fun _ _ _ h => h, ⟨(! ·), (! · || ·), fun _ _ => rfl⟩,
    ⟨id, fun a b => !a && !b, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ h; revert h; cases a <;> cases b <;> cases c <;> simp [Γ, T]
  · exact ⟨false, true, false, false, by simp [Γ], by simp [Γ], by decide⟩
  · exact ⟨false, false, true, false, by simp [Γ], by simp [Γ], by decide⟩
  · exact ⟨true, false, false, true, by simp [Γ], by simp [Γ], by decide⟩

end Examples.OtherCut

end Cascade.Form.Splits.Closure
