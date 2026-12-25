import CascadeMemory.Settling.Obstructions.AnchoredAdversaries
import CascadeMemory.Settling.Obstructions.BlockSensitivity

/-!
# Anchored adversaries are certificate complexity

An adversary system with `Γ` at level `n` all of whose parts contain the case `x` exists exactly when `x ∈ Γ` and every
agreement cell of `x` in `Γ` on at most `n` accessible tests is unwarranted (`exists_anchored_adversary_iff`), that is,
when no strategy within `n` readings succeeds on `x` (`exists_anchored_iff_not_settlesAt`).  So some case anchors one
exactly when `Γ` is not pointwise settleable (`pointSettleable_iff_no_anchored`).  Nor does any strategy within `n`
readings succeed on the case of a block-sensitivity certificate at `n` (`not_settlesAt_of_blockCert`).  So a family in
which each case has a strategy and no strategy serves all, such as the three cases of `Examples.PointVersusUniform`, has
neither an anchored adversary nor a block-sensitivity certificate.

An anchored adversary can exist without a block-sensitivity certificate: the empty set
together with the `(n + 1)`-subsets of `2n + 1` positions, asked "is it empty?" with membership tests, has an anchored
adversary at `n` and no block-sensitivity certificate at any allowance `m ≥ 1` (`Examples.MajorityLayer`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open Choice.Transversal (jointCell)
open Settling Remedies BlockSensitivity
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

section

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X}

theorem exists_anchored_adversary_iff (x : X) :
    (∃ F, Adversary R t A F ∧ Γ ∈ F n ∧ ∀ k, ∀ S ∈ F k, x ∈ S) ↔
      x ∈ Γ ∧ ∀ T : Finset ι, ↑T ⊆ A → T.card ≤ n → ¬ ∃ y, ∀ z ∈ jointCell t ↑T Γ x, R z y := by
  classical
  have h0 : jointCell t ↑(∅ : Finset ι) Γ x = Γ := by ext z; simp [jointCell]
  constructor
  · rintro ⟨F, hF, hΓ, hx⟩
    have key (T : Finset ι) : ↑T ⊆ A → T.card ≤ n → ∃ S ∈ F (n - T.card), S ⊆ jointCell t ↑T Γ x := by
      induction T using Finset.induction_on with
      | empty => exact fun _ _ => ⟨Γ, hΓ, h0.ge⟩
      | insert i T hiT ih =>
        intro hT hc
        rw [Finset.card_insert_of_notMem hiT] at hc ⊢
        obtain ⟨S, hS, hSa⟩ := ih (fun j hj => hT (Finset.mem_insert_of_mem hj)) (by omega)
        rw [show n - T.card = n - (T.card + 1) + 1 by omega] at hS
        obtain ⟨o, ho⟩ := hF.2 _ S hS i (hT (Finset.mem_insert_self i T))
        refine ⟨_, ho, fun z hz => ⟨(hSa hz.1).1, fun j hj => ?_⟩⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hz.2.trans (hx _ _ ho).2.symm
        · exact (hSa hz.1).2 j hj
    refine ⟨hx n Γ hΓ, fun T hT hc ⟨y, hy⟩ => ?_⟩
    obtain ⟨S, hS, hSa⟩ := key T hT hc
    exact hF.1 _ S hS ⟨y, fun z hz => hy z (hSa hz)⟩
  · rintro ⟨hxΓ, hx⟩
    exact ⟨_, anchored_adversary R t A n Γ x hx, ⟨∅, by simp, by simp, h0.symm⟩,
      fun k S ⟨T, _, _, hS⟩ => hS ▸ ⟨hxΓ, fun _ _ => rfl⟩⟩

theorem exists_anchored_iff_not_settlesAt {x : X} (hx : x ∈ Γ) :
    (∃ F, Adversary R t A F ∧ Γ ∈ F n ∧ ∀ k, ∀ S ∈ F k, x ∈ S) ↔
      ¬ ∃ σ : Tree ι O Y, σ.Within A n ∧ settlesAt R t σ Γ x := by
  rw [exists_anchored_adversary_iff, FreeAccess.exists_settlesAt_iff]
  simp [hx, jointCell]

theorem pointSettleable_iff_no_anchored :
    PointSettleable R t A n Γ ↔ ¬ ∃ x F, Adversary R t A F ∧ Γ ∈ F n ∧ ∀ k, ∀ S ∈ F k, x ∈ S :=
  ⟨fun h ⟨x, hF⟩ => have hx := ((exists_anchored_adversary_iff x).1 hF).1
    (exists_anchored_iff_not_settlesAt hx).1 hF (h x hx),
    fun h x hx => not_not.1 fun hn => h ⟨x, (exists_anchored_iff_not_settlesAt hx).2 hn⟩⟩

theorem not_settlesAt_of_blockCert {x : X} {B : Fin (n + 1) → Set ι} {xs : Fin (n + 1) → X}
    (hc : BlockCert R t A n Γ x B xs) : ¬ ∃ σ : Tree ι O Y, σ.Within A n ∧ settlesAt R t σ Γ x := by
  rw [FreeAccess.exists_settlesAt_iff]
  rintro ⟨T, hT, hn, y, hy⟩
  obtain ⟨j, hj⟩ := exists_block_avoiding B hc.disjoint T.toList (by simpa using hn)
  exact hc.separated j y ⟨hy x hc.mem fun _ _ => rfl, hy _ (hc.partner_mem j) fun i hi =>
    hc.agree j i ⟨hT hi, hj i (by simpa using hi)⟩⟩

/-- Three cases that one reading does not settle, without a block certificate and without an anchored adversary. -/
example : ¬ Settleable Examples.PointVersusUniform.R Examples.PointVersusUniform.t Set.univ 1 Set.univ ∧
    (¬ ∃ x B xs, BlockCert Examples.PointVersusUniform.R Examples.PointVersusUniform.t Set.univ 1 Set.univ x B xs) ∧
    ¬ ∃ x F, Adversary Examples.PointVersusUniform.R Examples.PointVersusUniform.t Set.univ F ∧
      Set.univ ∈ F 1 ∧ ∀ k, ∀ S ∈ F k, x ∈ S :=
  ⟨Examples.PointVersusUniform.not_uniform,
    fun ⟨x, _, _, h⟩ => not_settlesAt_of_blockCert h (Examples.PointVersusUniform.point x trivial),
    pointSettleable_iff_no_anchored.1 Examples.PointVersusUniform.point⟩

end

namespace Examples.MajorityLayer

/-- Membership tests on subsets of `2n + 1` positions. -/
def t (n : ℕ) (i : Fin (2 * n + 1)) (x : Finset (Fin (2 * n + 1))) : Bool := decide (i ∈ x)

/-- The one acceptable response says whether the case is the empty set. -/
def R {n : ℕ} (x : Finset (Fin (2 * n + 1))) (b : Bool) : Prop := b = decide (x = ∅)

/-- The empty set and the subsets of `n + 1` positions. -/
def G (n : ℕ) : Set (Finset (Fin (2 * n + 1))) := {x | x = ∅ ∨ x.card = n + 1}

theorem anchored (n : ℕ) (T : Finset (Fin (2 * n + 1))) (hT : T.card ≤ n) :
    ¬ ∃ y, ∀ z ∈ jointCell (t n) ↑T (G n) ∅, R z y := by
  rintro ⟨y, hy⟩
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (s := Tᶜ) (n := n + 1)
    (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have h1 := hy ∅ ⟨.inl rfl, fun _ _ => rfl⟩
  have h2 := hy s ⟨.inr hc, fun i hi => by simpa [t] using fun h => Finset.mem_compl.1 (hs h) hi⟩
  have : s ≠ ∅ := fun e => by simp [e] at hc
  simp_all [R]

theorem no_blockCert (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : Finset (Fin (2 * n + 1)))
    (B : Fin (m + 1) → Set (Fin (2 * n + 1)))
    (xs : Fin (m + 1) → Finset (Fin (2 * n + 1))) : ¬ BlockCert R (t n) Set.univ m (G n) x B xs := by
  intro hc
  have hd := hc.disjoint (show (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨1, by omega⟩ by simp)
  have hsep (j) : x = ∅ ↔ xs j ≠ ∅ := by
    have := hc.separated j (decide (x = ∅)); simp only [R, true_and] at this; by_cases x = ∅ <;> simp_all
  have hag (j) (i) (hi : i ∉ B j) : i ∈ xs j ↔ i ∈ x := by simpa [t] using hc.agree j i ⟨trivial, hi⟩
  by_cases hx : x = ∅
  · have hsub (j) : ↑(xs j) ⊆ B j := fun i hi => by_contra fun h => by simpa [hx] using (hag j i h).1 hi
    have hcard (j) : (xs j).card = n + 1 := (hc.partner_mem j).resolve_left ((hsep j).1 hx)
    have := Finset.card_union_of_disjoint (Finset.disjoint_coe.1 (hd.mono (hsub _) (hsub _)))
    have := (Finset.card_le_univ (xs ⟨0, by omega⟩ ∪ xs ⟨1, by omega⟩)).trans_eq (Fintype.card_fin _)
    have := hcard ⟨0, by omega⟩; have := hcard ⟨1, by omega⟩
    omega
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hx
    have hB (j) : i ∈ B j := by_contra fun h => by simpa [not_not.1 (mt (hsep j).2 hx)] using (hag j i h).2 hi
    exact Set.disjoint_left.1 hd (hB _) (hB _)

end Examples.MajorityLayer

end Cascade.Settling.Obstructions
