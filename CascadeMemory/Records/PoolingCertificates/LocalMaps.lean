import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# Joint records of an image

A map `f` sends each case of a family to a case with other bays.  If each bay of the image reads at most `r` bays of the
case, the order-`e * r` record of a family determines the order-`e` record of its image (`Same.image`); for `k` rounds
of such a map order `e * r ^ k` is enough (`Same.iterate`).  The order `e * r` cannot be lowered: `e` bays that each
report whether `r` bays of their own are all `true` tell apart two families with the same record of order `e * r - 1`
(`exists_not_same_image`).
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates

variable {I J V W : Type*}

theorem Covers.image {f : Case I V → Case J W} {N : J → Finset I} {r : ℕ} (hN : ∀ j, (N j).card ≤ r)
    (hf : ∀ j x y, (∀ i ∈ N j, x i = y i) → f x j = f y j) {e : ℕ} {F G : Family I V} (h : Covers (e * r) F G) :
    Covers e (· ∈ f '' {x | F x}) (· ∈ f '' {x | G x}) := by
  classical
  rintro _ ⟨x, hx, rfl⟩ s hs
  obtain ⟨y, hy, hxy⟩ := h x hx (s.biUnion N)
    ((Finset.card_biUnion_le_card_mul s N r fun j _ => hN j).trans (Nat.mul_le_mul_right r hs))
  exact ⟨f y, ⟨y, hy, rfl⟩, fun j hj => hf j x y fun i hi => hxy i (Finset.mem_biUnion.2 ⟨j, hj, hi⟩)⟩

theorem Same.image {f : Case I V → Case J W} {N : J → Finset I} {r : ℕ} (hN : ∀ j, (N j).card ≤ r)
    (hf : ∀ j x y, (∀ i ∈ N j, x i = y i) → f x j = f y j) {e : ℕ} {F G : Family I V} (h : Same (e * r) F G) :
    Same e (· ∈ f '' {x | F x}) (· ∈ f '' {x | G x}) :=
  ⟨h.1.image hN hf, h.2.image hN hf⟩

theorem Same.iterate {f : Case I V → Case I V} {N : I → Finset I} {r : ℕ} (hN : ∀ j, (N j).card ≤ r)
    (hf : ∀ j x y, (∀ i ∈ N j, x i = y i) → f x j = f y j) {k e : ℕ} {F G : Family I V}
    (h : Same (e * r ^ k) F G) : Same e (· ∈ f^[k] '' {x | F x}) (· ∈ f^[k] '' {x | G x}) := by
  induction k generalizing F G with
  | zero => simpa using h
  | succ k ih =>
    have := ih (Same.image hN hf (by rwa [pow_succ, ← mul_assoc] at h))
    simpa only [Set.ofPred_mem_eq, ← Set.image_comp, ← Function.iterate_succ] using this

theorem exists_not_same_image {e r : ℕ} (he : 0 < e) (hr : 0 < r) :
    ∃ (f : Case (Fin e × Fin r) Bool → Case (Fin e) Bool) (F G : Family (Fin e × Fin r) Bool),
      (∀ j x y, (∀ i, x (j, i) = y (j, i)) → f x j = f y j) ∧ Same (e * r - 1) F G ∧
        ¬ Same e (· ∈ f '' {x | F x}) (· ∈ f '' {x | G x}) := by
  classical
  refine ⟨fun x j => decide (∀ i, x (j, i) = true), fun _ => True, fun x => ¬ ∀ i, x i = true,
    fun j x y h => by simp [h], ⟨fun x _ s hs => ?_, fun x _ s _ => ⟨x, trivial, fun _ _ => rfl⟩⟩, fun ⟨h, _⟩ => ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p, p ∉ s := by
      by_contra! h
      have := Finset.card_univ (α := Fin e × Fin r) ▸ congrArg Finset.card (Finset.eq_univ_iff_forall.2 h)
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      have := Nat.mul_pos he hr
      omega
    exact ⟨Function.update x p false, fun h => by simpa using h p, fun i hi =>
      (Function.update_of_ne (fun h => hp (by rwa [← h])) _ _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := h _ ⟨fun _ => true, trivial, rfl⟩ Finset.univ (by simp)
    exact hx fun ⟨j, i⟩ => by
      have : ∀ i, x (j, i) = true := by simpa using (hy j (Finset.mem_univ _)).symm
      exact this i

end Cascade.Records.PoolingCertificates
