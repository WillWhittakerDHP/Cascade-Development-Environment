import CascadeMemory.Settling.Parity.ForcedReadings

/-!
# Parity when a switch reading may be inverted or stuck

The switches are free, and how they are read is one of a set `E` of behaviours, independent of their states.  When each
behaviour inverts the readings of some switches, the criterion for parity on `S` stays as it was if all behaviours in
`E` have the same parity of inversions on `S`, and otherwise no allowance is enough (`settleable_inverted_iff`).  If any
inversions may occur and further tests read them one by one, parity costs two readings for each switch of `S`
(`settleable_calibrated_iff`).  If some behaviour in `E` leaves a switch of `S` stuck at one reading, no allowance is
enough (`not_settleable_of_stuck`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Parity

open BlockSensitivity

variable {κ : Type} [DecidableEq κ] {S : Finset κ} {n : ℕ}

omit [DecidableEq κ] in
theorem par_xor (S : Finset κ) (x e : κ → Bool) : par S (fun i => xor (x i) (e i)) = xor (par S x) (par S e) := by
  have hb : ∀ a b : Bool, ((if xor a b then 1 else 0) + 2 * if a && b then 1 else 0 : ℕ) =
      (if a then 1 else 0) + if b then 1 else 0 := by decide
  have h : psum S (fun i => xor (x i) (e i)) + 2 * ∑ i ∈ S, (if x i && e i then 1 else 0) = psum S x + psum S e := by
    simp only [psum, Finset.mul_sum, ← Finset.sum_add_distrib, hb]
  unfold par
  rcases Nat.mod_two_eq_zero_or_one (psum S x) with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one (psum S e) with he | he <;> simp [hx, he] <;> omega

theorem settleable_inverted_iff {A : Set κ} {E : Set (κ → Bool)} (hE : E.Nonempty) :
    Settleable (fun s => R S s.1) (fun i s => xor (s.1 i) (s.2 i)) A n (Set.univ ×ˢ E) ↔
      (∀ e ∈ E, ∀ e' ∈ E, par S e = par S e') ∧ ↑S ⊆ A ∧ S.card ≤ n := by
  obtain ⟨e₀, he₀⟩ := hE
  have key (h : ∀ e ∈ E, ∀ e' ∈ E, par S e = par S e') :=
    settleable_iff_of_sensitive (R := fun s : (κ → Bool) × (κ → Bool) => R S s.1) (t := fun i s => xor (s.1 i) (s.2 i))
      (A := A) (n := n) (Γ := Set.univ ×ˢ E) (B := S)
      (fun s hs => ⟨par S s.1, fun s' hs' hr => by
        have := par_congr hr
        rwa [par_xor, par_xor, h _ hs'.2 _ hs.2, Bool.xor_left_inj, eq_comm] at this⟩)
      (x := (fun _ => false, e₀)) ⟨trivial, he₀⟩ fun i hi =>
        ⟨(Function.update _ i _, e₀), ⟨trivial, he₀⟩, fun k hk => by simp only [Function.update_of_ne hk],
          not_common_update_not _ hi⟩
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => (key h).2 h'⟩
  have hp : ∀ e ∈ E, ∀ e' ∈ E, par S e = par S e' := fun e he e' he' => by
    by_contra hne
    obtain ⟨σ, -, hs⟩ := h
    -- all switches read `false` in the cases `(e, e)` and `(e', e')`
    obtain ⟨i, -, hi⟩ := exists_mem_branch_ne hs (x := (e, e)) (x' := (e', e')) ⟨trivial, he⟩ ⟨trivial, he'⟩
      fun y ⟨h, h'⟩ => hne (h.symm.trans h')
    simp at hi
  exact ⟨hp, (key hp).1 h⟩

theorem settleable_calibrated_iff {A : Set (κ ⊕ κ)} :
    Settleable (fun s : (κ → Bool) × (κ → Bool) => R S s.1) (fun i s => i.elim (fun i => xor (s.1 i) (s.2 i)) s.2) A n
      Set.univ ↔ ↑(S.disjSum S) ⊆ A ∧ 2 * S.card ≤ n := by
  rw [two_mul, ← Finset.card_disjSum]
  refine settleable_iff_of_sensitive (fun s _ => ⟨par S s.1, fun s' _ hr => ?_⟩)
    (x := (fun _ => false, fun _ => false)) trivial fun i hj => ?_
  · refine par_congr fun i hi => ?_
    have h1 := hr (.inl i) (by simpa using hi)
    have h2 := hr (.inr i) (by simpa using hi)
    simp_all
  · obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := Finset.mem_disjSum.1 hj
    · refine ⟨(Function.update _ i _, fun _ => false), trivial, fun k hk => ?_, not_common_update_not _ hi⟩
      cases k with
      | inl k => simp [Function.update_of_ne (fun e => hk (e ▸ rfl) : k ≠ i)]
      | inr k => rfl
    · refine ⟨(Function.update _ i _, Function.update (fun _ => false) i true), trivial,
          fun k hk => ?_, not_common_update_not _ hi⟩
      cases k with
      | inl k => obtain rfl | h := eq_or_ne k i <;> simp [*]
      | inr k => simp [Function.update_of_ne (fun e => hk (e ▸ rfl) : k ≠ i)]

theorem not_settleable_of_stuck {A : Set κ} {E : Set (κ → Bool → Bool)} {e : κ → Bool → Bool} (he : e ∈ E) {i : κ}
    (hi : i ∈ S) (h : e i false = e i true) :
    ¬ Settleable (fun s => R S s.1) (fun i s => s.2 i (s.1 i)) A n (Set.univ ×ˢ E) := fun ⟨_, _, hs⟩ => by
  obtain ⟨k, -, hk⟩ := exists_mem_branch_ne hs (x := (fun _ => false, e)) (x' := (Function.update _ i _, e))
    ⟨trivial, he⟩ ⟨trivial, he⟩ (not_common_update_not _ hi)
  obtain rfl | hne := eq_or_ne k i
  · exact hk (by simp [h])
  · exact hk (by simp only [Function.update_of_ne hne])

end Cascade.Settling.Parity
