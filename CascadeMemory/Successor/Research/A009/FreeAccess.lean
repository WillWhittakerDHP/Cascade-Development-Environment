import Research.A009.Settle

/-!
# A009 — free access: pointwise settling yields uniform settling by reading everything

(Copied from workspace `a009-settle-c`, file `A009/FreeAccess.lean`, for commission B011; only the
import path changed.)

open B050.Remedy (cell)


With deterministic, non-disturbing tests, if every case has a successful course using tests from a
finite set `A`, then the single strategy "read every test in `A`, then answer" settles uniformly,
within `A.card` readings. The point is that the cell of `x` under *all* tests of `A` is contained in
the cell of `x` along any course using tests of `A`, and warrant is antitone in the family.
-/

namespace A009.FreeAccess

open A009.Settle Inquiry.Resolution

variable {X Y ι O : Type}

/-- **Key lemma.** If `σ` (asking only tests in `A`) succeeds at `x`, then some response is
acceptable on every case of `Γ` that agrees with `x` on all tests in `A`. -/
theorem settlesAt_full_cell (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    ∀ (σ : Strat ι O Y) (n : ℕ) (Γ : Set X) (x : X), σ.Within A n → settlesAt R t σ Γ x →
      ∃ y, ∀ x' ∈ Γ, (∀ i ∈ A, t i x' = t i x) → R x' y := by
  intro σ
  induction σ with
  | stop y => intro n Γ x _ h; exact ⟨y, fun x' hx' _ => h x' hx'⟩
  | ask i k ih =>
    intro n Γ x hw h
    cases n with
    | zero => exact hw.elim
    | succ n =>
      obtain ⟨hiA, hk⟩ := hw
      obtain ⟨y, hy⟩ := ih (t i x) n _ x (hk _) h
      exact ⟨y, fun x' hx' hag => hy x' ⟨hx', hag i hiA⟩ hag⟩

/-- Reading every test of the list `L` (all in `A`), then answering, settles `Γ` provided each
case has a response acceptable on its full `L`-agreement class within `Γ`. -/
theorem settleable_readAll [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    (L : List ι) : (∀ i ∈ L, i ∈ A) → ∀ (Γ : Set X),
      (∀ x ∈ Γ, ∃ y, ∀ x' ∈ Γ, (∀ i ∈ L, t i x' = t i x) → R x' y) →
      Settleable R t A L.length Γ := by
  induction L with
  | nil =>
    intro _ Γ h
    rw [List.length_nil, settleable_zero_iff, mem_mentionSome_iff]
    rcases Γ.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact ⟨Classical.arbitrary Y, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, fun x' hx' => hy x' hx' (fun i hi => (List.not_mem_nil hi).elim)⟩
  | cons i L ih =>
    intro hL Γ h
    rw [List.length_cons, settleable_succ_iff]
    right
    refine ⟨i, hL i List.mem_cons_self, fun o => ?_⟩
    apply ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))
    rintro x ⟨hx, hxo⟩
    obtain ⟨y, hy⟩ := h x hx
    refine ⟨y, fun x' hx' hag => hy x' hx'.1 ?_⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [hx'.2, hxo]
    · exact hag j hj

/-- **Free access.** For deterministic non-disturbing tests and a finite accessible set `A`,
pointwise settleability with any allowance `n` gives uniform settleability within `A.card`
readings (read every test of `A`, then answer). -/
theorem settleable_of_pointSettleable [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (A : Finset ι) (n : ℕ) (Γ : Set X) :
    PointSettleable R t (↑A : Set ι) n Γ → Settleable R t (↑A : Set ι) A.card Γ := by
  intro h
  rw [← Finset.length_toList]
  apply settleable_readAll R t (↑A : Set ι) A.toList (fun i hi => Finset.mem_coe.2
    (Finset.mem_toList.1 hi))
  intro x hx
  obtain ⟨σ, hw, hs⟩ := h x hx
  obtain ⟨y, hy⟩ := settlesAt_full_cell R t (↑A : Set ι) σ n Γ x hw hs
  exact ⟨y, fun x' hx' hag => hy x' hx' (fun i hi =>
    hag i (Finset.mem_toList.2 (Finset.mem_coe.1 hi)))⟩

/-- Hence, with finite access, pointwise and uniform settleability coincide once the allowance
reaches `A.card`. -/
theorem pointSettleable_iff_settleable_of_card_le [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (A : Finset ι) (n : ℕ) (Γ : Set X) (hn : A.card ≤ n) :
    PointSettleable R t (↑A : Set ι) n Γ ↔ Settleable R t (↑A : Set ι) n Γ :=
  ⟨fun h => settleable_mono R t subset_rfl hn subset_rfl
      (settleable_of_pointSettleable R t A n Γ h),
    settleable_pointSettleable R t _ n Γ⟩

/-- The `Gap` example of `Settle.lean` is consistent with free access: pointwise settleable with
one reading, hence uniformly settleable with `card univ = 3` readings (in fact 2 suffice). -/
example : Settleable Gap.R Gap.t (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 3
    (Set.univ : Set (Fin 3)) := by
  have h := settleable_of_pointSettleable Gap.R Gap.t Finset.univ 1 Set.univ
    (by rw [Finset.coe_univ]; exact Gap.point)
  simpa using h

end A009.FreeAccess
