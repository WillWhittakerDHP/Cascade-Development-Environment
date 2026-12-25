import CascadeMemory.JointIdentification.Gauge.OffsetDelay

/-!
# Delays that depend on an unrecorded state

Each message has its own delay.  The timestamps determine the clock offset exactly when the supplied law `S`, the set of
offsets and delays that are possible together, admits no other case that adds a constant to the offset, takes it from
every delay of one direction and adds it to every delay of the other (`offset_determined_iff_law`).  If the law gives
a least delay for each direction and nothing else, finitely many messages, some each way, determine the offset exactly
when in each direction one of them has the least delay (`offset_determined_iff_least_delay`).
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Gauge

variable {G I J : Type*} [AddCommGroup G]

/-- What the clocks read when the messages arrive.  Message `i` leaves A at `a i` and message `j` leaves B at `b j`,
each by its sender's clock; `θ` has the offset of B's clock, the delays of the messages to B, and those of the messages
to A. -/
def arrivals (a : I → G) (b : J → G) (θ : G × (I → G) × (J → G)) : (I → G) × (J → G) :=
  (fun i => a i + θ.2.1 i + θ.1, fun j => b j - θ.1 + θ.2.2 j)

theorem arrivals_eq_iff {a : I → G} {b : J → G} {θ θ' : G × (I → G) × (J → G)} :
    arrivals a b θ' = arrivals a b θ ↔ ∃ c, θ' = (θ.1 + c, fun i => θ.2.1 i - c, fun j => θ.2.2 j + c) := by
  obtain ⟨δ, p, q⟩ := θ
  obtain ⟨δ', p', q'⟩ := θ'
  simp only [arrivals, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨δ' - δ, by abel, fun i => ?_, fun j => ?_⟩
    · have := h i
      rw [add_assoc, add_assoc, add_right_inj] at this
      rw [sub_sub_eq_add_sub, ← this, add_sub_cancel_right]
    · have := h' j
      rw [sub_add_eq_add_sub, sub_add_eq_add_sub, add_sub_assoc, add_sub_assoc, add_right_inj] at this
      rw [← add_sub_assoc, add_sub_right_comm, ← this, sub_add_cancel]
  · rintro ⟨c, rfl, h, h'⟩
    exact ⟨fun i => by rw [h]; abel, fun j => by rw [h']; abel⟩

theorem offset_determined_iff_law (S : Set (G × (I → G) × (J → G))) (a : I → G) (b : J → G)
    (θ : G × (I → G) × (J → G)) :
    (∀ θ' ∈ S, arrivals a b θ' = arrivals a b θ → θ'.1 = θ.1) ↔
      ∀ c, (θ.1 + c, fun i => θ.2.1 i - c, fun j => θ.2.2 j + c) ∈ S → c = 0 := by
  constructor
  · intro H c hc
    simpa using H _ hc (arrivals_eq_iff.2 ⟨c, rfl⟩)
  · intro H θ' h e
    obtain ⟨c, rfl⟩ := arrivals_eq_iff.1 e
    simp [H c h]

theorem offset_determined_iff_least_delay [LinearOrder G] [IsOrderedAddMonoid G] [Finite I] [Nonempty I] [Finite J]
    [Nonempty J] {m m' : G} (a : I → G) (b : J → G) {θ : G × (I → G) × (J → G)} (h : ∀ i, m ≤ θ.2.1 i)
    (h' : ∀ j, m' ≤ θ.2.2 j) :
    (∀ θ' ∈ {θ : G × (I → G) × (J → G) | (∀ i, m ≤ θ.2.1 i) ∧ ∀ j, m' ≤ θ.2.2 j},
        arrivals a b θ' = arrivals a b θ → θ'.1 = θ.1) ↔ (∃ i, θ.2.1 i = m) ∧ ∃ j, θ.2.2 j = m' := by
  rw [offset_determined_iff_law]
  obtain ⟨i, hi⟩ := Finite.exists_min θ.2.1
  obtain ⟨j, hj⟩ := Finite.exists_min θ.2.2
  constructor
  · intro H
    refine ⟨⟨i, sub_eq_zero.1 (H _ ⟨fun k => ?_, fun k => ?_⟩)⟩, j, ?_⟩
    · exact le_sub_comm.1 (sub_le_sub_right (hi k) m)
    · exact le_add_of_le_of_nonneg (h' k) (sub_nonneg.2 (h i))
    · refine (sub_eq_zero.1 (H (m' - θ.2.2 j) ⟨fun k => ?_, fun k => ?_⟩)).symm
      · exact (h k).trans (le_sub_self_iff _ |>.2 (sub_nonpos.2 (h' j)))
      · have := add_le_add_left (hj k) (m' - θ.2.2 j)
        simpa [add_comm] using this
  · rintro ⟨⟨i, hi⟩, j, hj⟩ c ⟨h₁, h₂⟩
    have h₁ := h₁ i
    have h₂ := h₂ j
    simp only [hi, hj] at h₁ h₂
    exact le_antisymm (by simpa using h₁) (by simpa using h₂)

end Cascade.JointIdentification.Gauge
