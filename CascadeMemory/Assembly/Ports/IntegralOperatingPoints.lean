import CascadeMemory.Assembly.Ports.Junctions

/-!
# Operating points in a ring with least common multiples

A supply `v = E - r * i` feeds members `v = R k * i k`, all in a domain with least common multiples, such as the
integers.  With every `R k ≠ 0`, `L` their least common multiple and `R k * c k = L`, the junction has a state exactly
when `L + r * ∑ k, c k` divides `E`, and its states are then `v = L * t`, `i k = c k * t` for the quotients `t`
(`mem_integral_junction_iff`, `integral_junction_nonempty_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {A κ : Type*} [CommRing A] [IsDomain A] [NormalizedGCDMonoid A] [Fintype κ] {E r : A} {R c : κ → A}

theorem mem_integral_junction_iff (hR : ∀ k, R k ≠ 0) (hc : ∀ k, R k * c k = Finset.univ.lcm R) {m : A × (κ → A)} :
    m ∈ Junction {p | p.1 = E - r * p.2} (fun k => {p | p.1 = R k * p.2}) ↔
      ∃ t, E = (Finset.univ.lcm R + r * ∑ k, c k) * t ∧ m = (Finset.univ.lcm R * t, fun k => c k * t) := by
  constructor
  · rintro ⟨h, hS⟩
    simp only [Set.mem_setOf_eq] at h hS
    obtain ⟨t, ht⟩ : Finset.univ.lcm R ∣ m.1 := Finset.lcm_dvd fun k _ => ⟨_, hS k⟩
    have hi : m.2 = fun k => c k * t :=
      funext fun k => mul_left_cancel₀ (hR k) (by rw [← hS k, ht, ← hc k, mul_assoc])
    refine ⟨t, ?_, Prod.ext ht hi⟩
    rw [hi, ht, ← Finset.sum_mul] at h
    linear_combination -h
  · rintro ⟨t, hE, rfl⟩
    refine ⟨?_, fun k => ?_⟩
    · simp only [Set.mem_setOf_eq, ← Finset.sum_mul]
      linear_combination -hE
    · simp only [Set.mem_setOf_eq, ← hc k, mul_assoc]

theorem integral_junction_nonempty_iff (hR : ∀ k, R k ≠ 0) (hc : ∀ k, R k * c k = Finset.univ.lcm R) :
    (Junction {p | p.1 = E - r * p.2} (fun k => {p | p.1 = R k * p.2})).Nonempty ↔
      Finset.univ.lcm R + r * ∑ k, c k ∣ E :=
  ⟨fun ⟨_, h⟩ => let ⟨t, ht, _⟩ := (mem_integral_junction_iff hR hc).1 h; ⟨t, ht⟩,
    fun ⟨t, ht⟩ => ⟨_, (mem_integral_junction_iff hR hc).2 ⟨t, ht, rfl⟩⟩⟩

end Cascade.Assembly.Ports
