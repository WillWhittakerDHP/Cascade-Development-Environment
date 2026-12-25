import CascadeMemory.Inquiry.WarrantedDates.Warranted
import CascadeMemory.Inquiry.WarrantedDates.Examples.MoistureIndex

/-!
# The moisture ledger: unobserved exposure, and what each reading resolves

With the initial value and the drying amount known and the exposure not, the value is determined at every date but `1`
(`value_determined_iff_ne_one`).  For the question whether the values stayed acceptable through date `2`, over the
histories the report allows, the exposure bit and the date-1 reading resolve every history and the exact date-2 reading
none (`through2_resolvedBy`).  With `d` known to be
`1` or `2` and the report retained, the date-4 verdict needs no reading; once the report is withdrawn no history is
resolved until `d` is read, and then exactly those with `d = 2` are (`drying_reading_resolves_only_grounds`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates.Examples.MoistureIndex

open Cascade.Inquiry.WarrantedDates

theorem value_determined_iff_ne_one (x d t : ℕ) :
    (∀ e ∈ ({0, 1} : Set ℕ), ∀ e' ∈ ({0, 1} : Set ℕ), course x e d t = course x e' d t) ↔
      t ≠ 1 := by
  rcases t with _ | _ | _ | _ | _ | t <;> simp [course]

theorem through2_resolvedBy (d : ℕ) :
    let H : Set (ℕ × ℕ) := {p | p.1 ≤ 1 ∧ p.2 ≤ 1}
    let Q : ℕ × ℕ → Prop := fun p => ∀ t ≤ 2, course p.1 p.2 d t ≤ 1
    resolvedBy H Prod.snd Q = H ∧ resolvedBy H (fun p => course p.1 p.2 d 1) Q = H ∧
      resolvedBy H (fun p => course p.1 p.2 d 2) Q = ∅ := by
  intro H Q
  have hQ : ∀ p ∈ H, (Q p ↔ p.2 = 0) := fun p hp => through2_iff_unexposed p.1 hp.1 p.2 hp.2 d
  refine ⟨?_, ?_, ?_⟩
  · rw [resolvedBy_eq_iff]
    intro p hp q hq hne he
    exact hne (by rw [hQ p hp, hQ q hq, he])
  · rw [resolvedBy_eq_iff]
    intro p hp q hq hne he
    rw [hQ p hp, hQ q hq] at hne
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    simp only [course] at he
    omega
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨x, e⟩ ⟨⟨hx, he⟩, hres⟩
    have hx' : x ≤ 1 := hx
    have he' : e ≤ 1 := he
    have h' : (x, 1 - e) ∈ H := ⟨hx, Nat.sub_le 1 e⟩
    have := hres (x, 1 - e) h' rfl
    rw [hQ _ h', hQ _ ⟨hx, he⟩] at this
    simp only at this
    omega

theorem drying_reading_resolves_only_grounds (e : ℕ) :
    let H : ℕ → Set (ℕ × ℕ) := fun n => {p | p.1 ≤ n ∧ (p.2 = 1 ∨ p.2 = 2)}
    let Q : ℕ × ℕ → Prop := fun p => course p.1 e p.2 4 ≤ 1
    resolvedBy (H 1) (fun _ => ()) Q = H 1 ∧ resolvedBy (H 2) (fun _ => ()) Q = ∅ ∧
      resolvedBy (H 2) Prod.snd Q = {p ∈ H 2 | p.2 = 2} := by
  intro H Q
  have hQ : ∀ p, Q p ↔ p.1 ≤ p.2 := fun p => by simp only [Q, course]; omega
  have h0 : ((0, 1) : ℕ × ℕ) ∈ H 2 := by simp [H]
  have h2 : ((2, 1) : ℕ × ℕ) ∈ H 2 := by simp [H]
  refine ⟨?_, ?_, ?_⟩
  · rw [resolvedBy_eq_iff]
    rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ hne
    rw [hQ, hQ] at hne
    omega
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have a := hp.2 _ h0 rfl
    have b := hp.2 _ h2 rfl
    simp only [hQ] at a b
    omega
  · ext p
    constructor
    · rintro ⟨hp, hres⟩
      refine ⟨hp, hp.2.resolve_left fun h1 => ?_⟩
      have a := hres _ h0 h1.symm
      have b := hres _ h2 h1.symm
      simp only [hQ] at a b
      omega
    · rintro ⟨hp, h⟩
      refine ⟨hp, fun q hq he => ?_⟩
      have hp1 := hp.1
      have hq1 := hq.1
      rw [hQ, hQ]
      omega

end Cascade.Inquiry.WarrantedDates.Examples.MoistureIndex
