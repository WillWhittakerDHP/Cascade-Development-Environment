import CascadeMemory.Form.Graph.Certificates.TranslatedObservation

/-!
# When port contraction is exact for bounded reachability, and when all readings fail

* Adding the free step `p → q` preserves every bounded reachability verdict iff `p = q` or `E p q`
  (`contract_reachLe_exact_iff`). In the second case it does not change the network at all (`contract_eq_of_edge`).
* A missing designation makes the designated reading fail, but need not make the others fail: installation `H2`
  designates no exit, yet its only exit is `a`, so the ∃- and the ∀-reading hold (`designation_fails_not_all_false`).
* Under a consistent designation an empty observation makes all three readings false (`empty_all_false`).
-/

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

open Relation
open Form.Graph.DirectedReach (add)

section
variable {V : Type*}

theorem nreach_selfloop {E : V → V → Prop} {p : V} :
    ∀ {m : ℕ} {x y : V}, NReach (add E p p) m x y → ∃ m' ≤ m, NReach E m' x y
  | 0, _, _, h => ⟨0, le_rfl, h⟩
  | _ + 1, _, _, ⟨z, hz, h⟩ => by
    obtain ⟨m', hm', h'⟩ := nreach_selfloop h
    rcases hz with hz | ⟨rfl, rfl⟩
    · exact ⟨m' + 1, by omega, z, hz, h'⟩
    · exact ⟨m', by omega, h'⟩

theorem contract_reachLe_exact_iff (E : V → V → Prop) (p q : V) :
    (∀ x y n, ReachLe (add E p q) x y n ↔ ReachLe E x y n) ↔ (p = q ∨ E p q) := by
  constructor
  · intro h
    obtain ⟨m, hm, hr⟩ := (h p q 1).1 ⟨1, le_rfl, q, Or.inr ⟨rfl, rfl⟩, rfl⟩
    interval_cases m
    · exact Or.inl hr
    · obtain ⟨z, hz, hzq⟩ := hr
      have : z = q := hzq
      exact Or.inr (this ▸ hz)
  · rintro (rfl | hpq) x y n
    · refine ⟨fun ⟨m, hm, hr⟩ => ?_, reachLe_contract_of_reachLe⟩
      obtain ⟨m', hm', h'⟩ := nreach_selfloop hr
      exact ⟨m', hm'.trans hm, h'⟩
    · exact contract_reachLe_iff_of_edge hpq x y n

end

open InstH in
theorem designation_fails_not_all_false :
    dH H2 = none ∧ ExR XH true H2 ∧ AllR XH true H2 :=
  ⟨rfl, by simp [ExR, XH], ⟨⟨true, by simp [XH]⟩, by simp [XH]⟩⟩

theorem empty_all_false {Inst L : Type*} {X : Inst → Set L} {d : Inst → Option L}
    (hd : DesConsistent X d) {a : L} {G : Inst} (h : X G = ∅) :
    ¬ ExR X a G ∧ ¬ AllR X a G ∧ ¬ DesR d a G := by
  refine ⟨by simp [ExR, h], ?_, fun hD => ?_⟩
  · rintro ⟨⟨x, hx⟩, _⟩
    simp [h] at hx
  · have := hd G a hD
    simp [h] at this

end Cascade.Form.Graph.Certificates.TranslatedObservation
