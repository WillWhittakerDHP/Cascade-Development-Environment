import CascadeMemory.Form.Graph.Certificates.PortContraction

/-!
# An internal connection whose length varies over a family

A free step `p → q` stands for an internal connection from `p` to `q`. Over a family of networks it leaves every
necessary bounded verdict as it was exactly when `p = q` or every network has the step
(`contract_necessary_exact_iff`). Possible verdicts can survive when some network lacks it
(`contract_possible_exact_iff`, `contract_possible_not_necessary`). If instead only the least and the greatest internal
distance are kept, they decide whether a route within `n` steps is possible and whether it is necessary, provided the
network outside the connection is the same throughout and the least and greatest distance are attained
(`distVia_within_iff`). They do not decide a conjunction of bounded verdicts (`distVia_exactly_not_kept`), nor one
verdict when the outside varies together with the internal distance (`distVia_coupling_not_kept`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

open Form.Graph.DirectedReach (add)

variable {V : Type*}

theorem reachLe_add_iff {E : V → V → Prop} {p q x y : V} {n : ℕ} : ReachLe (add E p q) x y n ↔
    ReachLe E x y n ∨ ∃ m k, NReach E m x p ∧ NReach E k q y ∧ m + 1 + k ≤ n := by
  constructor
  · rintro ⟨n', hn, h⟩
    induction n' generalizing x n with
    | zero => exact .inl ⟨0, hn, h⟩
    | succ n' ih =>
      obtain ⟨z, e, h⟩ := h
      obtain ⟨m, hm, h'⟩ | ⟨m, k, h1, h2, h3⟩ := ih le_rfl h <;> obtain e | ⟨rfl, rfl⟩ := e
      · exact .inl ⟨m + 1, by omega, z, e, h'⟩
      · exact .inr ⟨0, m, rfl, h', by omega⟩
      · exact .inr ⟨m + 1, k, ⟨z, e, h1⟩, h2, by omega⟩
      · exact .inr ⟨0, k, rfl, h2, by omega⟩
  · rintro (h | ⟨m, k, h1, h2, h⟩)
    · exact reachLe_contract_of_reachLe h
    · refine ⟨m + 1 + k, h, ?_⟩
      clear h
      induction m generalizing x with
      | zero => cases h1; exact Nat.zero_add 1 ▸ Nat.add_comm k 1 ▸ ⟨q, .inr ⟨rfl, rfl⟩, h2.mono fun _ _ => .inl⟩
      | succ m ih =>
        obtain ⟨z, e, h1⟩ := h1
        exact (by omega : m + 1 + k + 1 = m + 1 + 1 + k) ▸ ⟨z, .inl e, ih h1⟩

theorem contract_necessary_exact_iff (F : Set (V → V → Prop)) (p q : V) :
    (∀ x y n, (∀ E ∈ F, ReachLe (add E p q) x y n) ↔ ∀ E ∈ F, ReachLe E x y n) ↔ p = q ∨ ∀ E ∈ F, E p q := by
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hpq E hE => ?_
    obtain ⟨m, hm, hr⟩ := (h p q 1).1 (fun E _ => ⟨1, le_rfl, q, .inr ⟨rfl, rfl⟩, rfl⟩) E hE
    interval_cases m
    · exact absurd hr hpq
    · obtain ⟨z, hz, rfl⟩ := hr
      exact hz
  · exact fun h x y n => forall₂_congr fun E hE =>
      (contract_reachLe_exact_iff E p q).2 (h.imp_right (· E hE)) x y n

theorem contract_possible_exact_iff (F : Set (V → V → Prop)) (p q : V) :
    (∀ x y n, (∃ E ∈ F, ReachLe (add E p q) x y n) ↔ ∃ E ∈ F, ReachLe E x y n) ↔
      ∀ E ∈ F, ∀ x y m k, NReach E m x p → NReach E k q y → ∃ E' ∈ F, ReachLe E' x y (m + 1 + k) := by
  constructor
  · exact fun h E hE x y m k h1 h2 => (h x y _).1 ⟨E, hE, reachLe_add_iff.2 (.inr ⟨m, k, h1, h2, le_rfl⟩)⟩
  · refine fun h x y n => ⟨fun ⟨E, hE, hr⟩ => ?_, fun ⟨E, hE, hr⟩ => ⟨E, hE, reachLe_contract_of_reachLe hr⟩⟩
    obtain hr | ⟨m, k, h1, h2, hn⟩ := reachLe_add_iff.1 hr
    · exact ⟨E, hE, hr⟩
    · obtain ⟨E', hE', l, hl, hr⟩ := h E hE x y m k h1 h2
      exact ⟨E', hE', l, hl.trans hn, hr⟩

theorem contract_possible_not_necessary {p q : V} (hpq : p ≠ q) :
    let F : Set (V → V → Prop) := {add (fun _ _ => False) p q, fun _ _ => False}
    (∀ x y n, (∃ E ∈ F, ReachLe (add E p q) x y n) ↔ ∃ E ∈ F, ReachLe E x y n) ∧
      ¬ ∀ x y n, (∀ E ∈ F, ReachLe (add E p q) x y n) ↔ ∀ E ∈ F, ReachLe E x y n := by
  refine ⟨(contract_possible_exact_iff _ p q).2 fun E hE x y m k h1 h2 => ⟨_, .inl rfl, ?_⟩, fun h => ?_⟩
  · have hle : ∀ a b, E a b → add (fun _ _ => False) p q a b := by
      obtain rfl | rfl := hE
      exacts [fun _ _ => id, fun _ _ => False.elim]
    exact contract_eq_of_edge (E := add (fun _ _ => False) p q) (.inr ⟨rfl, rfl⟩) ▸
      reachLe_add_iff.2 (.inr ⟨m, k, h1.mono hle, h2.mono hle, le_rfl⟩)
  · exact ((contract_necessary_exact_iff _ p q).1 h).elim hpq fun h => h _ (.inr rfl)

/-! ## Keeping the least and the greatest internal distance -/

/-- The distance from `s` to `t` when the network outside an internal connection `p → q` has distance `e` from
`s` to `t`, `α` from `s` to `p` and `β` from `q` to `t`, and the connection takes `D ≥ 1` steps. No route is `⊤`. The
case `D = 1` is `reachLe_add_iff`. -/
noncomputable def distVia (e α β D : ℕ∞) : ℕ∞ := min e (α + D + β)

theorem distVia_within_iff {S : Set ℕ∞} {l g : ℕ∞} (hl : IsLeast S l) (hg : IsGreatest S g) (e α β n : ℕ∞) :
    ((∃ D ∈ S, distVia e α β D ≤ n) ↔ distVia e α β l ≤ n) ∧
      ((∀ D ∈ S, distVia e α β D ≤ n) ↔ distVia e α β g ≤ n) := by
  have mono : Monotone (distVia e α β) := fun a b h => by unfold distVia; gcongr
  exact ⟨⟨fun ⟨D, hD, h⟩ => (mono (hl.2 hD)).trans h, fun h => ⟨l, hl.1, h⟩⟩,
    fun h => h g hg.1, fun h D hD => (mono (hg.2 hD)).trans h⟩

theorem distVia_exactly_not_kept :
    (¬ ∃ D ∈ ({1, 3} : Set ℕ∞), distVia ⊤ 1 1 D ≤ 4 ∧ ¬ distVia ⊤ 1 1 D ≤ 3) ∧
      ∃ D ∈ ({1, 2, 3} : Set ℕ∞), distVia ⊤ 1 1 D ≤ 4 ∧ ¬ distVia ⊤ 1 1 D ≤ 3 := by
  simp only [distVia, min_eq_right le_top]
  norm_num

theorem distVia_coupling_not_kept :
    let F : Set (ℕ∞ × ℕ∞) := {(5, 1), (1, 3)}
    let G : Set (ℕ∞ × ℕ∞) := {(1, 1), (5, 3)}
    Prod.fst '' F = Prod.fst '' G ∧ Prod.snd '' F = Prod.snd '' G ∧
      (¬ ∃ i ∈ F, distVia ⊤ i.1 0 i.2 ≤ 2) ∧ ∃ i ∈ G, distVia ⊤ i.1 0 i.2 ≤ 2 := by
  simp only [distVia, min_eq_right le_top]
  norm_num [Set.image_pair, Set.pair_comm]

end Cascade.Form.Graph.Certificates.TranslatedObservation
