import Research.A007.Joint
import Research.A007.Relax
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# A007 critic-1: boundary witnesses for C2 and C4

* `minimal_form_needs_finite`: with infinitely many windows the minimal-support form of the
  withdrawal criterion fails (no minimal supports exist, yet the reading does not extend).
* `not_covers_nat`, `relax_never_exact_nat`: over an infinite value type no list-valued `full`
  is covering, and no list-valued relaxation reproduces `J D T` even for a one-node tree; so the
  "relax, don't delete" result is confined to finite value types.
-/

namespace Research.A007.Critic

open Research.A007

/-! ## C2: the minimal-support form needs finitely many windows -/

/-- Window `i` is violated by `x` iff `x ≤ i`: configuration `x` violates exactly the tail `[x, ∞)`. -/
def πN : ℕ → ℕ → Bool := fun i x => decide (x ≤ i)
def EN : ℕ → Set Bool := fun _ => {false}

theorem isSupport_N (C : Set ℕ) :
    IsSupport Set.univ πN EN (fun _ : ℕ => ()) () C ↔ ∀ n, ∃ m, n ≤ m ∧ m ∈ C := by
  unfold IsSupport
  constructor
  · intro h n
    by_contra hn
    push Not at hn
    apply h
    refine ⟨n, ⟨trivial, fun i hi => ?_⟩, rfl⟩
    have : ¬ n ≤ i := fun hle => hn i hle hi
    simp [πN, EN, this]
  · rintro h ⟨x, ⟨-, hx⟩, -⟩
    obtain ⟨m, hm, hmC⟩ := h x
    have := hx m hmC
    simp [πN, EN, hm] at this

theorem minimal_form_needs_finite :
    () ∉ (fun _ : ℕ => ()) '' J Set.univ πN EN ∅ ∧
      ∀ C, Minimal (IsSupport Set.univ πN EN (fun _ : ℕ => ()) ()) C →
        ((∅ : Set ℕ) ∩ C).Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨-, hx⟩, -⟩
    have := hx x (Set.notMem_empty x)
    simp [πN, EN] at this
  · intro C hC
    exfalso
    have hs := (isSupport_N C).1 hC.1
    obtain ⟨c, -, hc⟩ := hs 0
    have hs' : IsSupport Set.univ πN EN (fun _ : ℕ => ()) () (C \ {c}) := by
      rw [isSupport_N]
      intro n
      obtain ⟨m, hm, hmC⟩ := hs (max n (c + 1))
      refine ⟨m, le_trans (le_max_left _ _) hm, hmC, ?_⟩
      intro e
      rw [Set.mem_singleton_iff] at e
      have := le_trans (le_max_right _ _) hm
      omega
    have := hC.2 hs' Set.sdiff_subset hc
    exact this.2 rfl

/-! ## C4: covering lists exist only over finite value types -/

theorem not_covers_nat (full : List Unit → List (Unit → ℕ)) : ¬ Research.A007.Relax.Covers full := by
  intro h
  obtain ⟨t, ht, htu⟩ := h [()] (fun _ => ((full [()]).map (fun t => t ())).sum + 1)
  have h1 := htu () (by simp)
  have h2 : t () ≤ ((full [()]).map (fun t => t ())).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩)
  omega

/-- One node, schema `[()]`, any relation. -/
def oneN (R : List (Unit → ℕ)) : Cascade.JoinTree.RelTree Unit ℕ := ⟨[()], R, .nil⟩

/-- Withdrawing the only node: for every list-valued `full` whatsoever, the relaxed full join is not
`J` (which is everything). -/
theorem relax_never_exact_nat (full : List Unit → List (Unit → ℕ)) (R : List (Unit → ℕ)) :
    (Research.A007.Relax.relax full (fun _ => true) (oneN R)).FullJoin ≠
      Research.A007.Relax.J (fun _ => true) (oneN R) := by
  intro h
  have hJ : (fun _ : Unit => ((full [()]).map (fun t => t ())).sum + 1) ∈
      Research.A007.Relax.J (fun _ => true) (oneN R) := by
    intro p U _ hD; simp at hD
  rw [← h] at hJ
  obtain ⟨⟨t, ht, htu⟩, -⟩ := hJ
  simp only [Research.A007.Relax.relax, oneN, ite_true] at ht htu
  have h1 := htu () (by simp)
  have h2 : t () ≤ ((full [()]).map (fun t => t ())).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩)
  omega

end Research.A007.Critic
