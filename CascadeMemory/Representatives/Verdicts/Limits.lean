import CascadeMemory.Representatives.Verdicts.Basic
import CascadeMemory.RankedRuns.Field.Modalities

/-!
# Limits of deciding verdicts, and what a profile determines

1. `Examples.TwoPointPair.decider_without_directedness`: the verdict `Poss sat Γ` decides every
   class for every family, so the hypothesis of `pairDirected_of_decides` that the verdict respects the conjunction
   (`hv`) is needed.  Witness: `Γ = {0,1}` with the questions "x = 0", "x = 1" and their conjunction: decided by `Poss`,
   not pairwise directed.
2. `determined_iff`: over all families, the `Qs`-profile determines possibility of a predicate `p` iff `p` is pointwise
   a union of questions of `Qs` (the empty union allowed).  `serves_restriction_iff`: the `Qs`-profile of `Γ ∩ e` is a
   function of the `Qs`-profile of `Γ` iff `e ∧ q` is such a union for each `q ∈ Qs`.
-/

namespace Cascade.Representatives.Limits

open Representatives

universe u v
variable {M : Type u} {Q : Type v}

/-! ## 1. A deciding verdict without directedness -/

namespace Examples.TwoPointPair

/-- Questions on `Fin 2`: predicates. -/
def psat (x : Fin 2) (q : Fin 2 → Prop) : Prop := q x

/-- The class `{x = 0, x = 1, x = 0 ∧ x = 1}` (closed under pointwise conjunction up to the
duplicate conjunctions, which are equal as predicates). -/
def Qs : Set (Fin 2 → Prop) :=
  {fun x => x = 0, fun x => x = 1, fun x => x = 0 ∧ x = 1}

def Γ : Set (Fin 2) := Set.univ

theorem not_pairDirected : ¬ PairDirected psat Γ Qs := by
  intro h
  obtain ⟨x, -, h0, h1⟩ := h (fun x => x = 0) (Or.inl rfl) (fun x => x = 1) (Or.inr (Or.inl rfl))
    ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩
  simp only [psat] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem decider_without_directedness :
    Decides psat Γ Qs (Representatives.Poss psat Γ) ∧ ¬ PairDirected psat Γ Qs :=
  ⟨fun _ _ => Iff.rfl, not_pairDirected⟩

end Examples.TwoPointPair

/-! ## 2. When the profile determines possibility of a predicate -/

section Determined
variable (sat : M → Q → Prop) (Qs : Set Q)

theorem determined_iff (p : M → Prop) :
    (∀ Γ Γ' : Set M, (∀ q ∈ Qs, Representatives.Poss sat Γ q ↔ Representatives.Poss sat Γ' q) →
        (RankedRuns.Field.lawPossible Γ p ↔ RankedRuns.Field.lawPossible Γ' p)) ↔
      ∀ x, p x → ∃ q ∈ Qs, sat x q ∧ ∀ y, sat y q → p y := by
  classical
  constructor
  · intro hdet x hx
    by_contra hno
    simp only [not_exists, not_and, not_forall] at hno
    have key : ∀ q ∈ Qs,
        Representatives.Poss sat {y | ¬ p y} q ↔ Representatives.Poss sat (insert x {y | ¬ p y}) q := by
      intro q hq
      constructor
      · rintro ⟨y, hy, hs⟩; exact ⟨y, Set.mem_insert_of_mem _ hy, hs⟩
      · rintro ⟨y, hy, hs⟩
        rcases hy with rfl | hy
        · obtain ⟨z, hz, hnz⟩ := hno q hq hs
          exact ⟨z, hnz, hz⟩
        · exact ⟨y, hy, hs⟩
    have := (hdet _ _ key).2 ⟨x, Set.mem_insert _ _, hx⟩
    obtain ⟨y, hy, hpy⟩ := this
    exact hy hpy
  · intro hp
    have one : ∀ Γ Γ' : Set M, (∀ q ∈ Qs, Representatives.Poss sat Γ q ↔ Representatives.Poss sat Γ' q) →
        RankedRuns.Field.lawPossible Γ p → RankedRuns.Field.lawPossible Γ' p := by
      rintro Γ Γ' h ⟨x, hx, hpx⟩
      obtain ⟨q, hq, hxq, hsub⟩ := hp x hpx
      obtain ⟨y, hy, hyq⟩ := (h q hq).1 ⟨x, hx, hxq⟩
      exact ⟨y, hy, hsub y hyq⟩
    intro Γ Γ' h
    exact ⟨one Γ Γ' h, one Γ' Γ fun q hq => (h q hq).symm⟩

theorem serves_restriction_iff (e : Q) :
    (∀ Γ Γ' : Set M, (∀ q ∈ Qs, Representatives.Poss sat Γ q ↔ Representatives.Poss sat Γ' q) →
        ∀ q ∈ Qs, (Representatives.Poss sat (Γ ∩ {x | sat x e}) q ↔ Representatives.Poss sat (Γ' ∩ {x | sat x e}) q)) ↔
      ∀ q ∈ Qs, ∀ x, sat x e ∧ sat x q → ∃ q' ∈ Qs, sat x q' ∧ ∀ y, sat y q' → sat y e ∧ sat y q := by
  have hrw : ∀ (Γ : Set M) q, Representatives.Poss sat (Γ ∩ {x | sat x e}) q ↔
      RankedRuns.Field.lawPossible Γ (fun x => sat x e ∧ sat x q) :=
    fun Γ q => ⟨fun ⟨x, ⟨hx, he⟩, hq⟩ => ⟨x, hx, he, hq⟩, fun ⟨x, hx, he, hq⟩ => ⟨x, ⟨hx, he⟩, hq⟩⟩
  simp only [hrw]
  constructor
  · intro h q hq
    exact (determined_iff sat Qs _).1 fun Γ Γ' hΓ => h Γ Γ' hΓ q hq
  · intro h Γ Γ' hΓ q hq
    exact (determined_iff sat Qs _).2 (h q hq) Γ Γ' hΓ

end Determined

end Cascade.Representatives.Limits
