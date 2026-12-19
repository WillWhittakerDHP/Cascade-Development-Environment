import Research.Representatives.Core
import Research.B1A04.DisjointUnion
import Research.Discrimination.Modalities

/-!
# B009 critic-1: witnesses for the review of
`2026-12-09-one-case-deciding-possibility-for-a-family` (rev db309ba1987afe11)

1. `poss_decides`, `Pair.*`: the bare verdict `Poss sat Γ` decides every class for every family,
   so "a decider forces pairwise directedness" needs the hypothesis that the verdict respects the
   conjunction (`pairDirected_of_decides`'s `hv`).  Witness: `Γ = {0,1}` with the questions
   "x = 0", "x = 1" and their conjunction: decided by `Poss`, not pairwise directed.
2. `union_unary_witness`: a union witness lying in one component is a witness in that very member
   (the carrier `↥Γ × E` keeps the member tag), so for the disjoint union more than existential
   closures transfer.
3. `determined_iff`: the exact condition under which the `Qs`-profile of a family determines
   possibility of a predicate `p` (families ranging over all subsets): `p` is pointwise a union of
   questions of `Qs`.  Applied to `p = e ∧ q` it is the exact condition for the profile map to
   serve restriction by `e` (`serves_restriction_iff`).
-/

namespace Cascade.Research.Representatives.Critic1

open Cascade.Research.Representatives

universe u v
variable {M : Type u} {Q : Type v}

/-! ## 1. `Poss` itself always decides -/

theorem poss_decides (sat : M → Q → Prop) (Γ : Set M) (Qs : Set Q) :
    Decides sat Γ Qs (Poss sat Γ) := fun _ _ => Iff.rfl

namespace Pair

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

/-- **A decider without directedness**: `Poss` decides the class, yet the family is not pairwise
directed on it. -/
theorem decider_without_directedness :
    Decides psat Γ Qs (Poss psat Γ) ∧ ¬ PairDirected psat Γ Qs :=
  ⟨poss_decides _ _ _, not_pairDirected⟩

end Pair

/-! ## 2. Witness transfer in the disjoint union, within one component -/

section Union
open Cascade.Language Cascade.Research.B1A04
variable {σ : Signature} {E : Type}

/-- A union element `(k, a)` satisfying a unary relation in the union satisfies it, as `a`, in
the member `k`. -/
theorem union_unary_witness {Γ : Set (Interp σ E)} (k : ↥Γ) (a : E) (r : σ.rel)
    (h : (union Γ).holds r [(k, a)]) : k.1.holds r [a] := by
  obtain ⟨k', es, heq, hk⟩ := h
  match es, heq with
  | [e], heq =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hk

end Union

/-! ## 3. When the profile determines possibility of a predicate -/

section Determined
variable (sat : M → Q → Prop) (Qs : Set Q)


/-- **Exact condition.**  Over all families, the `Qs`-profile determines possibility of `p` iff
every `p`-point lies in a question of `Qs` contained in `p`, i.e. `p` is pointwise a union of
questions of `Qs` (the empty union allowed). -/
theorem determined_iff (p : M → Prop) :
    (∀ Γ Γ' : Set M, (∀ q ∈ Qs, Poss sat Γ q ↔ Poss sat Γ' q) → (B028.Discrimination.lawPossible Γ p ↔ B028.Discrimination.lawPossible Γ' p)) ↔
      ∀ x, p x → ∃ q ∈ Qs, sat x q ∧ ∀ y, sat y q → p y := by
  classical
  constructor
  · intro hdet x hx
    by_contra hno
    simp only [not_exists, not_and, not_forall] at hno
    have key : ∀ q ∈ Qs, Poss sat {y | ¬ p y} q ↔ Poss sat (insert x {y | ¬ p y}) q := by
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
    have one : ∀ Γ Γ' : Set M, (∀ q ∈ Qs, Poss sat Γ q ↔ Poss sat Γ' q) → B028.Discrimination.lawPossible Γ p → B028.Discrimination.lawPossible Γ' p := by
      rintro Γ Γ' h ⟨x, hx, hpx⟩
      obtain ⟨q, hq, hxq, hsub⟩ := hp x hpx
      obtain ⟨y, hy, hyq⟩ := (h q hq).1 ⟨x, hx, hxq⟩
      exact ⟨y, hy, hsub y hyq⟩
    intro Γ Γ' h
    exact ⟨one Γ Γ' h, one Γ' Γ fun q hq => (h q hq).symm⟩

/-- **Serving restriction by `e`.**  The `Qs`-profile of `Γ ∩ e` is a function of the
`Qs`-profile of `Γ` (over all families) iff for each `q ∈ Qs`, `e ∧ q` is pointwise a union of
questions of `Qs`. -/
theorem serves_restriction_iff (e : Q) :
    (∀ Γ Γ' : Set M, (∀ q ∈ Qs, Poss sat Γ q ↔ Poss sat Γ' q) →
        ∀ q ∈ Qs, (Poss sat (Γ ∩ {x | sat x e}) q ↔ Poss sat (Γ' ∩ {x | sat x e}) q)) ↔
      ∀ q ∈ Qs, ∀ x, sat x e ∧ sat x q → ∃ q' ∈ Qs, sat x q' ∧ ∀ y, sat y q' → sat y e ∧ sat y q := by
  have hrw : ∀ (Γ : Set M) q, Poss sat (Γ ∩ {x | sat x e}) q ↔ B028.Discrimination.lawPossible Γ (fun x => sat x e ∧ sat x q) :=
    fun Γ q => ⟨fun ⟨x, ⟨hx, he⟩, hq⟩ => ⟨x, hx, he, hq⟩, fun ⟨x, hx, he, hq⟩ => ⟨x, ⟨hx, he⟩, hq⟩⟩
  simp only [hrw]
  constructor
  · intro h q hq
    exact (determined_iff sat Qs _).1 fun Γ Γ' hΓ => h Γ Γ' hΓ q hq
  · intro h Γ Γ' hΓ q hq
    exact (determined_iff sat Qs _).2 (h q hq) Γ Γ' hΓ

end Determined

end Cascade.Research.Representatives.Critic1
