import Research.B1A04.DisjointUnion

/-!
# B1-A04 — the disjoint union of a family: boundary cases

What only the `lab/formal-b1a04-union` version of `Research/B1A04/DisjointUnion.lean` held: the
boundary-case section.  The union, `split` and `union_decides_iff` are in
`Research/B1A04/DisjointUnion.lean`.

* `empty_counterexample`: for `Γ = ∅` directedness holds vacuously while the union satisfies `tt`;
  so the commission's claim fails as stated exactly at the empty family.
* `const_counterexample`: with a denoting constant the claim fails even for a one-member family.
* `pair_example`: two members with different relations are not directed, while the union satisfies
  the conjunction of what each satisfies.
-/

namespace Cascade.Research.B1A04

open Cascade.Language

variable {σ : Signature} {E : Type}

/-! ## Boundary cases -/

/-- **The claim fails as stated at the empty family** (any signature, any carrier): directedness
holds vacuously, but the union satisfies `tt` while no member does. -/
theorem empty_counterexample :
    Directed (∅ : Set (Interp σ E)) ∧ ¬ UnionDecides (∅ : Set (Interp σ E)) := by
  refine ⟨fun _ _ _ _ ⟨_, h, _⟩ => absurd h (Set.notMem_empty _), fun h => ?_⟩
  obtain ⟨_, h, -⟩ := (h .tt trivial).2 trivial
  exact Set.notMem_empty _ h

/-- A signature with one sort and one unary symbol. -/
def sig1 : Signature := ⟨Unit, Unit, fun _ => [()]⟩

/-- One element, named by constant `0`. -/
def named : Interp sig1 Unit := ⟨fun _ => Set.univ, fun c => if c = 0 then some () else none,
  fun _ _ => False⟩

/-- **Constants matter**: for a one-member family whose member names an element, the family is
directed but the union (which has no denoting constants) misses `0 = 0`. -/
theorem const_counterexample :
    Directed ({named} : Set (Interp sig1 Unit)) ∧ ¬ UnionDecides ({named} : Set (Interp sig1 Unit)) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro _ _ - - ⟨I, hI, h1⟩ ⟨J, hJ, h2⟩
    rw [Set.mem_singleton_iff] at hI hJ; subst hI; subst hJ
    exact ⟨_, rfl, h1, h2⟩
  · have := (h (.eq (.const 0) (.const 0)) trivial).1 ⟨named, rfl, (), by simp [named, Term.eval]⟩
    obtain ⟨_, h1, -⟩ := this
    cases h1

/-! ## A hand-built example: two members with different relations -/

/-- One sort, two unary symbols. -/
def sig2 : Signature := ⟨Unit, Bool, fun _ => [()]⟩

/-- Member where `true` holds of the one element. -/
def onlyT : Interp sig2 Unit := ⟨fun _ => Set.univ, fun _ => none, fun r _ => r = true⟩
/-- Member where `false` holds of the one element. -/
def onlyF : Interp sig2 Unit := ⟨fun _ => Set.univ, fun _ => none, fun r _ => r = false⟩

/-- `∃x R x`. -/
def someR (r : Bool) : Formula sig2 := .ex 0 () (.rel r [.var 0])

theorem sat_someR (I : Interp sig2 Unit) (r : Bool) :
    sat I Assign.empty (someR r) ↔ ∃ e ∈ I.dom (), I.holds r [e] := by
  simp [someR, sat, Term.evalList, Term.eval]

/-- The pair is not directed: each of `∃x T x`, `∃x F x` holds somewhere, never together, while the
union satisfies their conjunction. -/
theorem pair_example :
    ¬ Directed ({onlyT, onlyF} : Set (Interp sig2 Unit)) ∧
      sat (union ({onlyT, onlyF} : Set (Interp sig2 Unit))) Assign.empty
        (.and (someR true) (someR false)) := by
  constructor
  · intro hD
    obtain ⟨I, hI, h1, h2⟩ := hD (someR true) (someR false) trivial trivial
      ⟨onlyT, Or.inl rfl, (sat_someR _ _).2 ⟨(), trivial, rfl⟩⟩
      ⟨onlyF, Or.inr rfl, (sat_someR _ _).2 ⟨(), trivial, rfl⟩⟩
    obtain ⟨_, -, h1⟩ := (sat_someR _ _).1 h1
    obtain ⟨_, -, h2⟩ := (sat_someR _ _).1 h2
    rcases hI with rfl | rfl
    · cases h2
    · cases h1
  · refine ⟨(union_of_exists (fun I hI c => by rcases hI with rfl | rfl <;> rfl) trivial
      ⟨onlyT, Or.inl rfl, (sat_someR _ _).2 ⟨(), trivial, rfl⟩⟩),
      (union_of_exists (fun I hI c => by rcases hI with rfl | rfl <;> rfl) trivial
      ⟨onlyF, Or.inr rfl, (sat_someR _ _).2 ⟨(), trivial, rfl⟩⟩)⟩

end Cascade.Research.B1A04
