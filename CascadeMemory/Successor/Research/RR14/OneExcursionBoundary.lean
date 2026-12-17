import Research.RR14.OneExcursion

/-!
# RR-14 — one excursion: the boundary, two hand examples, and the set-valued message

What only the `lab/formal-rr14-one-excursion` version of `Research/RR14/OneExcursion.lean` held.
The counted walks, `union_exact_one`, `union_exact_le` and the sharpness family are in
`Research/RR14/OneExcursion.lean`; the account of them below is that version's.

Book I §10.2: pooling the excursion relations of a family of outsides by union is not exact for
route possibility (`Cascade.Excursion.Correlated.union_not_exact`), though it is with a greatest
member (`Cascade.Excursion.union_exact_of_top`).  `OneExcursion.lean` counts excursion steps:

* `union_exact_one`: for one inside step relation `Ein` and a nonempty family `Fm` of excursion
  relations, a route from `S` to `T` of length at most `ℓ` using at most one excursion exists
  through the union of the family's excursions iff one exists through some single member's
  excursions.
* `union_exact_le`: in general, a route using at most `m` excursions exists through the pool iff
  one exists through the pool of some list of at most `m` members.  (`union_exact_one` is its
  `m = 1` case, with `m = 0` handled by nonemptiness.)
* `Correlated.two_not_exact`, `Correlated.not_exact_of_two_le`: the bound is sharp: for every
  `m ≥ 2`, the family `{σ₁, σ₂}` of `Correlated` has a pooled route with at most `m` excursions
  (it uses two) and no member has a route at all.

Here:

* `empty_family_boundary`: nonemptiness is needed for `union_exact_one`.
* `Correlated.no_pool_route_one`, `Correlated.one_excursion_example`: the correlated family at one
  excursion, on the negative and the positive side.
* `shareMsg_single_use`, `shareSurvivors_iff_single`, `shareMsg_two_not_exact`: the same shape for
  the set-valued message of §10.4: a use of the pooled message that consumes one witness is
  answered by one outside carrying that witness; a use consuming two witnesses is not.
-/

namespace Cascade.Research.RR14

open Cascade.Excursion

/-! ## Boundary: nonemptiness is needed -/

/-- With the empty family, a route using no excursion exists through the (empty) pool, while no
member exists to supply it. -/
theorem empty_family_boundary :
    RouteC (fun x y : Fin 2 => x = 0 ∧ y = 1) (pool (∅ : Set (Nat → Fin 2 → Fin 2 → Prop)))
        (· = 0) (· = 1) 1 1 ∧
      ¬ ∃ σ ∈ (∅ : Set (Nat → Fin 2 → Fin 2 → Prop)),
        RouteC (fun x y : Fin 2 => x = 0 ∧ y = 1) σ (· = 0) (· = 1) 1 1 :=
  ⟨⟨0, 1, 1, 0, rfl, rfl, le_refl _, le_refl _, Nat.zero_le _, .inStep ⟨rfl, rfl⟩ (.nil 1)⟩,
    fun ⟨_, h, _⟩ => h⟩

/-! ## The correlated family at one excursion -/

namespace Correlated
open Cascade.Excursion.Correlated

/-- Consistency with `union_exact_one`: the pool has no route `0 ⇝ 5` with at most one
excursion. -/
theorem no_pool_route_one : ¬ RouteC Ein (pool Fm) (· = 0) (· = 5) 10 1 := fun r =>
  no_member_route 1 ((union_exact_one ⟨σ₁, Or.inl rfl⟩).1 r)

/-- A hand example on the positive side: `0 → 1 ⇝ 2` uses one pooled excursion, and the member
`σ₁` supplies it. -/
theorem one_excursion_example :
    RouteC Ein (pool Fm) (· = 0) (· = 2) 2 1 ∧ RouteC Ein σ₁ (· = 0) (· = 2) 2 1 := by
  have e01 : Ein 0 1 := Or.inl ⟨rfl, rfl⟩
  have x12 : σ₁ 1 1 2 := ⟨rfl, rfl, rfl⟩
  have h2 : CSteps Ein σ₁ 0 0 2 2 := .nil 2
  have h1 : CSteps Ein σ₁ 1 1 1 2 := .exc x12 h2
  have h0 : CSteps Ein σ₁ 1 2 0 2 := .inStep e01 h1
  have r : RouteC Ein σ₁ (· = 0) (· = 2) 2 1 :=
    ⟨0, 2, 2, 1, rfl, rfl, by omega, le_refl _, le_refl _, h0⟩
  exact ⟨r.mono_exc (fun j x y h => ⟨σ₁, Or.inl rfl, h⟩), r⟩

end Correlated

/-! ## The set-valued message of §10.4 in the same shape -/

section Share
open Cascade.Assembly
variable {X Y W : Type} [DecidableEq W]

/-- **One outside, one witness.**  A use of the pooled message that consumes a single witness
(any predicate `P` of one witness) is answered by a single admitted outside carrying it. -/
theorem shareMsg_single_use (ys : List Y) (κ : Y → List W) (o : Y → Bool) (P : W → Prop) :
    (∃ w ∈ shareMsg ys κ o, P w) ↔ ∃ y ∈ ys, o y = true ∧ ∃ w ∈ κ y, P w := by
  simp only [mem_shareMsg]
  constructor
  · rintro ⟨w, ⟨y, hy, ho, hw⟩, hP⟩; exact ⟨y, hy, ho, w, hw, hP⟩
  · rintro ⟨y, hy, ho, w, hw, hP⟩; exact ⟨w, ⟨y, hy, ho, hw⟩, hP⟩

/-- `shareSurvivors_mem_iff` is the single-use case with `P w := w ∈ ι x`: an inside situation
survives iff one admitted outside shares one witness with it. -/
theorem shareSurvivors_iff_single (xs : List X) (ys : List Y) (ι : X → List W) (κ : Y → List W)
    (i : X → Bool) (o : Y → Bool) (x : X) :
    x ∈ shareSurvivors xs ys ι κ i o ↔
      x ∈ xs ∧ i x = true ∧ ∃ y ∈ ys, o y = true ∧ ∃ w ∈ κ y, w ∈ ι x := by
  have h := shareMsg_single_use ys κ o (fun w => w ∈ ι x)
  simp only [shareSurvivors, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨hx, hi, w, hw, hm⟩; exact ⟨hx, hi, h.1 ⟨w, hm, hw⟩⟩
  · rintro ⟨hx, hi, hr⟩
    obtain ⟨w, hm, hw⟩ := h.2 hr
    exact ⟨hx, hi, w, hw, hm⟩

/-- **Two witnesses: not exact.**  With the outsides `false`, `true` each carrying itself as its
only witness, the pooled message holds two distinct witnesses, while no single outside carries two
distinct witnesses. -/
theorem shareMsg_two_not_exact :
    (∃ w ∈ shareMsg [false, true] (fun y : Bool => [y]) (fun _ => true),
        ∃ w' ∈ shareMsg [false, true] (fun y : Bool => [y]) (fun _ => true), w ≠ w') ∧
      ¬ ∃ y ∈ [false, true], ∃ w ∈ [y], ∃ w' ∈ [y], w ≠ w' := by
  decide

end Share

end Cascade.Research.RR14
