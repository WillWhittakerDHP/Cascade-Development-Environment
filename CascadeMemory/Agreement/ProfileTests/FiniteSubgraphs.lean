import CascadeMemory.Agreement.ProfileTests.ClosedFamilies
import CascadeMemory.Excursion.Hiding.PortTesting

/-!
# Route tests of a graph and of its finite subgraphs

A walk uses finitely many passages, so any finite list of route tests, in whatever contexts, is answered by one finite
subgraph of a part exactly as by the part (`record_mem_closure`).  Adjoining the part to its finite subgraphs then
changes no finite joint answer field (`field_insert_eq_iff`), though it can add a complete record: on the infinite
star every finite subgraph misses some leaf (`infiniteStar_record`).
-/
set_option autoImplicit false

namespace Cascade.Agreement.ProfileTests
open Set Excursion Excursion.Hiding.Passage

variable {V : Type}

/-- A static existential route test: a context, two endpoint sets and the admitted lengths.  Lengths `{k}` give
`ExactRoute`, lengths from `1` to `ℓ` give `RouteW`, and all positive lengths give `Reach`. -/
structure RouteTest (V : Type) where
  ctx : WRel V
  source : V → Prop
  target : V → Prop
  lengths : Set ℕ

/-- Some walk through the context and the part joins the endpoint sets with an admitted length. -/
def RouteTest.Holds (t : RouteTest V) (P : WRel V) : Prop :=
  ∃ a c k, t.source a ∧ t.target c ∧ k ∈ t.lengths ∧ WSteps (union t.ctx P) k a c

open Classical in
/-- The complete record of a part: its answer to every route test. -/
noncomputable def record (P : WRel V) : RouteTest V → Bool := fun t => decide (t.Holds P)

/-- The parts with finitely many passages, all of them passages of `P`. -/
def finiteSubgraphs (P : WRel V) : Set (WRel V) :=
  {F | {e : ℕ × V × V | F e.1 e.2.1 e.2.2}.Finite ∧ ∀ j x y, F j x y → P j x y}

theorem RouteTest.Holds.mono {t : RouteTest V} {F P : WRel V} (h : ∀ j x y, F j x y → P j x y) :
    t.Holds F → t.Holds P :=
  fun ⟨a, c, k, ha, hc, hk, w⟩ => ⟨a, c, k, ha, hc, hk, w.mono fun j x y => Or.imp_right (h j x y)⟩

theorem union_mem_finiteSubgraphs {P F G : WRel V} (hF : F ∈ finiteSubgraphs P) (hG : G ∈ finiteSubgraphs P) :
    union F G ∈ finiteSubgraphs P :=
  ⟨hF.1.union hG.1, fun j x y h => h.elim (hF.2 j x y) (hG.2 j x y)⟩

theorem exists_finite_walk {C P : WRel V} {k : ℕ} {a b : V} (w : WSteps (union C P) k a b) :
    ∃ F ∈ finiteSubgraphs P, WSteps (union C F) k a b := by
  induction w with
  | nil a => exact ⟨fun _ _ _ => False, ⟨by simp, fun _ _ _ => False.elim⟩, .nil a⟩
  | @cons j k a m b h _ ih =>
    obtain ⟨F, hF, w⟩ := ih
    rcases h with h | h
    · exact ⟨F, hF, .cons (.inl h) w⟩
    · refine ⟨_, union_mem_finiteSubgraphs (F := fun i x y => (i, x, y) = (j, a, m)) ⟨?_, ?_⟩ hF,
        .cons (.inr (.inl rfl)) (w.mono fun _ _ _ => Or.imp_right .inr)⟩
      · exact finite_singleton (j, a, m)
      · rintro _ _ _ ⟨⟩
        exact h

theorem record_mem_closure (P : WRel V) : record P ∈ closure (record '' finiteSubgraphs P) := by
  classical
  rw [← hull_finite_eq_closure]
  intro s
  suffices ∃ F ∈ finiteSubgraphs P, ∀ t ∈ s, t.Holds P → t.Holds F by
    obtain ⟨F, hF, h⟩ := this
    exact ⟨_, ⟨F, hF, rfl⟩, fun t ht => decide_eq_decide.2 ⟨h t ht, .mono hF.2⟩⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ => False, ⟨by simp, fun _ _ _ => False.elim⟩, by simp⟩
  | insert t s _ ih =>
    obtain ⟨F, hF, h⟩ := ih
    by_cases ht : t.Holds P
    · obtain ⟨a, c, k, ha, hc, hk, w⟩ := ht
      obtain ⟨G, hG, w⟩ := exists_finite_walk w
      refine ⟨_, union_mem_finiteSubgraphs hG hF, fun u hu hP => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact .mono (fun _ _ _ => .inl) ⟨a, c, k, ha, hc, hk, w⟩
      · exact .mono (fun _ _ _ => .inr) (h u hu hP)
    · exact ⟨F, hF, fun u hu hP => (Finset.mem_insert.1 hu).elim (fun e => absurd (e ▸ hP) ht) (h u · hP)⟩

/-- The unit-cost star from the port `none` to the ports `some i`. -/
def infiniteStar : WRel (Option ℕ) := unit fun x y => x = none ∧ y ≠ none

/-- In the empty context, is `some i` reached from `none`? -/
def probe (i : ℕ) : RouteTest (Option ℕ) := ⟨fun _ _ _ => False, (· = none), (· = some i), Ici 1⟩

theorem infiniteStar_record : (∀ i, record infiniteStar (probe i) = true) ∧
    ∀ r ∈ record '' finiteSubgraphs infiniteStar, ∃ i, r (probe i) = false := by
  classical
  refine ⟨fun i => decide_eq_true ?_, ?_⟩
  · exact ⟨_, _, 1, rfl, rfl, le_refl 1, .cons (.inr ⟨rfl, rfl, by simp⟩) (.nil _)⟩
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨i, hi⟩ := ((hF.1.image fun e => e.2.2).preimage (Option.some_injective ℕ).injOn).exists_notMem
  refine ⟨i, decide_eq_false ?_⟩
  rintro ⟨_, _, k, rfl, rfl, -, w⟩
  cases w with
  | @cons j _ _ m _ h w =>
    have h := h.resolve_left id
    cases w with
    | nil => exact hi ⟨(_, _, _), h, rfl⟩
    | cons h' _ => exact (hF.2 _ _ _ h).2.2 (hF.2 _ _ _ (h'.resolve_left id)).2.1

end Cascade.Agreement.ProfileTests
