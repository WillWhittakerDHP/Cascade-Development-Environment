import CascadeMemory.Agreement.ProfileTests.ClosedFamilies
import CascadeMemory.FutureTests.Calculus.AdmissionTests
import CascadeMemory.FutureTests.Calculus.Interface

/-!
# When the greatest reconstruction is the topological closure

For any tests `S`, the hull over `S` contains the closure in the topology they generate (`closure_subset_hull`), and
that closure is the hull over their finite intersections, which are the tests on which nonemptiness after admissions of
members of `S` depends (`closure_eq_hull_admit`, `mem_tests_admit_iff`).  The hull over `S` itself is the closure, for
every family, exactly when each finite intersection of tests, the whole set included, is a union of tests
(`hull_eq_closure_iff`), and it is the closure of no topology otherwise (`exists_hull_eq_closure_iff`).
Closure of `S` under
intersection, with the whole set in `S`, suffices for this (`hull_eq_closure`) and is not necessary: the finite-window
cells reconstruct the closure in the product of discrete topologies (`hull_windows_eq_closure`), although two of them
may be disjoint and the empty set is not one of them.  So from the sequences of finite support finite windows
reconstruct every sequence (`hull_windows_finite_support`).

The cells of the Boolean square (`squareTests`: each coordinate read by itself) are not closed under binary
intersection.  The hull of the agreement family `{00, 11}` over them contains `01`, which is not in the closure of the
family, since `{01} = {p.1 = false} ∩ {p.2 = true}` is open (`HullClosureGap.hull_ne_closure_square`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

open TopologicalSpace (generateFrom)

variable {X : Type*}

theorem closure_subset_hull (S : Set (Set X)) (D : Set X) :
    let t : TopologicalSpace X := generateFrom S
    closure D ⊆ hull S D := by
  intro t x hx T hT hxT
  obtain ⟨y, hyT, hy⟩ :=
    (mem_closure_iff.mp hx) T (TopologicalSpace.GenerateOpen.basic _ hT) hxT
  exact ⟨y, hy, hyT⟩

theorem closure_eq_hull_admit (S : Set (Set X)) (D : Set X) :
    let t : TopologicalSpace X := generateFrom S
    closure D = hull (Tests Admit {Set.univ} {w | ∀ A ∈ w, A ∈ S}) D := by
  intro t
  ext x
  rw [(TopologicalSpace.isTopologicalBasis_of_subbasis rfl).mem_closure_iff]
  constructor
  · intro h T hT hx
    obtain ⟨_, rfl, F, hF, rfl⟩ := (mem_tests_admit_iff _ _ _).1 hT
    obtain ⟨y, hy, hD⟩ := h _ ⟨F, ⟨F.finite_toSet, hF⟩, rfl⟩ hx.2
    exact ⟨y, hD, trivial, hy⟩
  · rintro h _ ⟨F, ⟨hf, hF⟩, rfl⟩ hx
    obtain ⟨y, hD, -, hy⟩ := h _ ((mem_tests_admit_iff _ _ _).2 ⟨_, rfl, hf.toFinset, by simpa, rfl⟩)
      ⟨trivial, by simpa using hx⟩
    exact ⟨y, by simpa using hy, hD⟩

theorem hull_eq_closure_iff (S : Set (Set X)) :
    let t : TopologicalSpace X := generateFrom S
    (∀ D, hull S D = closure D) ↔ ∀ F ⊆ S, F.Finite → Covered S (⋂₀ F) := by
  intro t
  constructor
  · intro h F hF hf x hx
    by_contra hn
    have hc : x ∈ closure (⋂₀ F)ᶜ := h _ ▸ fun T hT hxT => by
      obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 fun hs => hn ⟨T, hT, hxT, hs⟩
      exact ⟨y, hy', hy⟩
    have ho : IsOpen (⋂₀ F) := hf.isOpen_sInter fun T hT => .basic T (hF hT)
    exact (ho.isClosed_compl.closure_eq ▸ hc) hx
  · refine fun h D => Set.Subset.antisymm (fun x hx => ?_) (closure_subset_hull S D)
    rw [(TopologicalSpace.isTopologicalBasis_of_subbasis rfl).mem_closure_iff]
    rintro _ ⟨F, ⟨hf, hF⟩, rfl⟩ hxF
    obtain ⟨T, hT, hxT, hs⟩ := h F hF hf x hxF
    obtain ⟨y, hy, hyT⟩ := hx T hT hxT
    exact ⟨y, hs hyT, hy⟩

theorem exists_hull_eq_closure_iff (S : Set (Set X)) :
    (∃ t : TopologicalSpace X, ∀ D, hull S D = @closure X t D) ↔ ∀ F ⊆ S, F.Finite → Covered S (⋂₀ F) := by
  refine Iff.trans ⟨fun ⟨t, h⟩ D => ?_, fun h => ⟨generateFrom S, h⟩⟩ (hull_eq_closure_iff S)
  refine Set.Subset.antisymm ?_ (closure_subset_hull S D)
  have le : t ≤ generateFrom S := le_generateFrom fun T hT => by
    refine (@isClosed_compl_iff X t T).1 (@isClosed_of_closure_subset X t _ (h _ ▸ fun x hx hxT => ?_))
    obtain ⟨y, hy, hy'⟩ := hx T hT hxT
    exact hy hy'
  rw [h]
  exact closure.mono le

theorem hull_eq_closure (S : Set (Set X)) (huniv : Set.univ ∈ S)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, T ∩ U ∈ S) (D : Set X) :
    let t : TopologicalSpace X := generateFrom S
    hull S D = closure D := by
  intro t
  refine (hull_eq_closure_iff S).2 (fun F hF hf => covered_self S _ ?_) D
  induction F, hf using Set.Finite.induction_on with
  | empty => simpa
  | insert _ _ ih =>
    rw [Set.sInter_insert]
    exact hinter _ (hF (Set.mem_insert ..)) _ (ih ((Set.subset_insert ..).trans hF))

theorem hull_windows_eq_closure {I : Type} {A : I → Type} [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    (D : Set (∀ i, A i)) :
    hull {T | ∃ (s : Finset I) (x : ∀ i, A i), T = {y | ∀ i ∈ s, x i = y i}} D = closure D := by
  rw [← Agreement.ProfileTests.hull_finite_eq_closure]
  ext x
  constructor
  · exact fun h s => h _ ⟨s, x, rfl⟩ fun _ _ => rfl
  · rintro h _ ⟨s, z, rfl⟩ hx
    obtain ⟨y, hy, e⟩ := h s
    exact ⟨y, hy, fun i hi => (hx i hi).trans (e i hi)⟩

theorem hull_windows_finite_support :
    hull {T | ∃ (s : Finset ℕ) (x : ℕ → Bool), T = {y | ∀ i ∈ s, x i = y i}} {y : ℕ → Bool | {i | y i = true}.Finite} =
      Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  rintro _ ⟨s, z, rfl⟩ -
  exact ⟨fun i => decide (i ∈ s) && z i, s.finite_toSet.subset fun i hi => by simp_all, fun i hi => by simp [hi]⟩

/-! ## The hull over local cells -/

namespace HullClosureGap

def agree : Set (Bool × Bool) := {(false, false), (true, true)}

theorem mem_hull_square : ((false, true) : Bool × Bool) ∈ hull squareTests agree := by
  intro T hT hx
  simp only [squareTests, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · simp at hx
  · exact ⟨(false, false), by simp [agree], rfl⟩
  · exact ⟨(true, true), by simp [agree], rfl⟩
  · simp at hx

theorem not_mem_closure_square :
    let t : TopologicalSpace (Bool × Bool) := generateFrom squareTests
    (false, true) ∉ closure agree := by
  intro t
  have o1 : IsOpen {p : Bool × Bool | p.1 = false} :=
    TopologicalSpace.GenerateOpen.basic _ (by simp [squareTests])
  have o2 : IsOpen {p : Bool × Bool | p.2 = true} :=
    TopologicalSpace.GenerateOpen.basic _ (by simp [squareTests])
  rw [mem_closure_iff]
  intro h
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := h _ (o1.inter o2) ⟨rfl, rfl⟩
  simp only [agree, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · simp at hy2
  · simp at hy1

theorem hull_ne_closure_square :
    let t : TopologicalSpace (Bool × Bool) := generateFrom squareTests
    hull squareTests agree ≠ closure agree :=
  fun h => not_mem_closure_square (h ▸ mem_hull_square)

end HullClosureGap

end Cascade.FutureTests.Calculus
