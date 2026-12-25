import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Form.Splits.RelativeSplits


open Cascade.Choice.Transversal (Breaks)
open Cascade.Form.Splits.RelativeSplit.Bool3 (fin3_cases)


/-!
# Settling with chosen tests as hitting obstructions

The strategies are those of `Cascade.Settling`. A test `i` *breaks* a set `S` of cases
when it is non-constant on `S`. An *obstruction* (relative to access already held) is a nonempty
`Δ ⊆ Γ`, inseparable by the held tests, with no common acceptable response (`Δ ∉ mentionSome R`).

1. **Resumption as hitting** (`settleable_union_iff_hits`): with finite tests, adding a menu `B'`
   to held tests `A` makes `Γ` settleable at *some* allowance iff every obstruction relative to `A`
   is broken by a test of `B'`.
2. **Bounded allowance** (`Examples.SettleabilityBoundary`): on four cases with identity answers, tests `{0,1}`
   (two bits) settle in 2 readings (`settleable01_two`), but with 1 reading the menus that settle are exactly those
   containing the fully separating test `2` (`settleable_one_iff`); for no family of sets of cases are these the menus
   that break every member (`Describability.Examples.AllowanceMenus.not_describable`).
3. **Adaptive form** (`fillable_iff_splitOnRoute`): a question-tree skeleton can be given responses
   that settle `Γ` iff every obstruction-shaped set is split by some test on the route it itself
   follows. The non-adaptive skeleton "read the list `L`" recovers the transversal form
   (`fillable_readAll_iff`).

There is at least one response (`[Nonempty Y]`) in 1 and 3; with no responses and `Γ = ∅` the obstruction conditions
hold vacuously, though there may be no strategy (`BoundaryWitnesses.nonempty_response_needed`).
-/

namespace Cascade.Choice.Transversal.Allowance

open Settling _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}


/-! ## 1. Resumption as hitting -/

theorem settleable_union_iff_hits [DecidableEq ι] [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (A B' : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑(A ∪ B') : Set ι) n Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t (↑A : Set ι) Δ → Δ ∉ mentionSome R →
        ∃ i ∈ B', ∃ x ∈ Δ, ∃ x' ∈ Δ, t i x ≠ t i x' := by
  rw [settleable_iff_no_obstruction]
  constructor
  · intro h Δ hΔ hne hA hno
    by_contra hB
    push_neg at hB
    apply hno (h Δ hΔ hne ?_)
    intro i hi x hx x' hx'
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hi) with h1 | h1
    · exact hA i (Finset.mem_coe.2 h1) x hx x' hx'
    · exact hB i h1 x hx x' hx'
  · intro h Δ hΔ hne hsep
    by_contra hno
    obtain ⟨i, hi, x, hx, x', hx', hne'⟩ :=
      h Δ hΔ hne (fun i hi => hsep i (by simp [Finset.mem_coe.1 hi])) hno
    exact hne' (hsep i (by simp [hi]) x hx x' hx')

/-! ## 2. Bounded allowance -/

namespace Examples.SettleabilityBoundary

/-- Four cases; the acceptable response names the case. -/
def R (x y : Fin 4) : Prop := x = y

/-- Test `0`: "is `x < 2`?" (encoded `1`/`0`); test `1`: "is `x` odd?" (encoded `1`/`0`);
test `2`: reports `x` itself (fully separating). Common outcome type `Fin 4`. -/
def t (i : Fin 3) (x : Fin 4) : Fin 4 :=
  if i = 0 then (if x.val < 2 then 1 else 0)
  else if i = 1 then (if x.val % 2 = 1 then 1 else 0)
  else x

theorem t_two (x : Fin 4) : t 2 x = x := by fin_cases x <;> decide

theorem not_mem_of_two (S : Set (Fin 4)) {a b : Fin 4} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : S ∉ mentionSome R := by
  intro h
  obtain ⟨y, hy⟩ := (mem_mentionSome_iff R S).1 h
  exact hab (Eq.trans (hy a ha) (Eq.symm (hy b hb)))

/-- Decoding the two bits. -/
def dec (a b : Fin 4) : Fin 4 :=
  if a = 1 then (if b = 1 then 1 else 0) else (if b = 1 then 3 else 2)

theorem settleable01_two : Settleable R t ({0, 1} : Set (Fin 3)) 2 Set.univ := by
  refine ⟨.ask 0 (fun a => .ask 1 (fun b => .done (dec a b))),
    ⟨by simp, fun a => ⟨by simp, fun b => trivial⟩⟩, ?_⟩
  intro a b x hx
  obtain ⟨⟨-, rfl⟩, rfl⟩ := hx
  show x = dec (t 0 x) (t 1 x)
  fin_cases x <;> decide

theorem settleable2_one : Settleable R t ({2} : Set (Fin 3)) 1 Set.univ := by
  refine ⟨.ask 2 (fun o => .done o), ⟨rfl, fun _ => trivial⟩, ?_⟩
  intro o x hx
  obtain ⟨-, h⟩ := hx
  show x = o
  rw [← h, t_two]

theorem settleable_one_iff (J : Set (Fin 3)) : Settleable R t J 1 Set.univ ↔ 2 ∈ J := by
  constructor
  · intro h
    rcases (settleable_succ_iff R t _ 0 _).1 h with hm | ⟨i, hi, hc⟩
    · exact absurd hm (not_mem_of_two Set.univ (Set.mem_univ 0) (Set.mem_univ 1) (by decide))
    · simp only [settleable_zero_iff] at hc
      rcases fin3_cases i with rfl | rfl | rfl
      · exact absurd (hc 1) (not_mem_of_two (cell t Set.univ 0 1) (a := 0) (b := 1)
          ⟨Set.mem_univ _, by decide⟩ ⟨Set.mem_univ _, by decide⟩ (by decide))
      · exact absurd (hc 0) (not_mem_of_two (cell t Set.univ 1 0) (a := 0) (b := 2)
          ⟨Set.mem_univ _, by decide⟩ ⟨Set.mem_univ _, by decide⟩ (by decide))
      · exact hi
  · intro h
    exact settleable_mono R t (Set.singleton_subset_iff.2 h) le_rfl subset_rfl settleable2_one

end Examples.SettleabilityBoundary

/-! ## 3. Adaptive form: obstructions split on their own route -/

/-- The question-tree skeleton of a strategy: forget the responses. -/
def shape : Tree ι O Y → Tree ι O Unit
  | .done _ => .done ()
  | .ask i k => .ask i (fun o => shape (k o))

/-- `S` is split on its own route through skeleton `τ`: following `τ` while every test so far is
constant on `S`, some test reached breaks `S` (before a leaf). -/
def splitOnRoute (t : ι → X → O) : Tree ι O Unit → Set X → Prop
  | .done _, _ => False
  | .ask i k, S => Breaks t i S ∨ ∀ o, (∀ x ∈ S, t i x = o) → splitOnRoute t (k o) S

theorem splitOnRoute_of_settles (R : X → Y → Prop) (t : ι → X → O) (σ : Tree ι O Y) :
    ∀ (Γ : Set X), settles R t σ Γ → ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R →
      splitOnRoute t (shape σ) S := by
  induction σ with
  | done y =>
    intro Γ hs S hS _ hno
    exact hno ⟨y, fun x hx => hs x (hS hx)⟩
  | ask i k ih =>
    intro Γ hs S hS hne hno
    simp only [shape, splitOnRoute]
    right
    intro o ho
    exact ih o _ (hs o) S (fun x hx => (⟨hS hx, ho x hx⟩ : x ∈ Γ ∧ t i x = o)) hne hno

theorem fillable_iff_splitOnRoute [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (τ : Tree ι O Unit) (Γ : Set X) :
    (∃ σ : Tree ι O Y, shape σ = τ ∧ settles R t σ Γ) ↔
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → splitOnRoute t τ S := by
  constructor
  · rintro ⟨σ, rfl, hs⟩
    exact splitOnRoute_of_settles R t σ Γ hs
  · induction τ generalizing Γ with
    | done u =>
      intro h
      cases u
      rcases Γ.eq_empty_or_nonempty with he | hne
      · exact ⟨.done (Classical.arbitrary Y), rfl, fun x hx => by rw [he] at hx; exact hx.elim⟩
      · have hm : Γ ∈ mentionSome R := by
          by_contra hno
          simpa [splitOnRoute] using h Γ subset_rfl hne hno
        obtain ⟨y, hy⟩ := (mem_mentionSome_iff R Γ).1 hm
        exact ⟨.done y, rfl, hy⟩
    | ask i k ih =>
      intro h
      have hk : ∀ o, ∃ σ : Tree ι O Y, shape σ = k o ∧ settles R t σ (cell t Γ i o) := by
        intro o
        apply ih o
        intro S hS hne hno
        have hsp := h S (fun x hx => (hS hx).1) hne hno
        simp only [splitOnRoute] at hsp
        rcases hsp with ⟨x, hx, x', hx', hxx⟩ | hall
        · exact absurd (((hS hx).2).trans ((hS hx').2).symm) hxx
        · exact hall o (fun x hx => (hS hx).2)
      choose σ hσ using hk
      refine ⟨.ask i σ, ?_, fun o => (hσ o).2⟩
      show (.ask i fun o => shape (σ o) : Tree ι O Unit) = .ask i k
      congr 1
      funext o
      exact (hσ o).1

/-- The non-adaptive skeleton: read the tests of `L` in order, whatever the outcomes. -/
abbrev readAll (L : List ι) : Tree ι O Unit :=
  Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.ofList L fun _ => ()

theorem splitOnRoute_readAll (t : ι → X → O) (L : List ι) (S : Set X) (hne : S.Nonempty) :
    splitOnRoute t (readAll L) S ↔ ∃ i ∈ L, Breaks t i S := by
  induction L with
  | nil => simp [Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.ofList, splitOnRoute]
  | cons i L ih =>
    simp only [Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.ofList, splitOnRoute]
    constructor
    · intro h
      by_cases hb : Breaks t i S
      · exact ⟨i, List.mem_cons_self, hb⟩
      · rcases h with hb' | hall
        · exact absurd hb' hb
        obtain ⟨x0, hx0⟩ := hne
        have hc : ∀ x ∈ S, t i x = t i x0 := by
          intro x hx
          by_contra hxx
          exact hb ⟨x, hx, x0, hx0, hxx⟩
        obtain ⟨j, hj, hbj⟩ := ih.1 (hall (t i x0) hc)
        exact ⟨j, List.mem_cons_of_mem _ hj, hbj⟩
    · rintro ⟨j, hj, hb⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Or.inl hb
      · exact Or.inr (fun _ _ => ih.2 ⟨j, hj, hb⟩)

theorem fillable_readAll_iff [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (L : List ι)
    (Γ : Set X) :
    (∃ σ : Tree ι O Y, shape σ = readAll L ∧ settles R t σ Γ) ↔
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → ∃ i ∈ L, Breaks t i S := by
  rw [fillable_iff_splitOnRoute]
  exact ⟨fun h S hS hne hno => (splitOnRoute_readAll t L S hne).1 (h S hS hne hno),
    fun h S hS hne hno => (splitOnRoute_readAll t L S hne).2 (h S hS hne hno)⟩

theorem within_of_shape_readAll : ∀ (L : List ι) (σ : Tree ι O Y), shape σ = readAll L →
    σ.Within {i | i ∈ L} L.length
  | [], .done _, _ => trivial
  | [], .ask _ _, h => by simp [shape, Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.ofList] at h
  | _ :: _, .done _, h => by simp [shape, Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.ofList] at h
  | j :: L, .ask i k, h => by
      simp only [shape, Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.ofList,
        Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.ask.injEq] at h
      obtain ⟨rfl, hk⟩ := h
      refine ⟨List.mem_cons_self, fun o => ?_⟩
      have := within_of_shape_readAll L (k o) (congrFun hk o)
      exact within_mono (fun x hx => List.mem_cons_of_mem _ hx) (k o) le_rfl this

end Cascade.Choice.Transversal.Allowance
