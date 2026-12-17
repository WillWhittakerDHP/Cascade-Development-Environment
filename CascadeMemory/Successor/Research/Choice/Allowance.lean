import Research.A009.Characterize
import Research.Choice.Transversal
import Research.RelativeSplitThreeCoords
import Research.Choice.Describable

open B050.Remedy (cell)


open Choice.Transversal (Breaks)
open RelativeSplit.Bool3 (fin3_cases)


/-!
# B011 — choosing tests: sufficiency as hitting obstructions, and where that reading stops

Built on A009's settling strategies (`A009.Settle`). A test `i` *breaks* a set `S` of cases when it
is non-constant on `S`. An *obstruction* (relative to access already held) is a nonempty `Δ ⊆ Γ`,
inseparable by the held tests, with no common acceptable response (`Δ ∉ mentionSome R`).

1. **Resumption as hitting** (`settleable_union_iff_hits`): with finite tests, adding a menu `B'`
   to held tests `A` makes `Γ` settleable at *some* allowance iff every obstruction relative to `A`
   is broken by a test of `B'`.
2. **Bounded allowance is not hitting over obstructions** (`Example`): on four cases with
   identity answers, tests `{0,1}` (two bits) break every obstruction and settle in 2 readings,
   but with 1 reading the sufficient menus are exactly those containing the fully separating test
   `2`; no family of sets has `{J | 2 ∈ J}` as its family of hitting menus.
3. **Adaptive form** (`fillable_iff_splitOnRoute`): a question-tree skeleton can be given responses
   that settle `Γ` iff every obstruction-shaped set is split by some test on the route it itself
   follows. The non-adaptive skeleton "read the list `L`" recovers the transversal form
   (`fillable_readAll_iff`).
-/

namespace Choice.Allowance

open A009.Settle Inquiry.Resolution

variable {X Y ι O : Type}


theorem inseparable_iff_not_breaks (t : ι → X → O) (A : Set ι) (Δ : Set X) :
    Inseparable t A Δ ↔ ∀ i ∈ A, ¬ Breaks t i Δ := by
  unfold A009.Settle.Inseparable Breaks
  constructor
  · rintro h i hi ⟨x, hx, x', hx', hne⟩
    exact hne (h i hi x hx x' hx')
  · intro h i hi x hx x' hx'
    by_contra hne
    exact h i hi ⟨x, hx, x', hx', hne⟩

/-! ## 1. Resumption as hitting -/

/-- **Resumption as hitting.** With held tests `A` and a further menu `B'` (both finite), some
allowance settles `Γ` with tests from `A ∪ B'` iff every obstruction relative to `A` (a nonempty
part of `Γ`, not split by any test of `A`, with no common acceptable response) is broken by some
test of `B'`. Corollary of `A009.Settle.settleable_iff_no_obstruction`. -/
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

/-- The `A = ∅` case: a finite menu `B'` suffices at some allowance iff it breaks every nonempty
`Δ ⊆ Γ` with no common acceptable response. -/
theorem settleable_iff_hits [DecidableEq ι] [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (B' : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑B' : Set ι) n Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Δ ∉ mentionSome R → ∃ i ∈ B', Breaks t i Δ := by
  have h := settleable_union_iff_hits R t ∅ B' Γ
  rw [Finset.empty_union] at h
  rw [h]
  refine ⟨fun h Δ hΔ hne hno => h Δ hΔ hne ?_ hno, fun h Δ hΔ hne _ hno => h Δ hΔ hne hno⟩
  intro i hi
  simp at hi

/-- Sufficient menus form an upper set, at every allowance (from `settleable_mono`). -/
theorem isUpperSet_settleable (R : X → Y → Prop) (t : ι → X → O) (n : ℕ) (Γ : Set X) :
    IsUpperSet {A : Set ι | Settleable R t A n Γ} :=
  fun _ _ hAA' hA => settleable_mono R t hAA' le_rfl subset_rfl hA

/-! ## 2. Bounded allowance: hitting, but not over obstructions -/

namespace Example

/-- Four cases; the acceptable response names the case. -/
def R (x y : Fin 4) : Prop := x = y


theorem t_two (x : Fin 4) : Choice.Describability.AllowanceExample.tAl 2 x = x := by fin_cases x <;> decide


/-- Tests `0` and `1` jointly separate all four cases. -/
theorem sep01 : ∀ a b : Fin 4, a ≠ b → Choice.Describability.AllowanceExample.tAl 0 a ≠ Choice.Describability.AllowanceExample.tAl 0 b ∨ Choice.Describability.AllowanceExample.tAl 1 a ≠ Choice.Describability.AllowanceExample.tAl 1 b := by decide

theorem not_mem_of_two (S : Set (Fin 4)) {a b : Fin 4} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : S ∉ mentionSome R := by
  intro h
  obtain ⟨y, hy⟩ := (mem_mentionSome_iff R S).1 h
  exact hab (Eq.trans (hy a ha) (Eq.symm (hy b hb)))

theorem two_of_not_mem (S : Set (Fin 4)) (h : S ∉ mentionSome R) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  by_contra hc
  push_neg at hc
  apply h
  rw [mem_mentionSome_iff]
  rcases S.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · exact ⟨0, fun x hx => by rw [he] at hx; exact hx.elim⟩
  · exact ⟨a, fun x hx => (hc x hx a ha : x = a)⟩

/-- Whatever breaks a set, test `0` or test `1` also breaks it. -/
theorem breaks01_of_breaks {i : Fin 3} {S : Set (Fin 4)} (h : Breaks Choice.Describability.AllowanceExample.tAl i S) :
    Breaks Choice.Describability.AllowanceExample.tAl 0 S ∨ Breaks Choice.Describability.AllowanceExample.tAl 1 S := by
  obtain ⟨x, hx, x', hx', hne⟩ := h
  have hxx : x ≠ x' := fun he => hne (by rw [he])
  rcases sep01 x x' hxx with h0 | h1
  · exact Or.inl ⟨x, hx, x', hx', h0⟩
  · exact Or.inr ⟨x, hx, x', hx', h1⟩

/-- **(a)** `{0,1}` breaks every set with no common acceptable response (every set with two
points), hence every obstruction. -/
theorem breaks01 (Δ : Set (Fin 4)) (h : Δ ∉ mentionSome R) :
    ∃ i ∈ ({0, 1} : Finset (Fin 3)), Breaks Choice.Describability.AllowanceExample.tAl i Δ := by
  obtain ⟨a, ha, b, hb, hab⟩ := two_of_not_mem Δ h
  rcases sep01 a b hab with h0 | h1
  · exact ⟨0, by decide, a, ha, b, hb, h0⟩
  · exact ⟨1, by decide, a, ha, b, hb, h1⟩

/-- **(a)** through target 1: hitting every obstruction gives settleability at some allowance. -/
theorem exists_settleable01 :
    ∃ n, Settleable R Choice.Describability.AllowanceExample.tAl (↑({0, 1} : Finset (Fin 3)) : Set (Fin 3)) n Set.univ :=
  (settleable_iff_hits R Choice.Describability.AllowanceExample.tAl {0, 1} Set.univ).2 (fun Δ _ _ hno => breaks01 Δ hno)

/-- Decoding the two bits. -/
def dec (a b : Fin 4) : Fin 4 :=
  if a = 1 then (if b = 1 then 1 else 0) else (if b = 1 then 3 else 2)

/-- **(a)** Concretely, two readings from `{0,1}` settle. -/
theorem settleable01_two : Settleable R Choice.Describability.AllowanceExample.tAl ({0, 1} : Set (Fin 3)) 2 Set.univ := by
  refine ⟨.ask 0 (fun a => .ask 1 (fun b => .stop (dec a b))),
    ⟨by simp, fun a => ⟨by simp, fun b => trivial⟩⟩, ?_⟩
  intro a b x hx
  obtain ⟨⟨-, rfl⟩, rfl⟩ := hx
  show x = dec (Choice.Describability.AllowanceExample.tAl 0 x) (Choice.Describability.AllowanceExample.tAl 1 x)
  fin_cases x <;> decide

/-- **(b)** One reading from `{0,1}` does not settle. -/
theorem not_settleable01_one : ¬ Settleable R Choice.Describability.AllowanceExample.tAl ({0, 1} : Set (Fin 3)) 1 Set.univ := by
  intro h
  rcases (settleable_succ_iff R Choice.Describability.AllowanceExample.tAl _ 0 _).1 h with hm | ⟨i, hi, hc⟩
  · exact not_mem_of_two Set.univ (Set.mem_univ 0) (Set.mem_univ 1) (by decide) hm
  · simp only [settleable_zero_iff] at hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact not_mem_of_two (cell Choice.Describability.AllowanceExample.tAl Set.univ 0 1) (a := 0) (b := 1)
        ⟨Set.mem_univ _, by decide⟩ ⟨Set.mem_univ _, by decide⟩ (by decide) (hc 1)
    · exact not_mem_of_two (cell Choice.Describability.AllowanceExample.tAl Set.univ 1 0) (a := 0) (b := 2)
        ⟨Set.mem_univ _, by decide⟩ ⟨Set.mem_univ _, by decide⟩ (by decide) (hc 0)

/-- **(b)** One reading of the fully separating test settles. -/
theorem settleable2_one : Settleable R Choice.Describability.AllowanceExample.tAl ({2} : Set (Fin 3)) 1 Set.univ := by
  refine ⟨.ask 2 (fun o => .stop o), ⟨rfl, fun _ => trivial⟩, ?_⟩
  intro o x hx
  obtain ⟨-, h⟩ := hx
  show x = o
  rw [← h, t_two]

/-- **(c)** With one reading, a menu suffices iff it contains test `2`. -/
theorem settleable_one_iff (J : Set (Fin 3)) : Settleable R Choice.Describability.AllowanceExample.tAl J 1 Set.univ ↔ 2 ∈ J := by
  constructor
  · intro h
    rcases (settleable_succ_iff R Choice.Describability.AllowanceExample.tAl _ 0 _).1 h with hm | ⟨i, hi, hc⟩
    · exact absurd hm (not_mem_of_two Set.univ (Set.mem_univ 0) (Set.mem_univ 1) (by decide))
    · simp only [settleable_zero_iff] at hc
      rcases fin3_cases i with rfl | rfl | rfl
      · exact absurd (hc 1) (not_mem_of_two (cell Choice.Describability.AllowanceExample.tAl Set.univ 0 1) (a := 0) (b := 1)
          ⟨Set.mem_univ _, by decide⟩ ⟨Set.mem_univ _, by decide⟩ (by decide))
      · exact absurd (hc 0) (not_mem_of_two (cell Choice.Describability.AllowanceExample.tAl Set.univ 1 0) (a := 0) (b := 2)
          ⟨Set.mem_univ _, by decide⟩ ⟨Set.mem_univ _, by decide⟩ (by decide))
      · exact hi
  · intro h
    exact settleable_mono R Choice.Describability.AllowanceExample.tAl (Set.singleton_subset_iff.2 h) le_rfl subset_rfl settleable2_one

/-- **(c)** No set `S` of cases is broken by exactly test `2`. -/
theorem no_edge_set : ¬ ∃ S : Set (Fin 4), ∀ i, Breaks Choice.Describability.AllowanceExample.tAl i S ↔ i = 2 := by
  rintro ⟨S, hS⟩
  rcases breaks01_of_breaks ((hS 2).2 rfl) with h0 | h1
  · exact absurd ((hS 0).1 h0) (by decide)
  · exact absurd ((hS 1).1 h1) (by decide)

/-- **(c)** Stronger: no family `𝒮` of sets of cases (obstructions or not) has as its hitting
menus (menus containing, for each member, a test breaking it) exactly the one-reading sufficient
menus `{J | 2 ∈ J}`. So the one-reading sufficiency upper set is not a hitting problem over any
family of sets broken by tests. -/
theorem no_obstruction_family :
    ¬ ∃ 𝒮 : Set (Set (Fin 4)), ∀ J : Set (Fin 3),
      (∀ S ∈ 𝒮, ∃ i ∈ J, Breaks Choice.Describability.AllowanceExample.tAl i S) ↔ Settleable R Choice.Describability.AllowanceExample.tAl J 1 Set.univ := by
  rintro ⟨𝒮, h𝒮⟩
  have h2 := (h𝒮 {2}).2 settleable2_one
  apply not_settleable01_one
  refine (h𝒮 {0, 1}).1 (fun S hS => ?_)
  obtain ⟨i, -, hb⟩ := h2 S hS
  rcases breaks01_of_breaks hb with h0 | h1
  · exact ⟨0, by simp, h0⟩
  · exact ⟨1, by simp, h1⟩

end Example

/-! ## 3. Adaptive form: obstructions split on their own route -/

/-- The question-tree skeleton of a strategy: forget the responses. -/
def shape : Strat ι O Y → Strat ι O Unit
  | .stop _ => .stop ()
  | .ask i k => .ask i (fun o => shape (k o))

/-- `S` is split on its own route through skeleton `τ`: following `τ` while every test so far is
constant on `S`, some test reached breaks `S` (before a leaf). -/
def splitOnRoute (t : ι → X → O) : Strat ι O Unit → Set X → Prop
  | .stop _, _ => False
  | .ask i k, S => Breaks t i S ∨ ∀ o, (∀ x ∈ S, t i x = o) → splitOnRoute t (k o) S

theorem splitOnRoute_of_settles (R : X → Y → Prop) (t : ι → X → O) (σ : Strat ι O Y) :
    ∀ (Γ : Set X), settles R t σ Γ → ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R →
      splitOnRoute t (shape σ) S := by
  induction σ with
  | stop y =>
    intro Γ hs S hS _ hno
    exact hno ⟨y, fun x hx => hs x (hS hx)⟩
  | ask i k ih =>
    intro Γ hs S hS hne hno
    simp only [shape, splitOnRoute]
    right
    intro o ho
    exact ih o _ (hs o) S (fun x hx => (⟨hS hx, ho x hx⟩ : x ∈ Γ ∧ t i x = o)) hne hno

theorem fill_of_splitOnRoute [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (τ : Strat ι O Unit) : ∀ (Γ : Set X),
      (∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → splitOnRoute t τ S) →
      ∃ σ : Strat ι O Y, shape σ = τ ∧ settles R t σ Γ := by
  induction τ with
  | stop u =>
    intro Γ h
    cases u
    rcases Γ.eq_empty_or_nonempty with he | hne
    · exact ⟨.stop (Classical.arbitrary Y), rfl, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · have hm : Γ ∈ mentionSome R := by
        by_contra hno
        simpa [splitOnRoute] using h Γ subset_rfl hne hno
      obtain ⟨y, hy⟩ := (mem_mentionSome_iff R Γ).1 hm
      exact ⟨.stop y, rfl, hy⟩
  | ask i k ih =>
    intro Γ h
    have hk : ∀ o, ∃ σ : Strat ι O Y, shape σ = k o ∧ settles R t σ (cell t Γ i o) := by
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
    show Strat.ask i (fun o => shape (σ o)) = Strat.ask i k
    congr 1
    funext o
    exact (hσ o).1

/-- **Adaptive form.** A question-tree skeleton `τ` can be given responses so that it settles `Γ`
iff every nonempty `S ⊆ Γ` with no common acceptable response is split by some test on the route
`S` itself follows through `τ`. (Responses are chosen afterwards; `[Nonempty Y]` covers empty
leaf cells.) -/
theorem fillable_iff_splitOnRoute [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (τ : Strat ι O Unit) (Γ : Set X) :
    (∃ σ : Strat ι O Y, shape σ = τ ∧ settles R t σ Γ) ↔
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → splitOnRoute t τ S := by
  constructor
  · rintro ⟨σ, rfl, hs⟩
    exact splitOnRoute_of_settles R t σ Γ hs
  · exact fill_of_splitOnRoute R t τ Γ

/-- The non-adaptive skeleton: read the tests of `L` in order, whatever the outcomes. -/
def readAll : List ι → Strat ι O Unit
  | [] => .stop ()
  | i :: L => .ask i (fun _ => readAll L)

/-- On the read-everything skeleton every route reads the same tests, so splitting on the route
is breaking by some test of the list. -/
theorem splitOnRoute_readAll (t : ι → X → O) (L : List ι) (S : Set X) (hne : S.Nonempty) :
    splitOnRoute t (readAll L) S ↔ ∃ i ∈ L, Breaks t i S := by
  induction L with
  | nil => simp [readAll, splitOnRoute]
  | cons i L ih =>
    simp only [readAll, splitOnRoute]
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

/-- **Transversal form as the non-adaptive case.** The read-`L` skeleton can be given responses
settling `Γ` iff every nonempty `S ⊆ Γ` with no common acceptable response is broken by some test
of `L`. -/
theorem fillable_readAll_iff [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (L : List ι)
    (Γ : Set X) :
    (∃ σ : Strat ι O Y, shape σ = readAll L ∧ settles R t σ Γ) ↔
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → ∃ i ∈ L, Breaks t i S := by
  rw [fillable_iff_splitOnRoute]
  exact ⟨fun h S hS hne hno => (splitOnRoute_readAll t L S hne).1 (h S hS hne hno),
    fun h S hS hne hno => (splitOnRoute_readAll t L S hne).2 (h S hS hne hno)⟩

/-- A strategy whose skeleton is `readAll L` reads only tests of `L`, at most `L.length` times. -/
theorem within_of_shape_readAll : ∀ (L : List ι) (σ : Strat ι O Y), shape σ = readAll L →
    σ.Within {i | i ∈ L} L.length
  | [], .stop _, _ => trivial
  | [], .ask _ _, h => by simp [shape, readAll] at h
  | _ :: _, .stop _, h => by simp [shape, readAll] at h
  | j :: L, .ask i k, h => by
      simp only [shape, readAll, Strat.ask.injEq] at h
      obtain ⟨rfl, hk⟩ := h
      refine ⟨List.mem_cons_self, fun o => ?_⟩
      have := within_of_shape_readAll L (k o) (congrFun hk o)
      exact within_mono (fun x hx => List.mem_cons_of_mem _ hx) (k o) le_rfl this

end Choice.Allowance
