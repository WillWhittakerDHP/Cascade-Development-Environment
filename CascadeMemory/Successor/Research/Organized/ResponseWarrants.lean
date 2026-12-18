import Mathlib
import Organization.Incidence

/-!
# Response warrants: existence, determinacy and settling of a behaviour's admitted responses

Commission B031. A behaviour `R : U → A → Prop` admits, at drive `u`, the response family
`Organization.Incidence.wholesOf R u = {x | R u x}` (the adopted incidence fibre of the drive). A question is any map `π : A → Ans`.

* `Existence R u`  : the family is nonempty (named `Existence`, not `Exists`, to avoid
  shadowing the core `Exists` used by `∃`-notation).
* `Determines R π u` : `π` is constant on the family (vacuous when it is empty).
* `Settles R π u`  : both.
* `Necessarily` / `Possibly` : modal readings of a criterion `P` on answers.
* `DriveB R D`     : the union of families over a set of drives `D`; robust versions.
-/

namespace B031.ResponseWarrants

open Function Filter Topology
open Organization.Incidence (wholesOf)

variable {U A Ans C : Type*}

/-- Some response is admitted at `u`. -/
def Existence (R : U → A → Prop) (u : U) : Prop := (wholesOf R u).Nonempty

/-- `π`-determinacy: all admitted responses at `u` give the same `π`-answer. -/
def Determines (R : U → A → Prop) (π : A → Ans) (u : U) : Prop :=
  ∀ x ∈ wholesOf R u, ∀ y ∈ wholesOf R u, π x = π y

/-- The question `π` is settled at `u`: some response exists and all give the same answer. -/
def Settles (R : U → A → Prop) (π : A → Ans) (u : U) : Prop :=
  Existence R u ∧ Determines R π u

/-- Every admitted response satisfies the criterion `P` on its answer. -/
def Necessarily (R : U → A → Prop) (π : A → Ans) (P : Ans → Prop) (u : U) : Prop :=
  ∀ x ∈ wholesOf R u, P (π x)

/-- Some admitted response satisfies the criterion `P` on its answer. -/
def Possibly (R : U → A → Prop) (π : A → Ans) (P : Ans → Prop) (u : U) : Prop :=
  ∃ x ∈ wholesOf R u, P (π x)

/-- Responses admitted under some drive in `D` (drive uncertainty). -/
def DriveB (R : U → A → Prop) (D : Set U) : Set A := ⋃ u ∈ D, wholesOf R u

/-- Robust existence: every drive in `D` admits a response. -/
def RobustExistence (R : U → A → Prop) (D : Set U) : Prop := ∀ u ∈ D, Existence R u

/-- Robust determinacy: `π` is constant on the union of families over `D`. -/
def RobustDetermines (R : U → A → Prop) (π : A → Ans) (D : Set U) : Prop :=
  ∀ x ∈ DriveB R D, ∀ y ∈ DriveB R D, π x = π y

/-- Robust settling. -/
def RobustSettles (R : U → A → Prop) (π : A → Ans) (D : Set U) : Prop :=
  RobustExistence R D ∧ RobustDetermines R π D

@[simp] theorem mem_wholesOf {R : U → A → Prop} {u : U} {x : A} : x ∈ wholesOf R u ↔ R u x := Iff.rfl

theorem mem_DriveB {R : U → A → Prop} {D : Set U} {x : A} :
    x ∈ DriveB R D ↔ ∃ u ∈ D, R u x := by
  simp [DriveB, wholesOf]

/-- Determinacy is subsingleton-ness of the image of the family. -/
theorem determines_iff_image_subsingleton {R : U → A → Prop} {π : A → Ans} {u : U} :
    Determines R π u ↔ (π '' wholesOf R u).Subsingleton := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact h x hx y hy
  · intro h x hx y hy; exact h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-! ## 1. Refinement monotonicity -/

/-- If `π` factors through `ρ`, `ρ`-determinacy gives `π`-determinacy. -/
theorem Determines.comp {R : U → A → Prop} {ρ : A → C} {u : U}
    (h : Determines R ρ u) (f : C → Ans) : Determines R (f ∘ ρ) u := by
  intro x hx y hy; simp [h x hx y hy]

theorem determines_of_factor {R : U → A → Prop} {ρ : A → C} {π : A → Ans} {f : C → Ans}
    {u : U} (hπ : π = f ∘ ρ) (h : Determines R ρ u) : Determines R π u :=
  hπ ▸ h.comp f

/-- Uniqueness (at most one response) determines every question. -/
theorem determines_of_unique {R : U → A → Prop} {u : U} (h : Determines R id u)
    (π : A → Ans) : Determines R π u :=
  h.comp π

/-- `Determines R id u` is exactly `wholesOf R u` being a subsingleton. -/
theorem determines_id_iff {R : U → A → Prop} {u : U} :
    Determines R id u ↔ (wholesOf R u).Subsingleton := Iff.rfl

/-- Converse failure: two admitted responses, a constant question. -/
theorem determines_const_two_responses :
    Determines (fun (_ : Unit) (_ : Bool) => True) (fun _ => ()) () ∧
      ¬ Determines (fun (_ : Unit) (_ : Bool) => True) id () := by
  refine ⟨fun _ _ _ _ => rfl, fun h => ?_⟩
  exact Bool.false_ne_true (h false trivial true trivial)

theorem not_determines_id_of_determines :
    ¬ ∀ (R : Unit → Bool → Prop) (π : Bool → Unit), Determines R π () → Determines R id () :=
  fun h => determines_const_two_responses.2 (h _ _ determines_const_two_responses.1)

/-! ## 2. Existence is independent of determinacy; vacuity -/

theorem determines_without_existence :
    Determines (fun (_ : Unit) (_ : Bool) => False) id () ∧
      ¬ Existence (fun (_ : Unit) (_ : Bool) => False) () :=
  ⟨fun _ hx => hx.elim, fun ⟨_, hx⟩ => hx⟩

theorem existence_without_determines :
    Existence (fun (_ : Unit) (_ : Bool) => True) () ∧
      ¬ Determines (fun (_ : Unit) (_ : Bool) => True) id () :=
  ⟨⟨true, trivial⟩, determines_const_two_responses.2⟩

/-- Vacuity: with no admitted response, every criterion holds necessarily. -/
theorem necessarily_of_not_existence {R : U → A → Prop} {u : U} (h : ¬ Existence R u)
    (π : A → Ans) (P : Ans → Prop) : Necessarily R π P u :=
  fun x hx => (h ⟨x, hx⟩).elim

/-- Likewise every question is determined. -/
theorem determines_of_not_existence {R : U → A → Prop} {u : U} (h : ¬ Existence R u)
    (π : A → Ans) : Determines R π u :=
  fun x hx _ _ => (h ⟨x, hx⟩).elim

/-! ## 3. Settling a criterion -/

/-- Settling the Prop-valued question `P ∘ π` is existence plus necessity of `P` or of `¬P`. -/
theorem settles_criterion_iff {R : U → A → Prop} {π : A → Ans} {P : Ans → Prop} {u : U} :
    Settles R (fun x => P (π x)) u ↔
      Existence R u ∧ (Necessarily R π P u ∨ Necessarily R π (fun a => ¬ P a) u) := by
  constructor
  · rintro ⟨⟨x0, hx0⟩, hd⟩
    refine ⟨⟨x0, hx0⟩, ?_⟩
    by_cases hp : P (π x0)
    · left; intro y hy; have h' : P (π x0) = P (π y) := hd x0 hx0 y hy; rw [← h']; exact hp
    · right; intro y hy; have h' : P (π x0) = P (π y) := hd x0 hx0 y hy; rw [← h']; exact hp
  · rintro ⟨he, hn | hn⟩
    · exact ⟨he, fun x hx y hy => propext ⟨fun _ => hn y hy, fun _ => hn x hx⟩⟩
    · exact ⟨he, fun x hx y hy => propext ⟨fun h => (hn x hx h).elim, fun h => (hn y hy h).elim⟩⟩

/-- Bool-valued version. -/
theorem settles_bool_criterion_iff {R : U → A → Prop} {π : A → Ans} {p : Ans → Bool} {u : U} :
    Settles R (fun x => p (π x)) u ↔
      Existence R u ∧ (Necessarily R π (fun a => p a = true) u ∨
        Necessarily R π (fun a => p a = false) u) := by
  constructor
  · rintro ⟨⟨x0, hx0⟩, hd⟩
    refine ⟨⟨x0, hx0⟩, ?_⟩
    cases hp : p (π x0)
    · right; intro y hy; have := hd x0 hx0 y hy; simp only at this; rw [← this]; exact hp
    · left; intro y hy; have := hd x0 hx0 y hy; simp only at this; rw [← this]; exact hp
  · rintro ⟨he, hn | hn⟩
    · exact ⟨he, fun x hx y hy => by simp only [hn x hx, hn y hy]⟩
    · exact ⟨he, fun x hx y hy => by simp only [hn x hx, hn y hy]⟩

theorem possibly_of_necessarily {R : U → A → Prop} {π : A → Ans} {P : Ans → Prop} {u : U}
    (hn : Necessarily R π P u) (he : Existence R u) : Possibly R π P u :=
  let ⟨x, hx⟩ := he; ⟨x, hx, hn x hx⟩

/-- Possibly does not imply necessarily. -/
theorem possibly_not_necessarily :
    Possibly (fun (_ : Unit) (_ : Bool) => True) id (fun b => b = true) () ∧
      ¬ Necessarily (fun (_ : Unit) (_ : Bool) => True) id (fun b => b = true) () :=
  ⟨⟨true, trivial, rfl⟩, fun h => Bool.false_ne_true (h false trivial)⟩

/-! ## 4. Drive uncertainty -/

/-- Robust determinacy over `D`, plus existence at the actual drive `u0 ∈ D`, settles `π` at
`u0`, and the actual answer is the answer of every response admissible under any drive in `D`. -/
theorem settles_of_robustDetermines {R : U → A → Prop} {π : A → Ans} {D : Set U} {u0 : U}
    (hu0 : u0 ∈ D) (he : Existence R u0) (hd : RobustDetermines R π D) :
    Settles R π u0 ∧ ∀ x ∈ wholesOf R u0, ∀ y ∈ DriveB R D, π x = π y := by
  have hsub : wholesOf R u0 ⊆ DriveB R D := fun x hx => mem_DriveB.2 ⟨u0, hu0, hx⟩
  exact ⟨⟨he, fun x hx y hy => hd x (hsub hx) y (hsub hy)⟩,
    fun x hx y hy => hd x (hsub hx) y hy⟩

/-- Same, with a named common value `c`. -/
theorem settles_of_const_on_DriveB {R : U → A → Prop} {π : A → Ans} {D : Set U} {u0 : U}
    {c : Ans} (hu0 : u0 ∈ D) (he : Existence R u0) (hc : ∀ x ∈ DriveB R D, π x = c) :
    Settles R π u0 ∧ ∀ x ∈ wholesOf R u0, π x = c := by
  have hsub : wholesOf R u0 ⊆ DriveB R D := fun x hx => mem_DriveB.2 ⟨u0, hu0, hx⟩
  exact ⟨⟨he, fun x hx y hy => (hc x (hsub hx)).trans (hc y (hsub hy)).symm⟩,
    fun x hx => hc x (hsub hx)⟩

/-- The identity behaviour on `Bool` (response = drive): each drive is uniquely determined. -/
def idBehaviour : Bool → Bool → Prop := fun u x => x = u

/-- Counterexample: every drive in `D = univ` settles `id`, but no answer is robust over `D`:
conditional uniqueness does not settle the actual answer under drive uncertainty. -/
theorem settles_each_not_robust :
    (∀ u ∈ (Set.univ : Set Bool), Settles idBehaviour id u) ∧
      ¬ RobustDetermines idBehaviour id (Set.univ : Set Bool) ∧
      ¬ ∃ c : Bool, ∀ u ∈ (Set.univ : Set Bool), ∀ x ∈ wholesOf idBehaviour u, x = c := by
  refine ⟨fun u _ => ⟨⟨u, rfl⟩, fun x hx y hy => ?_⟩, fun h => ?_, ?_⟩
  · simp only [mem_wholesOf, idBehaviour] at hx hy; simp [hx, hy]
  · exact Bool.false_ne_true (h false (mem_DriveB.2 ⟨false, trivial, rfl⟩)
      true (mem_DriveB.2 ⟨true, trivial, rfl⟩))
  · rintro ⟨c, hc⟩
    have h1 := hc false trivial false rfl
    have h2 := hc true trivial true rfl
    exact Bool.false_ne_true (h1.trans h2.symm)

theorem not_robust_of_settles_each :
    ¬ ∀ (R : Bool → Bool → Prop) (π : Bool → Bool) (D : Set Bool),
      (∀ u ∈ D, Settles R π u) → RobustDetermines R π D :=
  fun h => settles_each_not_robust.2.1 (h _ _ _ settles_each_not_robust.1)

/-! ## 5. Loop reduction (interconnection) -/

/-- Interconnection of a functional component `x1 = g1 u x2` with a relational one. -/
def interconnect {X1 X2 : Type*} (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) :
    Set (X1 × X2) :=
  {p | p.1 = g1 u p.2 ∧ R2 u p.1 p.2}

/-- The loop set: `x2` with `R2 u (g1 u x2) x2`. -/
def loopSet {X1 X2 : Type*} (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) : Set X2 :=
  {x2 | R2 u (g1 u x2) x2}

/-- Loop reduction: the interconnected behaviour is in bijection with the loop set. -/
def loopEquiv {X1 X2 : Type*} (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) :
    interconnect g1 R2 u ≃ loopSet g1 R2 u where
  toFun p := ⟨p.1.2, by have h := p.2; obtain ⟨h1, h2⟩ := h; rw [h1] at h2; exact h2⟩
  invFun x := ⟨(g1 u x.1, x.1), rfl, x.2⟩
  left_inv p := by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := p
    simp only at h1
    subst h1
    rfl
  right_inv x := rfl

theorem interconnect_nonempty_iff {X1 X2 : Type*} (g1 : U → X2 → X1)
    (R2 : U → X1 → X2 → Prop) (u : U) :
    (interconnect g1 R2 u).Nonempty ↔ (loopSet g1 R2 u).Nonempty := by
  rw [← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact (loopEquiv g1 R2 u).nonempty_congr

theorem interconnect_subsingleton_iff {X1 X2 : Type*} (g1 : U → X2 → X1)
    (R2 : U → X1 → X2 → Prop) (u : U) :
    (interconnect g1 R2 u).Subsingleton ↔ (loopSet g1 R2 u).Subsingleton := by
  rw [← Set.subsingleton_coe, ← Set.subsingleton_coe]
  exact (loopEquiv g1 R2 u).subsingleton_congr

/-- When component 2 is a function `g2`, the loop set is the fixed-point set of the loop map. -/
theorem loopSet_fun {X1 X2 : Type*} (g1 : U → X2 → X1) (g2 : U → X1 → X2) (u : U) :
    loopSet g1 (fun u x1 x2 => x2 = g2 u x1) u = Function.fixedPoints (fun x2 => g2 u (g1 u x2)) := by
  ext x2; simp [loopSet, Function.fixedPoints, Function.IsFixedPt, eq_comm]

/-- Loop reduction for two functional components: interconnection ≃ fixed points of `g2 ∘ g1`. -/
def loopEquivFun {X1 X2 : Type*} (g1 : U → X2 → X1) (g2 : U → X1 → X2) (u : U) :
    interconnect g1 (fun u x1 x2 => x2 = g2 u x1) u ≃
      Function.fixedPoints (fun x2 => g2 u (g1 u x2)) :=
  (loopEquiv g1 _ u).trans
    (Equiv.subtypeEquivRight fun x => Set.ext_iff.1 (loopSet_fun g1 g2 u) x)

/-! ## 6. Drive-separating parametrization -/

section Param

variable {R : U → A → Prop} {W : A → U}

theorem wholesOf_eq_preimage (hW : ∀ u x, R u x ↔ W x = u) (u : U) : wholesOf R u = W ⁻¹' {u} := by
  ext x; simp [hW]

theorem existence_all_iff_surjective (hW : ∀ u x, R u x ↔ W x = u) :
    (∀ u, Existence R u) ↔ Surjective W := by
  simp [Existence, Surjective, Set.Nonempty, hW]

theorem determines_id_all_iff_injective (hW : ∀ u x, R u x ↔ W x = u) :
    (∀ u, Determines R id u) ↔ Injective W := by
  constructor
  · intro h x y hxy
    exact h (W x) x ((hW _ _).2 rfl) y ((hW _ _).2 hxy.symm)
  · intro h u x hx y hy
    exact h (((hW _ _).1 hx).trans ((hW _ _).1 hy).symm)

theorem existsUnique_all_iff_bijective (hW : ∀ u x, R u x ↔ W x = u) :
    (∀ u, ∃! x, R u x) ↔ Bijective W := by
  rw [Function.bijective_iff_existsUnique]
  simp only [hW]

theorem settles_id_all_iff_bijective (hW : ∀ u x, R u x ↔ W x = u) :
    (∀ u, Settles R id u) ↔ Bijective W := by
  constructor
  · intro h
    exact ⟨(determines_id_all_iff_injective hW).1 fun u => (h u).2,
      (existence_all_iff_surjective hW).1 fun u => (h u).1⟩
  · intro h u
    exact ⟨(existence_all_iff_surjective hW).2 h.2 u,
      (determines_id_all_iff_injective hW).2 h.1 u⟩

/-- `π` is determined at every drive iff `π` is constant on the fibres of `W`. -/
theorem determines_all_iff_fibres (hW : ∀ u x, R u x ↔ W x = u) (π : A → Ans) :
    (∀ u, Determines R π u) ↔ ∀ x y, W x = W y → π x = π y := by
  constructor
  · intro h x y hxy
    exact h (W x) x ((hW _ _).2 rfl) y ((hW _ _).2 hxy.symm)
  · intro h u x hx y hy
    exact h x y (((hW _ _).1 hx).trans ((hW _ _).1 hy).symm)

/-- Equivalently (for inhabited `Ans`), `π` factors through `W`. -/
theorem determines_all_iff_factors [Nonempty Ans] (hW : ∀ u x, R u x ↔ W x = u)
    (π : A → Ans) : (∀ u, Determines R π u) ↔ ∃ f : U → Ans, π = f ∘ W := by
  classical
  rw [determines_all_iff_fibres hW]
  constructor
  · intro h
    refine ⟨fun u => if hu : ∃ x, W x = u then π hu.choose else Classical.arbitrary Ans, ?_⟩
    funext x
    have hx : ∃ y, W y = W x := ⟨x, rfl⟩
    simp only [comp_apply, dite_cond_eq_true (eq_true hx)]
    exact h _ _ hx.choose_spec.symm
  · rintro ⟨f, rfl⟩ x y hxy
    simp [hxy]

end Param

/-! ## 7. Convergence and determinacy -/

section Convergence

/-- If every orbit's answers converge to one `ℓ`, every balance (fixed point) has answer `ℓ`,
so `π` is determined. No continuity is needed; Hausdorffness of `Ans` is. -/
theorem answer_eq_of_tendsto [TopologicalSpace Ans] [T2Space Ans]
    {R : U → A → Prop} {u : U} {T : A → A} {π : A → Ans} {ℓ : Ans}
    (hfix : Function.fixedPoints T = wholesOf R u)
    (hconv : ∀ x, Tendsto (fun n => π (T^[n] x)) atTop (𝓝 ℓ)) :
    ∀ x ∈ wholesOf R u, π x = ℓ := by
  intro x hx
  rw [← hfix] at hx
  have hc : (fun n => π (T^[n] x)) = fun _ => π x := by
    funext n; rw [Function.iterate_fixed hx]
  have := hconv x
  rw [hc] at this
  exact tendsto_nhds_unique tendsto_const_nhds this

theorem determines_of_tendsto [TopologicalSpace Ans] [T2Space Ans]
    {R : U → A → Prop} {u : U} {T : A → A} {π : A → Ans} {ℓ : Ans}
    (hfix : Function.fixedPoints T = wholesOf R u)
    (hconv : ∀ x, Tendsto (fun n => π (T^[n] x)) atTop (𝓝 ℓ)) :
    Determines R π u := fun x hx y hy =>
  (answer_eq_of_tendsto hfix hconv x hx).trans (answer_eq_of_tendsto hfix hconv y hy).symm

/-- Global convergence of a continuous dynamics on a Hausdorff space to `xs` gives
existence and uniqueness: the admitted family is exactly `{xs}`. -/
theorem B_eq_singleton_of_tendsto [TopologicalSpace A] [T2Space A]
    {R : U → A → Prop} {u : U} {T : A → A} {xs : A} (hT : Continuous T)
    (hfix : Function.fixedPoints T = wholesOf R u)
    (hconv : ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 xs)) :
    wholesOf R u = {xs} := by
  ext x
  constructor
  · intro hx
    exact answer_eq_of_tendsto (π := id) hfix hconv x hx
  · rintro rfl
    rw [← hfix]
    exact isFixedPt_of_tendsto_iterate (hconv x) hT.continuousAt

theorem settles_of_tendsto [TopologicalSpace A] [T2Space A]
    {R : U → A → Prop} {u : U} {T : A → A} {xs : A} (hT : Continuous T)
    (hfix : Function.fixedPoints T = wholesOf R u)
    (hconv : ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 xs)) (π : A → Ans) :
    Settles R π u := by
  have h := B_eq_singleton_of_tendsto hT hfix hconv
  refine ⟨⟨xs, by rw [h]; rfl⟩, fun x hx y hy => ?_⟩
  rw [h] at hx hy
  rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]

theorem abs_iterate_neg_one (n : ℕ) : |(fun s : ℝ => -s)^[n] 1| = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', abs_neg, ih]

/-- Converse failure: `s ↦ -s` on `ℝ` is continuous with unique fixed point `0`, but the
orbit of `1` does not converge. -/
theorem neg_unique_fixed_not_convergent :
    Continuous (fun s : ℝ => -s) ∧ Function.fixedPoints (fun s : ℝ => -s) = {0} ∧
      ¬ ∃ l : ℝ, Tendsto (fun n => (fun s : ℝ => -s)^[n] 1) atTop (𝓝 l) := by
  refine ⟨continuous_neg, ?_, ?_⟩
  · ext s
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_singleton_iff]
    constructor
    · intro h; linarith
    · rintro rfl; simp
  · rintro ⟨l, hl⟩
    have hfix : Function.IsFixedPt (fun s : ℝ => -s) l :=
      isFixedPt_of_tendsto_iterate hl continuous_neg.continuousAt
    have hl0 : l = 0 := by
      have : -l = l := hfix
      linarith
    have habs := hl.abs
    simp only [abs_iterate_neg_one] at habs
    have := tendsto_nhds_unique tendsto_const_nhds habs
    rw [hl0, abs_zero] at this
    exact one_ne_zero this

theorem not_convergent_of_unique_fixed :
    ¬ ∀ T : ℝ → ℝ, Continuous T → Function.fixedPoints T = {0} →
      ∀ x, ∃ l, Tendsto (fun n => T^[n] x) atTop (𝓝 l) :=
  fun h => neg_unique_fixed_not_convergent.2.2
    (h _ neg_unique_fixed_not_convergent.1 neg_unique_fixed_not_convergent.2.1 1)

end Convergence

/-! ## 8. Monotone bracketing -/

section Monotone

variable [CompleteLattice A] {R : U → A → Prop} {u : U} {Φ : A →o A}

theorem lfp_mem (hfix : Function.fixedPoints Φ = wholesOf R u) : OrderHom.lfp Φ ∈ wholesOf R u := by
  rw [← hfix]; exact Φ.isFixedPt_lfp

theorem gfp_mem (hfix : Function.fixedPoints Φ = wholesOf R u) : OrderHom.gfp Φ ∈ wholesOf R u := by
  rw [← hfix]; exact Φ.isFixedPt_gfp

/-- Knaster–Tarski: a monotone balance on a complete lattice always admits a response. -/
theorem existence_of_monotone (hfix : Function.fixedPoints Φ = wholesOf R u) : Existence R u :=
  ⟨_, lfp_mem hfix⟩

theorem lfp_le_of_mem (hfix : Function.fixedPoints Φ = wholesOf R u) {x : A} (hx : x ∈ wholesOf R u) :
    OrderHom.lfp Φ ≤ x := by
  rw [← hfix] at hx; exact Φ.lfp_le_fixed hx

theorem le_gfp_of_mem (hfix : Function.fixedPoints Φ = wholesOf R u) {x : A} (hx : x ∈ wholesOf R u) :
    x ≤ OrderHom.gfp Φ := by
  rw [← hfix] at hx; exact Φ.le_gfp hx.symm.le

/-- Bracketing: every admitted answer lies between the answers at `lfp` and `gfp`. -/
theorem bracket [Preorder Ans] {π : A → Ans} (hπ : Monotone π)
    (hfix : Function.fixedPoints Φ = wholesOf R u) {x : A} (hx : x ∈ wholesOf R u) :
    π (OrderHom.lfp Φ) ≤ π x ∧ π x ≤ π (OrderHom.gfp Φ) :=
  ⟨hπ (lfp_le_of_mem hfix hx), hπ (le_gfp_of_mem hfix hx)⟩

/-- Determinacy of a monotone question is decided by the two extreme balances. -/
theorem determines_iff_lfp_eq_gfp [PartialOrder Ans] {π : A → Ans} (hπ : Monotone π)
    (hfix : Function.fixedPoints Φ = wholesOf R u) :
    Determines R π u ↔ π (OrderHom.lfp Φ) = π (OrderHom.gfp Φ) := by
  constructor
  · intro h; exact h _ (lfp_mem hfix) _ (gfp_mem hfix)
  · intro h x hx y hy
    have hx' := bracket hπ hfix hx
    have hy' := bracket hπ hfix hy
    have ex : π x = π (OrderHom.lfp Φ) := le_antisymm (h ▸ hx'.2) hx'.1
    have ey : π y = π (OrderHom.lfp Φ) := le_antisymm (h ▸ hy'.2) hy'.1
    rw [ex, ey]

theorem settles_iff_lfp_eq_gfp [PartialOrder Ans] {π : A → Ans} (hπ : Monotone π)
    (hfix : Function.fixedPoints Φ = wholesOf R u) :
    Settles R π u ↔ π (OrderHom.lfp Φ) = π (OrderHom.gfp Φ) :=
  ⟨fun h => (determines_iff_lfp_eq_gfp hπ hfix).1 h.2,
    fun h => ⟨existence_of_monotone hfix, (determines_iff_lfp_eq_gfp hπ hfix).2 h⟩⟩

/-- An order-interval band `[a, b]` contains every admitted answer iff it contains the
answers at `lfp` and `gfp`. -/
theorem band_iff [Preorder Ans] {π : A → Ans} (hπ : Monotone π)
    (hfix : Function.fixedPoints Φ = wholesOf R u) (a b : Ans) :
    Necessarily R π (fun v => a ≤ v ∧ v ≤ b) u ↔
      a ≤ π (OrderHom.lfp Φ) ∧ π (OrderHom.gfp Φ) ≤ b := by
  constructor
  · intro h
    exact ⟨(h _ (lfp_mem hfix)).1, (h _ (gfp_mem hfix)).2⟩
  · rintro ⟨ha, hb⟩ x hx
    have := bracket hπ hfix hx
    exact ⟨ha.trans this.1, this.2.trans hb⟩

theorem image_subset_Icc_iff [Preorder Ans] {π : A → Ans} (hπ : Monotone π)
    (hfix : Function.fixedPoints Φ = wholesOf R u) (a b : Ans) :
    π '' wholesOf R u ⊆ Set.Icc a b ↔ a ≤ π (OrderHom.lfp Φ) ∧ π (OrderHom.gfp Φ) ≤ b := by
  rw [← band_iff hπ hfix a b, Set.image_subset_iff]
  rfl

/-- Counterexample: `Φ = id` on `Bool` has every point a balance; `lfp` is not the only
response and `id` is not determined. -/
theorem lfp_not_only_response :
    let R : Unit → Bool → Prop := fun _ x => x ∈ Function.fixedPoints (OrderHom.id : Bool →o Bool)
    Function.fixedPoints (OrderHom.id : Bool →o Bool) = wholesOf R () ∧
      ¬ Determines R id () ∧ ∃ x ∈ wholesOf R (), x ≠ OrderHom.lfp (OrderHom.id : Bool →o Bool) := by
  intro R
  have hall : ∀ x, x ∈ wholesOf R () := fun x => rfl
  refine ⟨rfl, fun h => Bool.false_ne_true (h false (hall _) true (hall _)), ?_⟩
  cases h : OrderHom.lfp (OrderHom.id : Bool →o Bool)
  · exact ⟨true, hall _, by simp⟩
  · exact ⟨false, hall _, by simp⟩

end Monotone

end B031.ResponseWarrants
