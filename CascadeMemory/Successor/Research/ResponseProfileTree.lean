import Mathlib

/-!
# Response profiles on a tree of cuts (B035)

Self-contained development (Mathlib only).

Part 1. A whole criterion `Q : A → B → C → O` with the tree `((A,B),C)`. The response profile
of a block state is the function from exterior assignments to outcomes. `O` is arbitrary, so an
inadmissibility outcome (e.g. `O := Option V`, `none`) is just one more outcome.

* `profAB_congr`, `root_congr`: replacing a child by a state with the same profile does not change
  the parent's profile (resp. the outcome).
* `simultaneous_least_profiles`: there are combining functions on the profile ranges realizing all
  four cuts' profiles at once.
* `tree_scheme_refines_profiles`: any message scheme on the same tree that recovers `Q` with some
  combining functions refines the profile at each of the four cuts (minimality).
* `node_profile_congr`: n-ary node with a finite family of children (`Π j, Y j`) and exterior `E`:
  equal child profiles give equal node profiles; `node_profile_factors` gives the combining map.

Part 2. Real tolerance `|a + b - t| ≤ ε`: the a-side profile is injective on unrestricted partners
(`tolerance_profile_injective`), but restricted to partners in `[0,1]` all states whose window misses
`[0,1]` share one profile (`restricted_profile_collapse`).
-/

namespace ResponseProfileTree

/-! ## A generic factorization lemma on ranges -/

/-- If `g x y` depends only on `(f x, h y)`, then `g` factors through the ranges of `f` and `h`.
No inhabitant of `Z` is needed because the combining function is only defined on the ranges. -/
theorem factor_on_ranges {X Y U V Z : Type*} (f : X → U) (h : Y → V) (g : X → Y → Z)
    (hg : ∀ x x' y y', f x = f x' → h y = h y' → g x y = g x' y') :
    ∃ φ : Set.range f → Set.range h → Z, ∀ x y, g x y = φ ⟨f x, x, rfl⟩ ⟨h y, y, rfl⟩ := by
  classical
  refine ⟨fun u v => g u.2.choose v.2.choose, fun x y => ?_⟩
  have hu : f (Exists.choose (⟨x, rfl⟩ : ∃ x', f x' = f x)) = f x :=
    Exists.choose_spec (⟨x, rfl⟩ : ∃ x', f x' = f x)
  have hv : h (Exists.choose (⟨y, rfl⟩ : ∃ y', h y' = h y)) = h y :=
    Exists.choose_spec (⟨y, rfl⟩ : ∃ y', h y' = h y)
  exact hg _ _ _ _ hu.symm hv.symm

/-- One-cut criterion: a summary `s` admits a reconstruction of the profile through its range iff
it refines the profile's kernel. -/
theorem factor_iff_refines {X S P : Type*} (s : X → S) (prof : X → P) :
    (∃ F : Set.range s → P, ∀ x, prof x = F ⟨s x, x, rfl⟩) ↔
      ∀ x x', s x = s x' → prof x = prof x' := by
  constructor
  · rintro ⟨F, hF⟩ x x' h
    rw [hF x, hF x']
    congr 1
    exact Subtype.ext h
  · intro h
    classical
    refine ⟨fun u => prof u.2.choose, fun x => ?_⟩
    exact h _ _ (Exists.choose_spec (⟨x, rfl⟩ : ∃ x', s x' = s x)).symm

/-! ## Part 1: the tree ((A,B),C) -/

section Binary

variable {A B C O : Type*} (Q : A → B → C → O)

/-- Profile of a leaf state `a`: its exterior is `B × C`. -/
def profA (a : A) : B → C → O := fun b c => Q a b c
/-- Profile of a leaf state `b`: its exterior is `A × C`. -/
def profB (b : B) : A → C → O := fun a c => Q a b c
/-- Profile of a leaf state `c`: its exterior is `A × B`. -/
def profC (c : C) : A → B → O := fun a b => Q a b c
/-- Profile of a state of the node `{A,B}`: its exterior is `C`. -/
def profAB (p : A × B) : C → O := fun c => Q p.1 p.2 c

/-- Substitution at the node: children with equal profiles give the node equal profiles. -/
theorem profAB_congr {a a' : A} {b b' : B} (hA : profA Q a = profA Q a')
    (hB : profB Q b = profB Q b') : profAB Q (a, b) = profAB Q (a', b') := by
  funext c
  have h1 : Q a b c = Q a' b c := congrFun (congrFun hA b) c
  have h2 : Q a' b c = Q a' b' c := congrFun (congrFun hB a') c
  simp only [profAB]
  rw [h1, h2]

/-- Substitution at the root. -/
theorem root_congr {p p' : A × B} {c c' : C} (hAB : profAB Q p = profAB Q p')
    (hC : profC Q c = profC Q c') : Q p.1 p.2 c = Q p'.1 p'.2 c' := by
  have h1 : Q p.1 p.2 c = Q p'.1 p'.2 c := congrFun hAB c
  have h2 : Q p'.1 p'.2 c = Q p'.1 p'.2 c' := congrFun (congrFun hC p'.1) p'.2
  rw [h1, h2]

/-- **Simultaneous least profiles** for the tree `((A,B),C)`: the node profile is a function of the
two leaf profiles, and the outcome is a function of the node profile and the third leaf profile.
So the profile messages are realized at all four cuts at once. -/
theorem simultaneous_least_profiles :
    ∃ (φAB : Set.range (profA Q) → Set.range (profB Q) → Set.range (profAB Q))
      (φroot : Set.range (profAB Q) → Set.range (profC Q) → O),
      (∀ a b, φAB ⟨profA Q a, a, rfl⟩ ⟨profB Q b, b, rfl⟩ = ⟨profAB Q (a, b), (a, b), rfl⟩) ∧
      ∀ a b c, Q a b c =
        φroot (φAB ⟨profA Q a, a, rfl⟩ ⟨profB Q b, b, rfl⟩) ⟨profC Q c, c, rfl⟩ := by
  obtain ⟨φAB, hAB⟩ := factor_on_ranges (profA Q) (profB Q)
    (fun a b => (⟨profAB Q (a, b), (a, b), rfl⟩ : Set.range (profAB Q)))
    (fun a a' b b' hA hB => Subtype.ext (profAB_congr Q hA hB))
  obtain ⟨φroot, hroot⟩ := factor_on_ranges (profAB Q) (profC Q)
    (fun p c => Q p.1 p.2 c) (fun p p' c c' hp hc => root_congr Q hp hc)
  refine ⟨φAB, φroot, fun a b => (hAB a b).symm, fun a b c => ?_⟩
  rw [← hAB a b]
  exact hroot (a, b) c

/-- **Minimality on the tree.** Any message scheme on the same tree — leaf messages `mA, mB, mC`,
a node combiner `ψAB` and a root combiner `ψroot` recovering `Q` — refines the response profile
at each of the four cuts. -/
theorem tree_scheme_refines_profiles {MA MB MC MAB : Type*}
    (mA : A → MA) (mB : B → MB) (mC : C → MC)
    (ψAB : MA → MB → MAB) (ψroot : MAB → MC → O)
    (hQ : ∀ a b c, Q a b c = ψroot (ψAB (mA a) (mB b)) (mC c)) :
    (∀ a a', mA a = mA a' → profA Q a = profA Q a') ∧
    (∀ b b', mB b = mB b' → profB Q b = profB Q b') ∧
    (∀ c c', mC c = mC c' → profC Q c = profC Q c') ∧
    (∀ p p' : A × B, ψAB (mA p.1) (mB p.2) = ψAB (mA p'.1) (mB p'.2) →
      profAB Q p = profAB Q p') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a a' h; funext b c; simp only [profA]; rw [hQ, hQ, h]
  · intro b b' h; funext a c; simp only [profB]; rw [hQ, hQ, h]
  · intro c c' h; funext a b; simp only [profC]; rw [hQ, hQ, h]
  · intro p p' h; funext c; simp only [profAB]; rw [hQ, hQ, h]

/-- Minimality at a single cut: any message from which `Q` is recovered with *some* function of
the message and the exterior refines the profile. -/
theorem single_cut_refines {M : Type*} (mA : A → M) (F : M → B → C → O)
    (hQ : ∀ a b c, Q a b c = F (mA a) b c) :
    ∀ a a', mA a = mA a' → profA Q a = profA Q a' := by
  intro a a' h; funext b c; simp only [profA]; rw [hQ, hQ, h]

end Binary

/-! ### Finite examples (inadmissibility as its own outcome) -/

section Examples

/-- Mirror admission: a combination is admitted only when `c = a`; then it answers `a && b`. -/
def mirrorQ (a b c : Bool) : Option Bool := if c = a then some (a && b) else none

example : profA mirrorQ true ≠ profA mirrorQ false := by decide
example : profB mirrorQ true ≠ profB mirrorQ false := by decide
example : profAB mirrorQ (true, false) ≠ profAB mirrorQ (false, false) := by decide

/-- Parity: every cut passes exactly one bit, and the two profiles of a leaf differ. -/
def parityQ (a b c : Bool) : Bool := xor (xor a b) c

example : profAB parityQ (true, false) = profAB parityQ (false, true) := by decide
example : profAB parityQ (true, true) ≠ profAB parityQ (true, false) := by decide

/-- Boundary case: a constant criterion has one profile at every cut. -/
example (a a' : Bool) : profA (fun (_ _ _ : Bool) => (none : Option Bool)) a =
    profA (fun (_ _ _ : Bool) => (none : Option Bool)) a' := rfl

end Examples

/-! ### Optional generalization: an n-ary node with finitely many children -/

section Nary

variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} {E O : Type*}
  (Q : (Π j, Y j) → E → O)

/-- Profile of child `j` in state `y`: a function of the other children's states (the
`j`-th coordinate of the argument is overwritten) and of the node's exterior `E`. -/
def childProf (j : J) (y : Y j) : (Π j, Y j) → E → O := fun z e => Q (Function.update z j y) e

/-- Profile of the node state `y`: a function of the exterior `E`. -/
def nodeProf (y : Π j, Y j) : E → O := Q y

/-- **Substitution at an n-ary node**: equal child profiles give equal node profiles. -/
theorem node_profile_congr (y y' : Π j, Y j) (h : ∀ j, childProf Q j (y j) = childProf Q j (y' j)) :
    nodeProf Q y = nodeProf Q y' := by
  funext e
  have key : ∀ s : Finset J, Q (s.piecewise y' y) e = Q y e := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.piecewise_insert]
      have hz : s.piecewise y' y j = y j := Finset.piecewise_eq_of_notMem _ _ _ hj
      have h1 : Q (Function.update (s.piecewise y' y) j (y' j)) e =
          Q (Function.update (s.piecewise y' y) j (y j)) e :=
        (congrFun (congrFun (h j) (s.piecewise y' y)) e).symm
      rw [h1, ← hz, Function.update_eq_self, ih]
  have := key Finset.univ
  simp only [Finset.piecewise_univ] at this
  exact this.symm

/-- The node profile is a function of the family of child profiles (on its range). -/
theorem node_profile_factors :
    ∃ φ : Set.range (fun y : (Π j, Y j) => fun j => childProf Q j (y j)) → (E → O),
      ∀ y, nodeProf Q y = φ ⟨fun j => childProf Q j (y j), y, rfl⟩ := by
  refine (factor_iff_refines (fun y : (Π j, Y j) => fun j => childProf Q j (y j))
    (nodeProf Q)).2 ?_
  intro y y' h
  exact node_profile_congr Q y y' (fun j => congrFun h j)

end Nary

/-! ## Part 2: real tolerance -/

section Real

/-- The tolerance criterion `|a + b - t| ≤ ε`. -/
def tol (t ε a b : ℝ) : Prop := |a + b - t| ≤ ε

/-- **Real tolerance needs full retention**: distinct `a` are separated by some partner `b`. -/
theorem tolerance_separates (t ε : ℝ) (hε : 0 ≤ ε) {a a' : ℝ} (h : a ≠ a') :
    ∃ b, ¬ (tol t ε a b ↔ tol t ε a' b) := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · refine ⟨t - a + ε, fun hiff => ?_⟩
    have h1 : tol t ε a (t - a + ε) := by
      unfold tol; rw [abs_le]; constructor <;> linarith
    have h2 := (hiff.1 h1)
    unfold tol at h2; rw [abs_le] at h2; linarith [h2.2]
  · refine ⟨t - a' + ε, fun hiff => ?_⟩
    have h1 : tol t ε a' (t - a' + ε) := by
      unfold tol; rw [abs_le]; constructor <;> linarith
    have h2 := (hiff.2 h1)
    unfold tol at h2; rw [abs_le] at h2; linarith [h2.2]

/-- The a-side response profile is injective (unrestricted real partners). -/
theorem tolerance_profile_injective (t ε : ℝ) (hε : 0 ≤ ε) :
    Function.Injective (fun a b => tol t ε a b) := by
  intro a a' h
  by_contra hne
  obtain ⟨b, hb⟩ := tolerance_separates t ε hε hne
  exact hb (Iff.of_eq (congrFun h b))

/-- Consequently any message from which the tolerance criterion is recovered is injective. -/
theorem tolerance_message_injective {M : Type*} (t ε : ℝ) (hε : 0 ≤ ε) (m : ℝ → M)
    (F : M → ℝ → Prop) (hF : ∀ a b, tol t ε a b ↔ F (m a) b) : Function.Injective m := by
  intro a a' h
  apply tolerance_profile_injective t ε hε
  funext b
  apply propext
  show tol t ε a b ↔ tol t ε a' b
  rw [hF, hF, h]

/-- Exact balance `a + b = t` is the case `ε = 0`. -/
theorem balance_profile_injective (t : ℝ) :
    Function.Injective (fun a b : ℝ => a + b = t) := by
  intro a a' h
  have h0 := tolerance_profile_injective t 0 le_rfl
  apply h0
  funext b
  simp only [tol, abs_nonpos_iff, sub_eq_zero]
  exact congrFun h b

/-- The window of yes-partners of `a`, namely `[t - a - ε, t - a + ε]`, misses `[0,1]`. -/
def windowMisses (t ε a : ℝ) : Prop := t - a + ε < 0 ∨ 1 < t - a - ε

/-- The profile restricted to partners in `[0,1]`. -/
def restrictedProf (t ε a : ℝ) : Set.Icc (0 : ℝ) 1 → Prop := fun b => tol t ε a b

theorem restricted_profile_no (t ε a : ℝ) (ha : windowMisses t ε a) (b : Set.Icc (0 : ℝ) 1) :
    ¬ restrictedProf t ε a b := by
  obtain ⟨b, hb0, hb1⟩ := b
  simp only [restrictedProf, tol, abs_le]
  rintro ⟨h1, h2⟩
  rcases ha with ha | ha <;> linarith

/-- **Restriction collapses profiles**: on partners in `[0,1]`, any two states whose windows miss
`[0,1]` have the same (constant no) profile. -/
theorem restricted_profile_collapse (t ε a a' : ℝ) (ha : windowMisses t ε a)
    (ha' : windowMisses t ε a') : restrictedProf t ε a = restrictedProf t ε a' := by
  funext b
  exact propext ⟨fun h => absurd h (restricted_profile_no t ε a ha b),
    fun h => absurd h (restricted_profile_no t ε a' ha' b)⟩

/-- Concrete instance: with `t = 0, ε = 1`, the states `a = 5` and `a = 7` are distinct but share
their restricted profile, although unrestricted partners separate them. -/
example : restrictedProf 0 1 5 = restrictedProf 0 1 7 ∧ ∃ b, ¬ (tol 0 1 5 b ↔ tol 0 1 7 b) :=
  ⟨restricted_profile_collapse 0 1 5 7 (by unfold windowMisses; norm_num)
      (by unfold windowMisses; norm_num),
    tolerance_separates 0 1 zero_le_one (by norm_num)⟩

end Real

end ResponseProfileTree
