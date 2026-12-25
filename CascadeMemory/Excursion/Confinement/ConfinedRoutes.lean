import Cascade.Excursion
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Tauto

/-!
# Routes confined to a region

`R : X → X → Prop` is a step relation and `U` a region.  `Within U R` keeps the steps with both ends in `U`;
`Exc U R` is one excursion.

* Between points of `U`, reachability is reachability within `U` exactly if every excursion between points of `U` can be
  replaced by a route within `U` (`ExcClosed`, `reach_iff_confined_iff`).  From points of `U` to all points, it is so
  exactly if no step leaves `U` (`reach_iff_confined_all_iff`).  The points reachable from `U` form the least region
  that contains `U` and that no step leaves (`noExit_image_least`).
* For a bearer that moves together with a context, the changes of bearer reachable from context `c` are those made with
  the context fixed at `c` exactly if this holds for each excursion from context `c` (`fixed_context_iff`).
* Let `i 0, …, i (n + 1)` be distinct contexts.  Already for two bearers, no criterion that ignores the steps from the
  single context `i (n + 1)`, and none that reads only the steps from what is reached from context `i 0` in at most `n`
  steps, decides this for `i 0` (`Examples.LateExit.no_criterion_ignoring_context`,
  `Examples.LateExit.no_criterion_within_radius`).
-/

namespace Cascade.Excursion.Confinement

open Relation

variable {X C : Type*} {U : Set X} {R : X → X → Prop}

/-- A step with both ends in the region. -/
def Within (U : Set X) (R : X → X → Prop) (a b : X) : Prop := a ∈ U ∧ b ∈ U ∧ R a b

/-- No step leaves the region. -/
def NoExit (U : Set X) (R : X → X → Prop) : Prop := ∀ a b, a ∈ U → R a b → b ∈ U

/-- One excursion: a step from `a`, then steps each of which starts outside `U`.  It may end in `U` or be still
outside.  A single step that stays in `U` counts. -/
def Exc (U : Set X) (R : X → X → Prop) (a b : X) : Prop :=
  ∃ z, R a z ∧ ReflTransGen (fun x y => x ∉ U ∧ R x y) z b

/-- Every excursion between points of `U` is matched by a route inside `U`. -/
def ExcClosed (U : Set X) (R : X → X → Prop) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, Exc U R a b → ReflTransGen (Within U R) a b

theorem NoExit.mem (hU : NoExit U R) {a b : X} (ha : a ∈ U) (h : ReflTransGen R a b) : b ∈ U := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact hU _ _ ih hs

theorem Exc.reach {a b : X} (h : Exc U R a b) : ReflTransGen R a b :=
  let ⟨_, h1, h2⟩ := h; .head h1 (ReflTransGen.mono (fun _ _ h => h.2) _ _ h2)

theorem confined_reach {a b : X} (h : ReflTransGen (Within U R) a b) : ReflTransGen R a b :=
  ReflTransGen.mono (fun _ _ h => h.2.2) _ _ h

theorem confined_mem {a b : X} (ha : a ∈ U) (h : ReflTransGen (Within U R) a b) : b ∈ U := by
  cases h with
  | refl => exact ha
  | tail _ h => exact h.2.1

theorem reach_decompose {a q : X} (ha : a ∈ U) (h : ReflTransGen R a q) :
    ∃ w ∈ U, ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ Exc U R x y) a w ∧
      (q = w ∨ q ∉ U ∧ Exc U R w q) := by
  suffices H : ∃ w ∈ U, ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ Exc U R x y) a w ∧ (q = w ∨ Exc U R w q) by
    obtain ⟨w, hw, h1, h2⟩ := H
    by_cases hq : q ∈ U
    · refine ⟨q, hq, ?_, .inl rfl⟩
      rcases h2 with rfl | h2
      · exact h1
      · exact h1.tail ⟨hw, hq, h2⟩
    · exact ⟨w, hw, h1, h2.imp_right fun h => ⟨hq, h⟩⟩
  induction h with
  | refl => exact ⟨a, ha, .refl, .inl rfl⟩
  | @tail p q _ hpq ih =>
    obtain ⟨w, hw, haw, h⟩ := ih
    by_cases hp : p ∈ U
    · refine ⟨p, hp, ?_, .inr ⟨q, hpq, .refl⟩⟩
      rcases h with rfl | h
      · exact haw
      · exact haw.tail ⟨hw, hp, h⟩
    · rcases h with rfl | ⟨z, h1, h2⟩
      · exact absurd hw hp
      · exact ⟨w, hw, haw, .inr ⟨z, h1, h2.tail ⟨hp, hpq⟩⟩⟩

theorem reach_iff_confined_iff :
    (∀ a ∈ U, ∀ b ∈ U, (ReflTransGen R a b ↔ ReflTransGen (Within U R) a b)) ↔
      ExcClosed U R := by
  refine ⟨fun h a ha b hb e => (h a ha b hb).1 e.reach, fun h a ha b hb => ⟨fun r => ?_, confined_reach⟩⟩
  obtain ⟨w, hw, haw, hq⟩ := reach_decompose ha r
  have key : ReflTransGen (Within U R) a w := by
    clear hq
    induction haw with
    | refl => exact .refl
    | tail _ hs ih => exact (ih hs.1).trans (h _ hs.1 _ hs.2.1 hs.2.2)
  rcases hq with rfl | ⟨hn, -⟩
  · exact key
  · exact absurd hb hn

theorem reach_iff_confined_all_iff :
    (∀ a ∈ U, ∀ b, (ReflTransGen R a b ↔ ReflTransGen (Within U R) a b)) ↔ NoExit U R := by
  refine ⟨fun h a b ha hab => confined_mem ha ((h a ha b).1 (.single hab)), fun h a ha b =>
    ⟨fun r => ?_, confined_reach⟩⟩
  induction r with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨confined_mem ha ih, h _ _ (confined_mem ha ih) hs, hs⟩

theorem noExit_image_least :
    U ⊆ {b | ∃ a ∈ U, ReflTransGen R a b} ∧ NoExit {b | ∃ a ∈ U, ReflTransGen R a b} R ∧
      ∀ W : Set X, U ⊆ W → NoExit W R → {b | ∃ a ∈ U, ReflTransGen R a b} ⊆ W := by
  refine ⟨fun a ha => ⟨a, ha, .refl⟩, fun a b ⟨c, hc, h⟩ hab => ⟨c, hc, h.tail hab⟩, ?_⟩
  rintro W hUW hW b ⟨a, ha, h⟩
  exact hW.mem (hUW ha) h

/-! ## A fixed context -/

/-- Moving the bearer while the context stays `c`. -/
def InContext (S : X × C → X × C → Prop) (c : C) (x y : X) : Prop := S (x, c) (y, c)

/-- The change of bearer from `x` to `y` is reachable from context `c`, whatever the final context. -/
def Reachable (S : X × C → X × C → Prop) (c : C) (x y : X) : Prop :=
  ∃ c', ReflTransGen S (x, c) (y, c')

theorem fixed_context_iff (S : X × C → X × C → Prop) (c : C) :
    (∀ x y, Reachable S c x y ↔ ReflTransGen (InContext S c) x y) ↔
      ∀ x q, Exc {p | p.2 = c} S (x, c) q → ReflTransGen (InContext S c) x q.1 := by
  constructor
  · intro h x q e
    exact (h x q.1).1 ⟨q.2, e.reach⟩
  intro h x y
  refine ⟨fun ⟨c', r⟩ => ?_, fun r => ⟨c, r.lift (fun x => (x, c)) fun _ _ h => h⟩⟩
  obtain ⟨w, hw, haw, hq⟩ := reach_decompose (U := {p : X × C | p.2 = c}) (a := (x, c)) rfl r
  have key : ReflTransGen (InContext S c) x w.1 := by
    clear hq
    induction haw with
    | refl => exact .refl
    | @tail p q _ hs ih =>
      obtain ⟨px, pc⟩ := p
      obtain ⟨hp, -, e⟩ := hs
      obtain rfl : pc = c := hp
      exact (ih rfl).trans (h px q e)
  obtain ⟨wx, wc⟩ := w
  obtain rfl : wc = c := hw
  rcases hq with hq | ⟨-, e⟩
  · obtain rfl : y = wx := congrArg Prod.fst hq
    exact key
  · exact key.trans (h wx _ e)

/-! ## Tests that see only part of the system -/

namespace Examples.LateExit

variable {C : Type} {n : ℕ}

/-- The contexts `i 0, …, i (n + 1)` are passed one after the other with the bearer unchanged; in the last one the
bearer may change if `e` allows. -/
def Late (i : Fin (n + 2) → C) (e : Prop) (p q : Bool × C) : Prop :=
  (q.1 = p.1 ∧ ∃ j k : Fin (n + 2), k.val = j.val + 1 ∧ p.2 = i j ∧ q.2 = i k) ∨
    (e ∧ p.2 = i (Fin.last _) ∧ q.2 = i (Fin.last _))

theorem late_congr {i : Fin (n + 2) → C} {e e' : Prop} {p : Bool × C} (h : p.2 ≠ i (Fin.last _)) (q : Bool × C) :
    Late i e p q ↔ Late i e' p q := by
  simp [Late, h]

theorem late_fixed (i : Fin (n + 2) → C) (c : C) :
    ∀ x y, Reachable (Late i False) c x y ↔ ReflTransGen (InContext (Late i False) c) x y := by
  refine fun x y => ⟨fun ⟨c', h⟩ => ?_, fun r => ⟨c, r.lift (fun x => (x, c)) fun _ _ h => h⟩⟩
  obtain rfl : y = x := NoExit.mem (U := {q | q.1 = x})
    (by rintro a b ha (h | h); exacts [h.1.trans ha, h.1.elim]) rfl h
  exact .refl

theorem late_not_fixed {i : Fin (n + 2) → C} (hi : Function.Injective i) :
    ¬ ∀ x y, Reachable (Late i True) (i 0) x y ↔ ReflTransGen (InContext (Late i True) (i 0)) x y := by
  intro h
  have go : ∀ k (hk : k < n + 2), ReflTransGen (Late i True) (false, i 0) (false, i ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => exact fun _ => .refl
    | succ k ih => exact fun hk => (ih (by omega)).tail (.inl ⟨rfl, _, _, rfl, rfl, rfl⟩)
  have := (h false true).1 ⟨i (Fin.last _), (go (n + 1) (by omega)).tail (.inr ⟨trivial, rfl, rfl⟩)⟩
  rcases this.cases_head with h | ⟨_, ⟨-, j, k, h, h1, h2⟩ | h, _⟩
  · exact Bool.noConfusion h
  · have := hi (h1.symm.trans h2); subst this; omega
  · exact absurd (congrArg Fin.val (hi h.2.1)) (by simp)

theorem no_criterion_ignoring_context {i : Fin (n + 2) → C} (hi : Function.Injective i)
    (K : (Bool × C → Bool × C → Prop) → Prop)
    (hK : ∀ T T' : Bool × C → Bool × C → Prop, (∀ p q, p.2 ≠ i (Fin.last _) → (T p q ↔ T' p q)) → (K T ↔ K T')) :
    ¬ ∀ T, K T ↔ ∀ x y, Reachable T (i 0) x y ↔ ReflTransGen (InContext T (i 0)) x y := fun h =>
  late_not_fixed hi ((h _).1 ((hK _ _ fun _ q hp => late_congr hp q).1 ((h _).2 (late_fixed i _))))

theorem no_criterion_within_radius {i : Fin (n + 2) → C} (hi : Function.Injective i)
    (K : (Bool × C → Bool × C → Prop) → Prop)
    (hK : ∀ T T' : Bool × C → Bool × C → Prop,
      (∀ x k p, k ≤ n → Steps T k (x, i 0) p → ∀ q, T p q ↔ T' p q) → (K T ↔ K T')) :
    ¬ ∀ T, K T ↔ ∀ x y, Reachable T (i 0) x y ↔ ReflTransGen (InContext T (i 0)) x y := by
  intro h
  have ctx : ∀ {k p q}, Steps (Late i False) k p q → ∀ j, p.2 = i j →
      ∃ l : Fin (n + 2), l.val = j.val + k ∧ q.2 = i l := by
    intro k p q hp
    induction hp with
    | nil => exact fun j hj => ⟨j, rfl, hj⟩
    | cons hs _ ih =>
      rcases hs with ⟨-, j', l, hl, h1, h2⟩ | hs
      · intro j hj
        obtain rfl := hi (hj.symm.trans h1)
        obtain ⟨m, hm, e⟩ := ih l h2
        exact ⟨m, by omega, e⟩
      · exact hs.1.elim
  refine late_not_fixed hi ((h _).1 ((hK (Late i False) (Late i True) fun x k p hk hp q =>
    late_congr (fun hl => ?_) q).1 ((h _).2 (late_fixed i _))))
  obtain ⟨l, hl', e⟩ := ctx hp 0 rfl
  have := congrArg Fin.val (hi (hl.symm.trans e))
  simp at this hl'
  omega

end Examples.LateExit

end Cascade.Excursion.Confinement
