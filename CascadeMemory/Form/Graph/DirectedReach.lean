import Mathlib.Logic.Relation

/-!
# Reachability of a directed network, tested by adding and deleting arcs

A network is a binary relation on a type of labels; reachability allows paths of length zero.

* Adding an arc `y → x` puts `x` and `y` in one strongly connected component exactly when `y` was reachable from `x`
  (`returnLink`). Two networks have the same strongly connected components after every finite word of single additions
  exactly when they have the same reachability (`togetherFutures`).
* Overlaying `probe x y` makes the whole network strongly connected exactly when `y` was reachable from `x` (`oneBit`).
  Two networks agree on strong connectedness under every overlay exactly when they have the same reachability
  (`oneBitFutures`).
* An additional arc `x → y` leaves reachability as it is exactly when `y` was reachable from `x` (`reach_add_eq_iff`),
  and exactly then it changes the answer of `oneBit` under no overlay (`redundant_iff_reach`).  In
  particular a loop never does, and no deletion mask followed by an overlay detects one (`loops_invisible`).
* Deleting all arcs but one pair of distinct points and then overlaying `probe` tests whether that pair is an arc
  (`mixedTest`).

The carrier is arbitrary, and on an infinite one an overlay or a mask can change infinitely many arcs.
-/

open Relation

namespace Cascade.Form.Graph.DirectedReach

variable {V : Type*}

abbrev Graph (V : Type*) := V → V → Prop
/-- `G` with the arc `u → v` added. -/
def add (G : Graph V) (u v : V) : Graph V := fun i j => G i j ∨ i = u ∧ j = v
abbrev reach (G : Graph V) := ReflTransGen G
def together (G : Graph V) (x y : V) := reach G x y ∧ reach G y x

theorem noNewFromTarget (G : Graph V) (y x z : V) (h : reach (add G y x) x z) :
    reach G x z := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    rcases h with e | ⟨_, rfl⟩
    · exact ih.tail e
    · exact .refl

theorem returnLink (G : Graph V) (x y : V) :
    together (add G y x) x y ↔ reach G x y := by
  constructor
  · intro h
    exact noNewFromTarget G y x y h.1
  · intro h
    refine ⟨?_, ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)⟩
    exact ReflTransGen.mono (r := G) (p := add G y x) (fun _ _ h' => Or.inl h') _ _ h

def run (G : Graph V) : List (V × V) → Graph V
| [] => G
| (a,b)::w => run (add G a b) w

theorem add_reach_mono (G H : Graph V) (u v : V) (h : reach G ≤ reach H) :
    reach (add G u v) ≤ reach (add H u v) := by
  apply ReflTransGen.lift' (p := add H u v) id
  intro i j he
  rcases he with e | ⟨rfl, rfl⟩
  · exact ReflTransGen.mono (r := H) (p := add H u v)
      (fun _ _ k => Or.inl k) i j (h i j (.single e))
  · exact ReflTransGen.single (Or.inr ⟨rfl,rfl⟩)

theorem run_reach_mono (G H : Graph V) (w : List (V × V)) (h : reach G ≤ reach H) :
    reach (run G w) ≤ reach (run H w) := by
  induction w generalizing G H with
  | nil => exact h
  | cons e w ih =>
    rcases e with ⟨u,v⟩
    exact ih _ _ (add_reach_mono G H u v h)

theorem togetherFutures (G H : Graph V) :
    (∀ w, together (run G w) = together (run H w)) ↔ reach G = reach H := by
  constructor
  · intro h
    funext x y
    apply propext
    rw [← returnLink G x y, ← returnLink H x y]
    exact iff_of_eq (congrFun (congrFun (h [(y,x)]) x) y)
  · intro h w
    have he : reach (run G w) = reach (run H w) := by
      funext i j
      apply propext
      exact ⟨run_reach_mono G H w (by rw [h]; exact fun _ _ e => e) i j,
             run_reach_mono H G w (by rw [h]; exact fun _ _ e => e) i j⟩
    unfold together
    rw [he]

def allConnected (G : Graph V) := ∀ u v, reach G u v
def overlay (G K : Graph V) : Graph V := fun i j => G i j ∨ K i j

/-- Send every vertex into x and put every vertex within one step of y. -/
def probe (x y : V) : Graph V := fun i j => j = x ∨ i = y

theorem probeBound (G : Graph V) (x y z : V) (h : reach (overlay G (probe x y)) x z) :
    reach G x z ∨ reach G x y := by
  induction h with
  | refl => exact Or.inl .refl
  | tail _ e ih =>
    rcases ih with hi | hi
    · rcases e with old | rfl | rfl
      · exact Or.inl (hi.tail old)
      · exact Or.inl .refl
      · exact Or.inr hi
    · exact Or.inr hi

theorem oneBit (G : Graph V) (x y : V) :
    allConnected (overlay G (probe x y)) ↔ reach G x y := by
  constructor
  · intro h
    exact (probeBound G x y y (h x y)).elim id id
  · intro h u v
    have h₁ : reach (overlay G (probe x y)) u x := .single (Or.inr (Or.inl rfl))
    have h₂ : reach (overlay G (probe x y)) x y := ReflTransGen.mono
      (r := G) (p := overlay G (probe x y)) (fun _ _ e => Or.inl e) x y h
    have h₃ : reach (overlay G (probe x y)) y v := .single (Or.inr (Or.inr rfl))
    exact h₁.trans (h₂.trans h₃)

theorem overlay_reach_mono (G H K : Graph V) (h : reach G ≤ reach H) :
    reach (overlay G K) ≤ reach (overlay H K) := by
  apply ReflTransGen.lift' (p := overlay H K) id
  intro i j he
  rcases he with e | e
  · exact ReflTransGen.mono (r := H) (p := overlay H K)
      (fun _ _ k => Or.inl k) i j (h i j (.single e))
  · exact ReflTransGen.single (Or.inr e)

theorem oneBitFutures (G H : Graph V) :
    (∀ K, allConnected (overlay G K) ↔ allConnected (overlay H K)) ↔ reach G = reach H := by
  constructor
  · intro h
    funext x y
    apply propext
    rw [← oneBit G x y, ← oneBit H x y]
    exact h (probe x y)
  · intro h K
    exact ⟨fun g i j => overlay_reach_mono G H K (by rw [h]; exact fun _ _ e => e) i j (g i j),
           fun g i j => overlay_reach_mono H G K (by rw [h]; exact fun _ _ e => e) i j (g i j)⟩

theorem reach_add_eq_iff (G : Graph V) (x y : V) : reach (add G x y) = reach G ↔ reach G x y := by
  refine ⟨fun h => h ▸ .single (.inr ⟨rfl, rfl⟩), fun h => ?_⟩
  funext i j
  refine propext ⟨ReflTransGen.lift' (p := G) id ?_ i j, ReflTransGen.mono (fun _ _ e => Or.inl e) i j⟩
  rintro i j (e | ⟨rfl, rfl⟩)
  · exact .single e
  · exact h

theorem redundant_iff_reach (G : Graph V) (x y : V) :
    (∀ K, allConnected (overlay (add G x y) K) ↔ allConnected (overlay G K)) ↔
    reach G x y :=
  (oneBitFutures ..).trans (reach_add_eq_iff G x y)

def keep (G D : Graph V) : Graph V := fun i j => G i j ∧ D i j
def only (x y : V) : Graph V := fun i j => i = x ∧ j = y

theorem onlyBound (G : Graph V) (x y z : V) (h : reach (keep G (only x y)) x z) :
    x = z ∨ G x y := by
  cases h with
  | refl => exact .inl rfl
  | tail _ e =>
    rcases e with ⟨e, rfl, rfl⟩
    exact .inr e

theorem mixedTest (G : Graph V) (x y : V) (ne : x ≠ y) :
    allConnected (overlay (keep G (only x y)) (probe x y)) ↔ G x y := by
  rw [oneBit]
  exact ⟨fun h => (onlyBound G x y y h).resolve_left ne, fun h => .single ⟨h,rfl,rfl⟩⟩

theorem loops_invisible (G D K : Graph V) :
    allConnected (overlay (keep G D) K) ↔
      allConnected (overlay (keep (fun i j => G i j ∧ i ≠ j) D) K) := by
  have key : ∀ i j, reach (overlay (keep G D) K) i j →
      reach (overlay (keep (fun i j => G i j ∧ i ≠ j) D) K) i j := by
    intro i j h
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      rename_i b c _
      by_cases hbc : b = c
      · subst hbc; exact ih
      · rcases e with ⟨g, d⟩ | k
        · exact ih.tail (Or.inl ⟨⟨g, hbc⟩, d⟩)
        · exact ih.tail (Or.inr k)
  have back : ∀ i j, reach (overlay (keep (fun i j => G i j ∧ i ≠ j) D) K) i j →
      reach (overlay (keep G D) K) i j := by
    intro i j h
    refine Relation.ReflTransGen.mono ?_ i j h
    rintro a b (⟨⟨g, -⟩, d⟩ | k)
    · exact Or.inl ⟨g, d⟩
    · exact Or.inr k
  exact ⟨fun h u v => key u v (h u v), fun h u v => back u v (h u v)⟩

end Cascade.Form.Graph.DirectedReach
