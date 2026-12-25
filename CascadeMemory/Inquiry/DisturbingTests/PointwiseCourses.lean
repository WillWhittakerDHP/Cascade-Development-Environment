import CascadeMemory.Inquiry.DisturbingTests.ForkExclusion
import CascadeMemory.Inquiry.DisturbingTests.ListReplacement

/-!
# A strategy for each state

Tests may alter what later tests read.  The following say exactly when a strategy for each state gives one fixed list
for all states.

* For every question on a family (`fixed_of_pointwise_iff_chains`): exactly when, however a strategy is assigned to
  each state, some list leaves together only states joined by a chain in which each link is a pair that the strategy
  of one of the two leaves together.
* For every demand on a family, where a state may have several acceptable responses (`fixed_of_pointwise_iff_cells`):
  exactly when, however a strategy is assigned to each state, some list has each of its cells inside the cell that the
  strategy of some state leaves around that state.
* For every set of pairs to be told apart, with countably many tests (`fixed_of_pointwise_iff_greatest`): exactly when
  one list tells apart all that any list does.

The condition on chains does not imply the condition on cells (`Overlap.chains_not_cells`).

Finitely many tests that alter no reading are a special case (`fixed_of_pointwise_of_read_effect`).  Finitely many
tests alone are not enough: with three states and tests that reset the state, each state has its strategy and no
single strategy settles (`Reset.pointwise`, `Reset.not_adaptive`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y : Type}

namespace Model
variable (M : Model X E Y)

/-- Each state has a strategy that tells it apart from every state it is paired with in `D`. -/
def Pointwise (D : Pairs X) : Prop := ∀ x, ∃ t : Tree E Y, ∀ x', D x x' → M.run t x ≠ M.run t x'

theorem fixed_of_pointwise_of_read_effect [Finite E]
    (h : ∀ e e' x, M.read e' (M.effect e x) = M.read e' x) {D : Pairs X} (hD : M.Pointwise D) : M.fixed D := by
  have hf : ∀ p e x, M.read e (M.final p x) = M.read e x := by
    intro p
    induction p with
    | nil => exact fun _ _ => rfl
    | cons a p ih => exact fun e x => (ih e _).trans (h a e x)
  cases nonempty_fintype E
  refine ⟨Finset.univ.toList, fun x x' hd heq => ?_⟩
  obtain ⟨t, ht⟩ := hD x
  refine ht x' hd (M.run_eq_of_read_final t fun p e => ?_)
  obtain ⟨q, r, hq⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ e))
  simpa only [hf] using (M.run_preset_eq_iff _ x x').1 heq q e ⟨r, by simp [hq]⟩

/-- What the strategy `s a` assigned to `a` leaves together with `a`, within `F`. -/
def LeftTogether (F : X → Prop) (s : X → Tree E Y) (a b : X) : Prop :=
  F a ∧ F b ∧ M.run (s a) a = M.run (s a) b

theorem fixed_of_pointwise_iff_chains (F : X → Prop) :
    (∀ (Z : Type) (q : X → Z), M.Pointwise (disagreements F q) → M.fixed (disagreements F q)) ↔
      ∀ s : X → Tree E Y, ∃ w : List E, ∀ x x', F x → F x' → M.run (preset w) x = M.run (preset w) x' →
        Relation.EqvGen (M.LeftTogether F s) x x' := by
  constructor
  · intro H s
    obtain ⟨w, hw⟩ := H _ (Quot.mk (M.LeftTogether F s)) fun x =>
      ⟨s x, fun x' ⟨hx, hx', hq⟩ he => hq (Quot.sound ⟨hx, hx', he⟩)⟩
    exact ⟨w, fun x x' hx hx' he => Quot.eqvGen_exact (by_contra fun hq => hw x x' ⟨hx, hx', hq⟩ he)⟩
  · intro H Z q hq
    choose s hs using hq
    obtain ⟨w, hw⟩ := H s
    refine ⟨w, fun x x' ⟨hx, hx', hne⟩ he => hne ?_⟩
    have key := hw x x' hx hx' he
    clear * - key hs
    induction key with
    | rel a b h => exact by_contra fun hn => hs a b ⟨h.1, h.2.1, hn⟩ h.2.2
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

theorem fixed_of_pointwise_iff_cells (F : X → Prop) :
    (∀ (Z : Type) (R : X → Z → Prop),
      (∀ x, F x → ∃ (t : Tree E Y) (z : Z), ∀ x', M.LeftTogether F (fun _ => t) x x' → R x' z) →
        ∃ w : List E, ∀ x, F x → ∃ z, ∀ x', M.LeftTogether F (fun _ => preset w) x x' → R x' z) ↔
      ∀ s : X → Tree E Y, ∃ w : List E, ∀ x, F x → ∃ y, ∀ x',
        M.LeftTogether F (fun _ => preset w) x x' → M.LeftTogether F s y x' := by
  constructor
  · intro H s
    exact H X (fun x' y => M.LeftTogether F s y x') fun x _ => ⟨s x, x, fun _ h => h⟩
  · intro H Z R h
    classical
    choose s z hs using h
    obtain ⟨w, hw⟩ := H fun x => if hx : F x then s x hx else .done ()
    refine ⟨w, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hw x hx
    have hFy := (hy x ⟨hx, hx, rfl⟩).1
    exact ⟨z y hFy, fun x' h => hs y hFy x' (by simpa [LeftTogether, hFy] using hy x' h)⟩

private theorem exists_injective_mem {A : ℕ → Set X} (hA : ∀ n, (A n).Infinite) :
    ∃ x : ℕ → X, Function.Injective x ∧ ∀ n, x n ∈ A n := by
  classical
  let c (n : ℕ) (ih : ∀ m, m < n → X) := (hA n).exists_notMem_finset (Finset.univ.image fun i : Fin n => ih i i.2)
  let x (n : ℕ) : X := Nat.strongRecOn n fun n ih => (c n ih).choose
  have hx (n : ℕ) : x n = (c n fun m _ => x m).choose := Nat.strongRecOn_eq _ _
  have hs (n : ℕ) := (c n fun m _ => x m).choose_spec
  have hne (m n : ℕ) (h : m < n) : x m ≠ x n := fun e =>
    (hs n).2 (hx n ▸ Finset.mem_image.2 ⟨⟨m, h⟩, Finset.mem_univ _, e⟩)
  refine ⟨x, fun m n e => ?_, fun n => hx n ▸ (hs n).1⟩
  rcases lt_trichotomy m n with h | h | h
  exacts [(hne m n h e).elim, h, (hne n m h e.symm).elim]

theorem fixed_of_pointwise_iff_greatest [Countable E] :
    (∀ D, M.Pointwise D → M.fixed D) ↔
      ∃ w : List E, ∀ w', M.Refines (fun _ => True) (preset w) (preset w') := by
  constructor
  · intro H
    by_contra hn
    have ext (w v : List E) (a b : X) (h : M.run (preset v) a ≠ M.run (preset v) b) :
        ∃ u, (∀ x y, M.run (preset w) x ≠ M.run (preset w) y → M.run (preset u) x ≠ M.run (preset u) y) ∧
          M.run (preset u) a ≠ M.run (preset u) b := by
      classical
      let s (x : X) := if x = a then v else w
      obtain ⟨u, hu⟩ := H (fun x y => M.run (preset (s x)) x ≠ M.run (preset (s x)) y)
        fun x => ⟨preset (s x), fun _ h => h⟩
      refine ⟨u, fun x y hxy => ?_, hu a b (by simpa [s] using h)⟩
      by_cases hx : x = a
      · have hy : y ≠ a := fun hy => hxy (by rw [hx, hy])
        exact (hu y x (by simpa [s, hy] using hxy.symm)).symm
      · exact hu x y (by simpa [s, hx] using hxy)
    let A (w : List E) : Set X :=
      {x | ∃ x' v, M.run (preset v) x ≠ M.run (preset v) x' ∧ M.run (preset w) x = M.run (preset w) x'}
    have hA (w : List E) : (A w).Infinite := by
      intro hf
      have fin (T : Finset (X × X)) : ∃ u,
          (∀ x y, M.run (preset w) x ≠ M.run (preset w) y → M.run (preset u) x ≠ M.run (preset u) y) ∧
            ∀ p ∈ T, ∀ v, M.run (preset v) p.1 ≠ M.run (preset v) p.2 →
              M.run (preset u) p.1 ≠ M.run (preset u) p.2 := by
        classical
        induction T using Finset.induction_on with
        | empty => exact ⟨w, fun _ _ h => h, by simp⟩
        | insert p T _ ih =>
          obtain ⟨u, h1, h2⟩ := ih
          by_cases hp : ∃ v, M.run (preset v) p.1 ≠ M.run (preset v) p.2
          · obtain ⟨v, hv⟩ := hp
            obtain ⟨u', h3, h4⟩ := ext u v _ _ hv
            refine ⟨u', fun x y h => h3 _ _ (h1 x y h), fun r hr v' hv' => ?_⟩
            rcases Finset.mem_insert.1 hr with rfl | hr
            · exact h4
            · exact h3 _ _ (h2 r hr v' hv')
          · refine ⟨u, h1, fun r hr v' hv' => ?_⟩
            rcases Finset.mem_insert.1 hr with rfl | hr
            · exact (hp ⟨v', hv'⟩).elim
            · exact h2 r hr v' hv'
      obtain ⟨u, h1, h2⟩ := fin (hf.prod hf).toFinset
      refine hn ⟨u, fun v x y _ _ he => by_contra fun hv => ?_⟩
      by_cases h : M.run (preset w) x = M.run (preset w) y
      · exact h2 (x, y) ((hf.prod hf).mem_toFinset.2 ⟨⟨y, v, hv, h⟩, ⟨x, v, Ne.symm hv, h.symm⟩⟩) v hv he
      · exact h1 x y h he
    obtain ⟨g, hg⟩ := exists_surjective_nat (List E)
    obtain ⟨x, hx, hm⟩ := exists_injective_mem fun n => hA (g n)
    choose x' v hv he using hm
    obtain ⟨w, hw⟩ := H (fun a b => ∃ n, a = x n ∧ b = x' n) fun a => by
      by_cases h : ∃ n, a = x n
      · obtain ⟨n, rfl⟩ := h
        refine ⟨preset (v n), ?_⟩
        rintro _ ⟨m, hnm, rfl⟩
        obtain rfl := hx hnm
        exact hv n
      · exact ⟨.done (), fun _ ⟨n, hn, _⟩ => (h ⟨n, hn⟩).elim⟩
    obtain ⟨n, rfl⟩ := hg w
    exact hw _ _ ⟨n, rfl, rfl⟩ (he n)
  · rintro ⟨w, hw⟩ D hD
    refine ⟨w, fun x x' hd he => ?_⟩
    obtain ⟨t, ht⟩ := hD x
    exact ht x' hd (M.refines_of_greatest hw t x x' trivial trivial he)

end Model

namespace Reset

/-- Three states; test `i` asks whether the state is `i` and then resets it to `0`. -/
def model : Model (Fin 3) (Fin 3) Bool where
  read i x := decide (x = i)
  effect _ _ := 0

theorem pointwise : model.Pointwise (disagreements (fun _ => True) id) := by
  intro x
  refine ⟨.ask x fun _ => .done (), fun x' ⟨_, _, hne⟩ h => hne ?_⟩
  simp only [Model.run, model, decide_true, List.cons.injEq, and_true] at h
  exact (of_decide_eq_true h.symm).symm

theorem not_adaptive : ¬ model.adaptive (disagreements (fun _ => True) id) := by
  rintro ⟨_ | ⟨e, k⟩, ht⟩
  · exact ht 0 1 ⟨trivial, trivial, by decide⟩ rfl
  · fin_cases e
    · exact ht 1 2 ⟨trivial, trivial, by decide⟩ (by simp [Model.run, model])
    · exact ht 0 2 ⟨trivial, trivial, by decide⟩ (by simp [Model.run, model])
    · exact ht 0 1 ⟨trivial, trivial, by decide⟩ (by simp [Model.run, model])

end Reset

namespace Overlap

/-- Four states; the three tests read `0001`, `0011` and `0101` on them in order, and each resets the state to `0`. -/
def model : Model (Fin 4) (Fin 3) Bool where
  read e x := ![![false, false, false, true], ![false, false, true, true], ![false, true, false, true]] e x
  effect _ _ := 0

/-- The states `a` and `b` have the same reading under the test `e`, if there is one. -/
private def same (e : Option (Fin 3)) (a b : Fin 4) : Bool := e.all fun e => model.read e a == model.read e b

private theorem run_eq_iff (t : Tree (Fin 3) Bool) (a b : Fin 4) :
    model.run t a = model.run t b ↔ same (t.next []) a b = true := by
  cases t with
  | done => simp [Model.run, same, Tree.next]
  | ask e k =>
    simp only [Model.run, same, Tree.next, Option.all_some, beq_iff_eq, List.cons.injEq]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; rfl⟩⟩

theorem chains_not_cells :
    (∀ s : Fin 4 → Tree (Fin 3) Bool, ∃ w : List (Fin 3), ∀ x x',
      model.run (preset w) x = model.run (preset w) x' →
        Relation.EqvGen (model.LeftTogether (fun _ => True) s) x x') ∧
    ∃ s : Fin 4 → Tree (Fin 3) Bool, ∀ w : List (Fin 3), ∃ x, ∀ y, ∃ x',
      model.LeftTogether (fun _ => True) (fun _ => preset w) x x' ∧
        ¬ model.LeftTogether (fun _ => True) s y x' := by
  constructor
  · intro s
    have key : ∀ a b c d : Option (Fin 3), ∃ e : Fin 3, ∀ x x', same (some e) x x' = true → ∃ u v,
        (same (![a, b, c, d] x) x u || same (![a, b, c, d] u) u x) = true ∧
        (same (![a, b, c, d] u) u v || same (![a, b, c, d] v) v u) = true ∧
        (same (![a, b, c, d] v) v x' || same (![a, b, c, d] x') x' v) = true := by decide +kernel
    obtain ⟨e, he⟩ := key ((s 0).next []) ((s 1).next []) ((s 2).next []) ((s 3).next [])
    have hs (y : Fin 4) :
        ![(s 0).next [], (s 1).next [], (s 2).next [], (s 3).next []] y = (s y).next [] := by
      fin_cases y <;> rfl
    simp only [hs, Bool.or_eq_true, ← run_eq_iff] at he
    have link {a b : Fin 4} (h : model.run (s a) a = model.run (s a) b ∨ model.run (s b) b = model.run (s b) a) :
        Relation.EqvGen (model.LeftTogether (fun _ => True) s) a b :=
      h.elim (fun h => .rel _ _ ⟨trivial, trivial, h⟩) fun h => .symm _ _ (.rel _ _ ⟨trivial, trivial, h⟩)
    refine ⟨[e], fun x x' h => ?_⟩
    obtain ⟨u, v, h₁, h₂, h₃⟩ := he x x' ((run_eq_iff (preset [e]) x x').1 h)
    exact ((link h₁).trans _ _ _ (link h₂)).trans _ _ _ (link h₃)
  · refine ⟨fun y => preset [![1, 1, 2, 0] y], fun w => ?_⟩
    have key : ∀ e : Option (Fin 3), ∃ x, ∀ y, ∃ x', same e x x' = true ∧
        ¬ same (some (![1, 1, 2, 0] y)) y x' = true := by decide +kernel
    obtain ⟨x, hx⟩ := key ((preset w).next [])
    refine ⟨x, fun y => (hx y).imp fun x' h => ⟨⟨trivial, trivial, (run_eq_iff _ _ _).2 h.1⟩, fun hy => h.2 ?_⟩⟩
    exact (run_eq_iff _ _ _).1 hy.2.2

end Overlap

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
