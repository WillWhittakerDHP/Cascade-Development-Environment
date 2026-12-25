import Cascade.Reference.Search

/-!
# Reading the last accumulator of a chain

`Cascade.Chain.chain_sound` and `Cascade.chain_equiv` name the last accumulator by the index `i + gs.length - 1`, and
assume `gs ≠ []`; for the empty list both fail (`chain_sound_nil`, `chain_equiv_nil`).  With `lastAcc` in place of the
index both hold for every list (`eval_lastAcc`, `lastAcc_equiv`).
-/

set_option autoImplicit false

namespace Cascade.Ground
open G Chain

/-- The last accumulator of `Cascade.Chain.chain o i prev gs`: `prev` itself when `gs` is empty. -/
def lastAcc : ℕ → G → List G → G
  | _, prev, [] => prev
  | i, _, _ :: gs => lastAcc (i + 1) (.bit (.aux i)) gs

theorem lastAcc_of_ne_nil : ∀ {gs : List G} (i : ℕ) (prev : G), gs ≠ [] →
    lastAcc i prev gs = .bit (.aux (i + gs.length - 1))
  | [_], _, _, _ => rfl
  | _ :: g :: gs, i, _, _ => by
    rw [lastAcc, lastAcc_of_ne_nil (i + 1) _ (List.cons_ne_nil g gs)]
    simp only [List.length_cons]
    congr 3
    omega

theorem eval_lastAcc (o : Bool) (w : GV → ℕ) : ∀ (gs : List G) (i : ℕ) (prev : G),
    (∀ c ∈ chain o i prev gs, c.eval w = true) → (lastAcc i prev gs).eval w = accB o (prev.eval w) (gs.map (·.eval w))
  | [], _, _, _ => rfl
  | g :: gs, i, prev, h => by
    rw [lastAcc_of_ne_nil i prev (List.cons_ne_nil g gs)]
    exact chain_sound o w _ i prev (List.cons_ne_nil g gs) h

theorem lastAcc_equiv (vs : List GV) (dom : GV → List ℕ) (hdomaux : ∀ j, dom (.aux j) = [0, 1])
    (o : Bool) (P B : G) (gs rest : List G)
    (hP : ∀ u ∈ P.vars, ∀ j, u ≠ .aux j) (hgs : ∀ g ∈ gs, ∀ u ∈ g.vars, ∀ j, u ≠ .aux j)
    (hrest : ∀ c ∈ rest, ∀ u ∈ c.vars, ∀ j, u ≠ .aux j)
    (hB : ∀ w, B.eval w = accB o (unitB o) (gs.map (·.eval w))) (k : ℕ) :
    (∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧ (∀ c ∈ ansG P B :: rest, c.eval w = true) ∧ w .ans = k) ↔
    ∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧
      (∀ c ∈ ansG P (lastAcc 0 (unitG o) gs) :: (chain o 0 (unitG o) gs ++ rest), c.eval w = true) ∧ w .ans = k := by
  rcases eq_or_ne gs [] with rfl | hne
  · have e (w : GV → ℕ) : (ansG P B).eval w = (ansG P (unitG o)).eval w :=
      by
      simp only [ansG, eval, eval_mkAnd, eval_mkNot, hB w, eval_unitG]; rfl
    simp only [lastAcc, chain, List.nil_append, List.forall_mem_cons, e]
  · rw [lastAcc_of_ne_nil 0 _ hne, Nat.zero_add]
    exact chain_equiv vs dom hdomaux o P B gs rest hne hP hgs hrest hB k

theorem chain_sound_nil : ¬ ∀ (o : Bool) (w : GV → ℕ) (gs : List G) (i : ℕ) (prev : G),
    (∀ c ∈ chain o i prev gs, c.eval w = true) →
      (w (.aux (i + gs.length - 1)) != 0) = accB o (prev.eval w) (gs.map (·.eval w)) :=
  fun h => absurd (h true (fun _ => 0) [] 0 .tt (by simp [chain])) (by decide)

theorem chain_equiv_nil :
    let dom : GV → List ℕ := fun u => if u = .ans then [0, 1, 2] else [0, 1]
    (∀ w, G.tt.eval w = accB false (unitB false) (([] : List G).map (·.eval w))) ∧
    (¬ ∃ w : GV → ℕ, (∀ u ∈ [GV.ans], w u ∈ dom u) ∧ (∀ c ∈ [ansG .tt .tt], c.eval w = true) ∧ w .ans = 1) ∧
    ∃ w : GV → ℕ, (∀ u ∈ [GV.ans], w u ∈ dom u) ∧ (∀ c ∈ ansG .tt (.bit (.aux (([] : List G).length - 1))) ::
      (chain false 0 (unitG false) [] ++ []), c.eval w = true) ∧ w .ans = 1 := by
  refine ⟨fun _ => rfl, ?_, fun u => if u = .ans then 1 else 0, by simp, by simp [chain]; decide, by simp⟩
  rintro ⟨w, -, h, e⟩
  simp [ansG, eval, mkAnd, mkNot, e] at h

end Cascade.Ground
