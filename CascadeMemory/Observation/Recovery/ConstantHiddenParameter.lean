import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Distinguishing words when the hidden parameter never changes

A visible state in a set of `n` elements evolves by input letters and a hidden parameter that stays fixed.  Any two
configurations that some input word distinguishes are distinguished by one of length at most `n`, whatever the set of
parameters (`exists_word_length_le_card`), and for `n ≥ 2` no smaller bound holds even with one input (`card_attained`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.ConstantHiddenParameter

theorem exists_word_length_le_card {Q D U : Type*} [Fintype Q] (F : U → Q → D → Q) (q q' : Q) (d d' : D)
    (h : ∃ w : List U, w.foldl (fun q u => F u q d) q ≠ w.foldl (fun q u => F u q d') q') :
    ∃ w : List U, w.length ≤ Fintype.card Q ∧
      w.foldl (fun q u => F u q d) q ≠ w.foldl (fun q u => F u q d') q' := by
  classical
  obtain ⟨w, hw, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun w : List U => w.foldl (fun q u => F u q d) q ≠ w.foldl (fun q u => F u q d') q') List.length h
  have hlt : ∀ v : List U, v.length < w.length →
      v.foldl (fun q u => F u q d) q = v.foldl (fun q u => F u q d') q' := fun v hv => by
    by_contra hne
    exact absurd (hmin hne hv.le) (by omega)
  refine ⟨w, ?_, hw⟩
  -- the visible states before the last letter are distinct, since a repetition could be cut out
  have key : ∀ i j : Fin w.length, i < j → (w.take i).foldl (fun q u => F u q d) q ≠
      (w.take j).foldl (fun q u => F u q d) q := fun i j hij e => hw <| by
    have h1 := hlt (w.take i) (by simp)
    have h2 := hlt (w.take j) (by simp)
    have h3 := hlt (w.take i ++ w.drop j) (by simp; omega)
    rw [List.foldl_append, List.foldl_append, ← h1, e] at h3
    rw [← List.take_append_drop j w, List.foldl_append, List.foldl_append, ← h2, h3]
  simpa using Fintype.card_le_of_injective (fun i : Fin w.length => (w.take i).foldl (fun q u => F u q d) q)
    fun i j e => by
      rcases lt_trichotomy i j with h | h | h
      exacts [(key i j h e).elim, h, (key j i h e.symm).elim]

theorem card_attained (n : ℕ) (hn : 2 ≤ n) :
    ∃ (F : Unit → Fin n → Bool → Fin n) (q : Fin n),
      (∃ w : List Unit, w.foldl (fun q u => F u q true) q ≠ w.foldl (fun q u => F u q false) q) ∧
        ∀ w : List Unit, w.foldl (fun q u => F u q true) q ≠ w.foldl (fun q u => F u q false) q →
          n ≤ w.length := by
  let F : Unit → Fin n → Bool → Fin n := fun _ q d =>
    if h : q + 1 < n then ⟨q + 1, h⟩ else if d then ⟨0, by omega⟩ else q
  have key : ∀ k (hk : k < n) (d : Bool), (List.replicate k ()).foldl (fun q u => F u q d) ⟨0, by omega⟩ = ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro hk d; rw [List.replicate_succ', List.foldl_append, ih (by omega)]; simp [F, hk]
  refine ⟨F, ⟨0, by omega⟩, ⟨List.replicate (n - 1 + 1) (), ?_⟩, fun w hw => ?_⟩
  · rw [List.replicate_succ', List.foldl_append, List.foldl_append, key _ (by omega), key _ (by omega)]
    simp [F, show ¬ n - 1 + 1 < n by omega]
    omega
  · by_contra h
    rw [List.eq_replicate_of_mem (a := ()) (l := w) (by simp)] at hw
    exact hw (by rw [key _ (by omega), key _ (by omega)])

end Cascade.Observation.Recovery.ConstantHiddenParameter
