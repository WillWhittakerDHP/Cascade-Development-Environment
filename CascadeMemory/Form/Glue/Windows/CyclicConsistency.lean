import CascadeMemory.Form.Glue.JoinInterface
import CascadeMemory.Form.Glue.Windows.JoinDependency

/-!
# How many windows must be consistent together

On the cycle of `n + 2` Boolean constituents, with the windows `{i, i + 1}`, some family of local sets is
realized on every proper subfamily of the windows and not on all of them.  So for every `k ≥ 2` consistency
of each `k` windows together is weaker than consistency of each `k + 1`.  Realization on each
pair gives join-consistency, so when the readings can be eliminated one by one an attainable family realized
on each pair is realized.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.CyclicConsistency

open JoinDependency (res Realized)

theorem cycle_realized_on_proper_only (n : ℕ) :
    let U : Fin (n + 2) → Set (Fin (n + 2)) := fun i => {i, i + 1}
    ∃ e : ∀ i, Set (U i → Bool),
      (∀ J : Set (Fin (n + 2)), J ≠ Set.univ →
        ∃ G, Realized (V := fun _ => Bool) Set.univ (fun i : J => U i) (fun i : J => e i) G) ∧
      ¬ ∃ G, Realized (V := fun _ => Bool) Set.univ U e G := by
  intro U
  -- the two members of a window agree, except in the last window
  let T : Fin (n + 2) → Bool := fun i => i == Fin.last _
  let e : ∀ i, Set (U i → Bool) :=
    fun i => {x | x ⟨i + 1, Or.inr rfl⟩ = (x ⟨i, Or.inl rfl⟩ ^^ T i)}
  refine ⟨e, fun J hJ => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (Set.ne_univ_iff_exists_notMem J).1 hJ
    refine ⟨{g | ∀ i, i ≠ m → g (i + 1) = (g i ^^ T i)}, Set.subset_univ _, fun ⟨i, hi⟩ => ?_⟩
    have him : i ≠ m := fun h => hm (h ▸ hi)
    refine Set.Subset.antisymm ?_ fun x (hx : _ = _) => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact hg i him
    -- cut at `m`, one assignment satisfies the other windows, and so does its complement
    · have hd : ∀ j, j ≠ m → decide (m < j + 1) = (decide (m < j) ^^ T j) := by
        intro j hj
        induction j using Fin.lastCases with
        | last => simp [T, Fin.last_add_one, Fin.lt_last_iff_ne_last, hj.symm]
        | cast j =>
          have : (j.castSucc == Fin.last (n + 1)) = false := by simp [Fin.castSucc_ne_last]
          simp only [T, this, Bool.xor_false, Fin.coeSucc_eq_succ, decide_eq_decide]
          rw [← Fin.le_castSucc_iff]
          exact ⟨fun h => lt_of_le_of_ne h hj.symm, le_of_lt⟩
      refine ⟨fun p => decide (m < p) ^^ (decide (m < i) ^^ x ⟨i, Or.inl rfl⟩), fun j hj => ?_, ?_⟩
      · simp only [hd j hj]
        cases decide (m < j) <;> cases T j <;> simp
      · funext ⟨p, hp⟩
        obtain hp | hp : p = i ∨ p = i + 1 := hp <;> subst hp
        · simp [res]
        · simp only [res, hd i him, show x ⟨i + 1, _⟩ = _ from hx]
          cases decide (m < i) <;> cases T i <;> simp
  · rintro ⟨G, -, hG⟩
    obtain ⟨g, hg, -⟩ : (fun p => decide (p.1 ≠ 0) && T 0 : U 0 → Bool) ∈ _ :=
      (hG 0).superset (by simp [e])
    have h : ∀ i, g (i + 1) = (g i ^^ T i) := fun i => (hG i).subset ⟨g, hg, rfl⟩
    have h0 : ∀ i, g i = g 0 := fun i => by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => rw [← Fin.coeSucc_eq_succ, h, ih]; simp [T, beq_eq_false_iff_ne.2 (Fin.castSucc_ne_last j)]
    have := h (Fin.last _)
    simp [T, h0 (Fin.last _), h0 (_ + _)] at this

end Cascade.Form.Glue.Windows.CyclicConsistency

namespace Cascade.Form.Glue.JoinInterface

theorem joinConsistent_of_realizedOn_pairs {S : Type} {ι : Type*} {L : ι → Type} {v : ∀ i, S → L i}
    {R : Set ι} {e : ∀ i, Set (L i)} (h : ∀ k ∈ R, ∀ l ∈ R, k ≠ l → RealizedOn v {k, l} e) :
    JoinConsistent v R e := by
  intro k hk l hl hkl
  have hr := h k hk l hl hkl
  refine jimg_eq_iff.2 ⟨fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨u, hu, hus⟩ := (hr k (Or.inl rfl)).superset hs
    exact ⟨u, hu l (Or.inr rfl), joinSetoid_of_left hus.symm⟩
  · obtain ⟨u, hu, hut⟩ := (hr l (Or.inr rfl)).superset ht
    exact ⟨u, hu k (Or.inl rfl), joinSetoid_of_right hut⟩

end Cascade.Form.Glue.JoinInterface
