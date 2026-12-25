import CascadeMemory.Withdrawal.LayeredPaths.LayeredProfiles
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Layered paths whose transitions share reports

If a report may block several transitions, the withdrawals that open a layered path can be the sets that meet each of
`m ≥ 1` given sets of reports (`staged_avail_iff`), even when both ends open separately, a transition has at most one
blocker and an internal layer has two values more than the sets have members (`staged_separate`).  For the edges of a
graph with at least one edge these are its vertex covers (`exists_layered_vertexCover`): for `q` edges the path has
`2 * q + 1` links, two for each edge and one more, and internal layers of at most four values.

If no report blocks transitions of two links, the least size of a withdrawal that opens the path is the least total
number of blockers along a possible path (`Layered.isLeast_card_avail_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {m : ℕ} {ρ β : Type} [Fintype β] [DecidableEq β]

/-- Value `inr y` at layer `i + 1` chooses the member `e i y` of the `i`-th set, and is blocked by it.  `inl false`
waits before the first choice and `inl true` is reached after the last. -/
def staged (e : Fin m → β → ρ) (i : Fin (m + 1)) : Bool ⊕ β → Bool ⊕ β → Option (Finset ρ)
  | .inl a, .inl b => if a = b then some ∅ else none
  | .inl a, .inr y => if h : (i : ℕ) < m then if (i : ℕ) = 0 ∧ a = false then some {e ⟨i, h⟩ y} else none else none
  | .inr _, .inr y => if h : (i : ℕ) < m then some {e ⟨i, h⟩ y} else none
  | .inr _, .inl b => if (i : ℕ) = m ∧ b = true then some ∅ else none

theorem staged_avail_iff (hm : 0 < m) (e : Fin m → β → ρ) (W : Finset ρ) :
    (ofTable (staged e) (.inl false) (.inl true)).Avail W ↔ ∀ i, ∃ y, e i y ∈ W := by
  constructor
  · rintro ⟨q, hq, h0, hn⟩
    have inv : ∀ l : Fin (m + 2), q l = .inl false ∨ ((∃ z, q l = .inr z) ∧ ∀ i : Fin m, (i : ℕ) < l → ∃ y, e i y ∈ W) ∨
        ∀ i, ∃ y, e i y ∈ W := by
      intro l
      induction l using Fin.induction with
      | zero => exact .inl h0
      | succ j ih =>
        have hj := hq j
        have add (h : ∀ i : Fin m, (i : ℕ) < j → ∃ y, e i y ∈ W) (hjm : (j : ℕ) < m) {y : β} (hy : e ⟨j, hjm⟩ y ∈ W)
            (i : Fin m) (hi : (i : ℕ) < j.succ) : ∃ y, e i y ∈ W := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
          · exact h i h'
          · exact ⟨y, by rwa [show i = ⟨j, hjm⟩ from Fin.ext h']⟩
        rcases ih with h | ⟨⟨z, h⟩, hz⟩ | h
        · rw [h] at hj
          rcases hs : q j.succ with (_ | _) | w <;> rw [hs] at hj
          · exact .inl rfl
          · simp [staged] at hj
          · by_cases hj0 : (j : ℕ) = 0 <;> simp [staged, hj0, hm] at hj
            exact .inr (.inl ⟨⟨w, rfl⟩, add (by simp [hj0]) (hj0 ▸ hm) (by simpa [hj0] using hj)⟩)
        · rw [h] at hj
          rcases hs : q j.succ with (_ | _) | w <;> rw [hs] at hj
          · simp [staged] at hj
          · by_cases hjm : (j : ℕ) = m <;> simp [staged, hjm] at hj
            exact .inr (.inr fun i => hz i (by simp [hjm]))
          · by_cases hjm : (j : ℕ) < m <;> simp [staged, hjm] at hj
            exact .inr (.inl ⟨⟨w, rfl⟩, add hz hjm hj⟩)
        · exact .inr (.inr h)
    rcases inv (Fin.last _) with h | ⟨⟨_, h⟩, -⟩ | h
    · exact absurd (hn.symm.trans h) (by simp)
    · exact absurd (hn.symm.trans h) (by simp)
    · exact h
  · intro h
    choose y hy using h
    refine ⟨fun l => if h : 0 < (l : ℕ) ∧ (l : ℕ) ≤ m then .inr (y ⟨l - 1, by omega⟩) else
      .inl (decide (0 < (l : ℕ))), fun j => ?_, by simp, by simp⟩
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0 <;> rcases (Nat.lt_succ_iff.1 j.isLt).lt_or_eq with h1 | h1
    · simp [staged, h0, Nat.succ_le_iff.2 hm, hm, hy]
    · omega
    · simp [staged, h0, h1, h1.le, Nat.succ_le_iff.2 h1, hy]
    · simp [staged, h1, hm]

theorem staged_separate (hm : 0 < m) (e : Fin m → β → ρ) :
    let S := ofTable (staged e) (.inl false) (.inl true)
    S.H1 ∧ S.H2 ∧ ¬ S.Avail ∅ ∧ S.InternalCardLe (Fintype.card β + 2) ∧ ∀ i x y, (S.B i x y).card ≤ 1 := by
  refine ⟨⟨fun _ => .inl false, fun _ => by simp [staged], rfl⟩, ⟨fun _ => .inl true, fun _ => by simp [staged], rfl⟩,
    fun h => ?_, fun _ _ _ => by simp [add_comm], ?_⟩
  · obtain ⟨y, hy⟩ := (staged_avail_iff hm e ∅).1 h ⟨0, hm⟩
    simp at hy
  · rintro i (a | x) (b | y) <;> simp only [staged] <;> split_ifs <;> simp

theorem exists_layered_vertexCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊥) :
    ∃ S : Layered (2 * G.edgeFinset.card + 1) V, S.H1 ∧ S.H2 ∧ ¬ S.Avail ∅ ∧ S.InternalCardLe 4 ∧
      (∀ i x y, (S.B i x y).card ≤ 1) ∧ ∀ W : Finset V, S.Avail W ↔ G.IsVertexCover W := by
  rw [← G.dart_card_eq_twice_card_edges]
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 hG
  have hm : 0 < Fintype.card G.Dart := Fintype.card_pos_iff.2 ⟨⟨(a, b), hab⟩⟩
  let d := (Fintype.equivFin G.Dart).symm
  let e (i : Fin (Fintype.card G.Dart)) (b : Bool) : V := bif b then (d i).fst else (d i).snd
  obtain ⟨h1, h2, h3, h4, h5⟩ := staged_separate hm e
  refine ⟨_, h1, h2, h3, h4, h5, fun W => (staged_avail_iff hm e W).trans ?_⟩
  simp only [d.forall_congr_left, Bool.exists_bool, e, cond_true, cond_false, Equiv.apply_symm_apply]
  exact ⟨fun h v w hvw => (h ⟨(v, w), hvw⟩).symm, fun h x => (h x.adj).symm⟩

theorem Layered.isLeast_card_avail_iff {n : ℕ} {ρ : Type*} [DecidableEq ρ] (S : Layered n ρ)
    (hd : ∀ i j, i ≠ j → ∀ x y x' y', Disjoint (S.B i x y) (S.B j x' y')) (m : ℕ) :
    IsLeast {c | ∃ W, S.Avail W ∧ W.card = c} m ↔
      IsLeast {c | ∃ p : S.Path, (∀ i, S.poss i (p i.castSucc) (p i.succ)) ∧ p 0 = S.lo ∧ p (Fin.last n) = S.ro ∧
        ∑ i, (S.B i (p i.castSucc) (p i.succ)).card = c} m := by
  have hb (p : S.Path) : (S.blk p).card = ∑ i, (S.B i (p i.castSucc) (p i.succ)).card :=
    card_biUnion fun i _ j _ h => hd i j h _ _ _ _
  have h1 {c} (h : ∃ p : S.Path, (∀ i, S.poss i (p i.castSucc) (p i.succ)) ∧ p 0 = S.lo ∧ p (Fin.last n) = S.ro ∧
      ∑ i, (S.B i (p i.castSucc) (p i.succ)).card = c) : ∃ W, S.Avail W ∧ W.card = c := by
    obtain ⟨p, hp, h0, hn, rfl⟩ := h
    exact ⟨S.blk p, ⟨p, S.avl_iff.2 ⟨hp, subset_rfl⟩, h0, hn⟩, hb p⟩
  have h2 {W} (h : S.Avail W) : ∃ c ≤ W.card, ∃ p : S.Path, (∀ i, S.poss i (p i.castSucc) (p i.succ)) ∧
      p 0 = S.lo ∧ p (Fin.last n) = S.ro ∧ ∑ i, (S.B i (p i.castSucc) (p i.succ)).card = c := by
    obtain ⟨p, hp, h0, hn⟩ := h
    rw [S.avl_iff] at hp
    exact ⟨_, hb p ▸ card_le_card hp.2, p, hp.1, h0, hn, rfl⟩
  constructor
  · rintro ⟨⟨W, hW, rfl⟩, hm⟩
    obtain ⟨c, hc, hp⟩ := h2 hW
    exact ⟨hc.antisymm (hm (h1 hp)) ▸ hp, fun c hc => hm (h1 hc)⟩
  · rintro ⟨hp, hm⟩
    refine ⟨h1 hp, ?_⟩
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨c, hc, hp⟩ := h2 hW
    exact (hm hp).trans hc

end Cascade.Withdrawal.LayeredPaths
