import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card
import Mathlib.Order.Ideal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Tactic

/-!
# Goals that are kept once reached and never out of reach

Positions are ordered by a reflexive and transitive relation: a later position is one that can be reached from an
earlier one.  Lists under extension are the leading case.

* If every position whose rank is not `0` can be followed, at cost at most `n`, by one of smaller rank, then rank `0`
  is reached from `p` at cost at most `n` times the rank of `p` (`exists_rank_zero`).
* So finitely many goals, each kept once reached and from every position reachable at cost at most `n`, are all reached
  together at cost at most `n` times their number (`exists_all_of_never_lost`).
* Countably many such goals in any preorder lie on one increasing sequence from any position, each reached at some stage
  and kept (`exists_monotone_seq_of_never_lost`).
* Countably many such goals on lists lie on one infinite sequence, along which each is reached at some stage and kept
  (`exists_course_of_never_lost`).  There need be no stage by which all are reached.
* Compactness does not replace finiteness: on the Cantor space there are goals, each an open condition on the point,
  kept once reached and always one letter away, that no list reaches for all points (`compact_never_lost_fails`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

theorem exists_rank_zero {P : Type*} {le : P → P → Prop} [Std.Refl le] [IsTrans P le] (cost : P → ℕ∞) (rank : P → ℕ)
    {n : ℕ∞} (h : ∀ p, rank p ≠ 0 → ∃ q, le p q ∧ cost q ≤ cost p + n ∧ rank q < rank p) (p : P) :
    ∃ q, le p q ∧ cost q ≤ cost p + rank p * n ∧ rank q = 0 := by
  induction hr : rank p using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    by_cases h0 : rank p = 0
    · exact ⟨p, refl p, le_self_add, h0⟩
    obtain ⟨q, hq, hl, hlt⟩ := h p h0
    obtain ⟨q', hq', hl', h0'⟩ := ih _ (hr ▸ hlt) q rfl
    refine ⟨q', _root_.trans hq hq', hl'.trans ?_, h0'⟩
    calc cost q + rank q * n ≤ cost p + n + rank q * n := by gcongr
      _ = cost p + ((rank q + 1 : ℕ) : ℕ∞) * n := by push_cast; ring
      _ ≤ _ := by gcongr; omega

theorem exists_all_of_never_lost {P A : Type*} {le : P → P → Prop} [Std.Refl le] [IsTrans P le] {good : P → A → Prop}
    (mono : ∀ {p q a}, le p q → good p a → good q a) (cost : P → ℕ∞) {n : ℕ∞} {S : Set A} (hS : S.Finite)
    (h : ∀ p, ∀ a ∈ S, ∃ q, le p q ∧ cost q ≤ cost p + n ∧ good q a) (p : P) :
    ∃ q, le p q ∧ cost q ≤ cost p + S.encard * n ∧ ∀ a ∈ S, good q a := by
  have fin (p) : {a ∈ S | ¬ good p a}.Finite := hS.subset fun _ h => h.1
  obtain ⟨q, hq, hl, h0⟩ := exists_rank_zero (le := le) cost (fun p => {a ∈ S | ¬ good p a}.ncard) (n := n)
    (fun p hp => by
      obtain ⟨a, ha, hg⟩ := (Set.ncard_pos (fin p)).1 (Nat.pos_of_ne_zero hp)
      obtain ⟨q, hq, hl, hg'⟩ := h p a ha
      exact ⟨q, hq, hl, Set.ncard_lt_ncard ⟨fun b hb => ⟨hb.1, fun k => hb.2 (mono hq k)⟩,
        fun hs => (hs ⟨ha, hg⟩).2 hg'⟩ (fin p)⟩) p
  refine ⟨q, hq, hl.trans ?_, fun a ha => by_contra fun hn => ?_⟩
  · gcongr; rw [(fin p).cast_ncard_eq]; exact Set.encard_le_encard fun _ h => h.1
  · exact ((Set.ncard_eq_zero (fin q)).1 h0).le ⟨ha, hn⟩

theorem exists_course_of_never_lost {A E : Type*} [Nonempty E] {good : List E → A → Prop}
    (mono : ∀ w v a, good w a → good (w ++ v) a) {S : Set A} (hS : S.Countable)
    (h : ∀ w, ∀ a ∈ S, ∃ v : List E, good (w ++ v) a) :
    ∃ s : ℕ → E, ∀ a ∈ S, ∃ k, ∀ m ≥ k, good (List.ofFn fun i : Fin m => s i) a := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have := hS.to_subtype
  have := Encodable.ofCountable (ℕ ⊕ S)
  let _ : Preorder (List E) :=
    { le := (· <+: ·), le_refl := fun _ => List.prefix_rfl, le_trans := fun _ _ _ => List.IsPrefix.trans }
  -- beside the goals, every length has to be exceeded
  let D : ℕ ⊕ S → Order.Cofinal (List E)
    | .inl n => ⟨{w | n ≤ w.length}, fun w => ⟨w ++ List.replicate n e₀, by simp, _, rfl⟩⟩
    | .inr a => ⟨{w | good w a}, fun w => (h w a a.2).elim fun v hv => ⟨w ++ v, hv, v, rfl⟩⟩
  let c := Order.sequenceOfCofinals [] D
  have pre {i j} (h : i ≤ j) : c i <+: c j := Order.sequenceOfCofinals.monotone [] D h
  have len (n : ℕ) : ∃ k, n ≤ (c k).length := ⟨_, Order.sequenceOfCofinals.encode_mem [] D (.inl n)⟩
  choose K hK using len
  let s (i : ℕ) : E := (c (K (i + 1)))[i]'(hK (i + 1))
  have hs (k) : List.ofFn (fun i : Fin (c k).length => s i) = c k := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, s]
    rcases le_total (K (i + 1)) k with h | h
    exacts [(pre h).getElem _, ((pre h).getElem _).symm]
  refine ⟨s, fun a ha => ?_⟩
  obtain ⟨k, hg⟩ : ∃ k, good (c k) a := ⟨_, Order.sequenceOfCofinals.encode_mem [] D (.inr ⟨a, ha⟩)⟩
  refine ⟨(c k).length, fun m hm => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [← hs] at hg
  simpa [List.ofFn_add] using mono _ (List.ofFn fun i : Fin d => s ((c k).length + i)) _ hg

/-- The list has at some place `t` a sequence that agrees with `x` up to `t`. -/
def Near (w : List (ℕ → Bool)) (x : ℕ → Bool) : Prop := ∃ t, ∃ h : t < w.length, ∀ i ≤ t, x i = w[t] i

theorem compact_never_lost_fails :
    IsCompact (Set.univ : Set (ℕ → Bool)) ∧ (∀ w, IsOpen {x | Near w x}) ∧ (∀ w v x, Near w x → Near (w ++ v) x) ∧
      (∀ w x, Near (w ++ [x]) x) ∧ ¬ ∃ w, ∀ x, Near w x := by
  refine ⟨isCompact_univ, fun w => ?_, ?_, fun w x => ⟨w.length, by simp, by simp⟩, ?_⟩
  · have : {x | Near w x} = ⋃ t, ⋃ h : t < w.length, ⋂ i ∈ Set.Iic t, {x | x i = w[t] i} := by ext; simp [Near]
    rw [this]
    exact isOpen_iUnion fun t => isOpen_iUnion fun h => (Set.finite_Iic t).isOpen_biInter fun i _ =>
      (isOpen_discrete (α := Bool) {w[t] i}).preimage (f := fun x : ℕ → Bool => x i) (continuous_apply i)
  · rintro w v x ⟨t, h, hx⟩
    exact ⟨t, by simp; omega, by simpa [List.getElem_append_left h] using hx⟩
  · rintro ⟨w, hw⟩
    obtain ⟨t, h, hx⟩ := hw fun i => if h : i < w.length then !(w[i] i) else true
    simpa [h] using hx t le_rfl

theorem exists_monotone_seq_of_never_lost {P A : Type*} [Preorder P] {good : P → A → Prop}
    (mono : ∀ {p q a}, p ≤ q → good p a → good q a) {S : Set A} (hS : S.Countable)
    (h : ∀ p, ∀ a ∈ S, ∃ q, p ≤ q ∧ good q a) (p : P) :
    ∃ s : ℕ → P, Monotone s ∧ s 0 = p ∧ ∀ a ∈ S, ∃ k, ∀ m ≥ k, good (s m) a := by
  have := hS.to_subtype
  have := Encodable.ofCountable S
  let D (a : S) : Order.Cofinal P := ⟨{q | good q a}, fun p => (h p a a.2).imp fun _ h => ⟨h.2, h.1⟩⟩
  exact ⟨Order.sequenceOfCofinals p D, Order.sequenceOfCofinals.monotone p D, rfl, fun a ha =>
    ⟨_, fun m hm => mono (Order.sequenceOfCofinals.monotone p D hm)
      (Order.sequenceOfCofinals.encode_mem p D ⟨a, ha⟩)⟩⟩

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
