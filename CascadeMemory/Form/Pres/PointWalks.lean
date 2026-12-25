import Form.Pres

/-!
# Which routes the bottom has

A route of the bottom is a sequence of known connections, each starting at the point where the one before it ends
(`ans_bot_iff_chain`).  At a holder that is not a point every known connection has a leaf of its own, so arriving
there does not give a departure.  No hypothesis on the presentation is needed for this.  That a completion lacking the
route exists exactly when the bottom lacks it does need sound containment and resolution (`Form.Pres.possNo_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

variable {P : Pres}

theorem exists_kE {e : Edge} (he : e ∈ P.known) : ∃ i < P.known.length, P.kE i = e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ⟨i, hi, by simp [kE, hi]⟩

theorem dstLeaf_eq_srcLeaf {i j : ℕ} (h : P.dstLeaf i = P.srcLeaf j) :
    (P.kE i).2 = (P.kE j).1 ∧ P.isPoint (P.kE i).2 = true := by
  have lt {x} := P.point_lt_base (x := x)
  unfold dstLeaf srcLeaf at h
  split_ifs at h with h1 h2 h2
  · exact ⟨h, h1⟩
  · have := lt h1; omega
  · have := lt h2; omega
  · omega

theorem ans_bot_iff_chain {S T : List ℕ} {ℓ : ℕ} : P.Ans P.bot S T ℓ ↔ ∃ e es,
    (∀ f ∈ e :: es, f ∈ P.known) ∧ (e :: es).IsChain (fun f g => f.2 = g.1 ∧ P.isPoint f.2 = true) ∧
      es.length < ℓ ∧ (∃ x ∈ S, x ∈ P.ups e.1) ∧ ∃ y ∈ T, y ∈ P.ups ((e :: es).getLast (by simp)).2 := by
  have edge {i} (hi : i < P.known.length) : (P.srcLeaf i, P.dstLeaf i) ∈ P.bot.E :=
    List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  have src {i x} (hi : i < P.known.length) : P.den P.bot x (P.srcLeaf i) ↔ x ∈ P.ups (P.kE i).1 := by
    simp [den, bot, P.botOwner_src hi]
  have dst {i x} (hi : i < P.known.length) : P.den P.bot x (P.dstLeaf i) ↔ x ∈ P.ups (P.kE i).2 := by
    simp [den, bot, P.botOwner_dst hi]
  constructor
  · rintro ⟨a, c, k, ⟨x, hx, ha⟩, ⟨y, hy, hc⟩, h1, hk, w⟩
    have key : ∀ {k a c}, Walk P.bot.E k a c → 1 ≤ k → ∃ i < P.known.length, a = P.srcLeaf i ∧ ∃ es,
        (∀ f ∈ P.kE i :: es, f ∈ P.known) ∧
        (P.kE i :: es).IsChain (fun f g => f.2 = g.1 ∧ P.isPoint f.2 = true) ∧ es.length + 1 = k ∧
        ∃ j < P.known.length, c = P.dstLeaf j ∧ P.kE j = (P.kE i :: es).getLast (by simp) := by
      intro k a c w
      induction w with
      | nil => omega
      | @cons k a m b he w ih =>
        intro _
        obtain ⟨i, hi, he⟩ := List.mem_map.1 he
        have hi := List.mem_range.1 hi
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain rfl | hk := Nat.eq_zero_or_pos k
        · cases w
          exact ⟨i, hi, rfl, [], by simpa using P.kE_mem hi, by simp, rfl, i, hi, rfl, rfl⟩
        · obtain ⟨j, hj, e, es, hes, hch, hl, l, hll, hb, hlast⟩ := ih hk
          exact ⟨i, hi, rfl, P.kE j :: es, by simpa [P.kE_mem hi] using hes,
            .cons_cons (dstLeaf_eq_srcLeaf e) hch, by simp [hl], l, hll, hb, by simpa using hlast⟩
    obtain ⟨i, hi, rfl, es, hes, hch, rfl, j, hj, rfl, hl⟩ := key w h1
    exact ⟨_, es, hes, hch, hk, ⟨x, hx, (src hi).1 ha⟩, y, hy, hl ▸ (dst hj).1 hc⟩
  · rintro ⟨e, es, hes, hch, hk, ⟨x, hx, ha⟩, y, hy, hc⟩
    have key : ∀ es i, i < P.known.length → (∀ f ∈ es, f ∈ P.known) →
        (P.kE i :: es).IsChain (fun f g => f.2 = g.1 ∧ P.isPoint f.2 = true) → ∃ j < P.known.length,
        P.kE j = (P.kE i :: es).getLast (by simp) ∧ Walk P.bot.E (es.length + 1) (P.srcLeaf i) (P.dstLeaf j) := by
      intro es
      induction es with
      | nil => exact fun i hi _ _ => ⟨i, hi, rfl, .cons (edge hi) (.nil _)⟩
      | cons f es ih =>
        intro i hi hf hch
        obtain ⟨j, hj, rfl⟩ := exists_kE (hf f (by simp))
        obtain ⟨⟨h1, h2⟩, hch⟩ := List.isChain_cons_cons.1 hch
        obtain ⟨l, hl, e, w⟩ := ih j hj (fun g hg => hf g (by simp [hg])) hch
        have : P.dstLeaf i = P.srcLeaf j := by simp [dstLeaf, srcLeaf, h2, ← h1]
        exact ⟨l, hl, by simpa using e, .cons (edge hi) (this ▸ w)⟩
    obtain ⟨i, hi, rfl⟩ := exists_kE (hes e (by simp))
    obtain ⟨j, hj, hl, w⟩ := key es i hi (fun f hf => hes f (by simp [hf])) hch
    exact ⟨_, _, _, ⟨x, hx, (src hi).2 ha⟩, ⟨y, hy, (dst hj).2 (hl ▸ hc)⟩, by omega, hk, w⟩

end Cascade.Form.Pres
