import Form.OpenGlue.LocalCases

/-!
# Replaced pieces that leave the interface answers unchanged

A piece `E₁` of a graph is replaced by `E₁'`, both meeting the rest `E₂` only at leaves of the interface `I`.  The
bounded route answers between interface leaves are the same for every such rest and every bound up to `ℓ` exactly when
the two pieces alone give the same ones (`routes_eq_iff`): for each pair of interface leaves the shortest route in the
piece keeps its length, as far as it is at most `ℓ`.  Equal summaries, the condition of `Form.reuse_of_summary`, are
sufficient and not necessary, since a summary also lists longer passages (`summary_may_change`).

For an open split the checked agreement of the outsides, the condition of `Form.Pres.Open.Split.askWith_reuse_top`, is
likewise not necessary: an outside point with no connection allowed breaks the agreement and leaves the stored summary
correct (`agreement_may_fail`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.ReplacedPieces

open _root_.Form

private theorem walk_replace {E E' F : List Edge} {I : List ℕ} {ℓ : ℕ} (hs : Separated E' F I)
    (h : ∀ p ∈ I, ∀ q ∈ I, ∀ k ≤ ℓ, RouteP E' (· ∈ [p]) (· ∈ [q]) k → RouteP E (· ∈ [p]) (· ∈ [q]) k)
    {t : ℕ} (ht : t ∈ I) (k : ℕ) : ∀ a ∈ I, k ≤ ℓ → 1 ≤ k → Walk (E' ++ F) k a t →
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk (E ++ F) j a t := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha hk h1 w
    obtain ⟨j, m, hj1, hjk, hm, hw, rest⟩ := w.cut h1 ht
    obtain ⟨i, hi1, hij, hi⟩ : ∃ i, 1 ≤ i ∧ i ≤ j ∧ Walk (E ++ F) i a m := by
      rcases hwalk_glue hs hw with hw | hw
      · obtain ⟨s, u, i, hs, hu, h1, h2, w'⟩ :=
          h a ha m hm j (hjk.trans hk) ⟨a, m, j, by simp, by simp, hj1, le_rfl, hw.toWalk⟩
        obtain rfl := List.mem_singleton.1 hs
        obtain rfl := List.mem_singleton.1 hu
        exact ⟨i, h1, h2, w'.mono fun e he => List.mem_append_left _ he⟩
      · exact ⟨j, hj1, le_rfl, (hw.mono fun e he => List.mem_append_right _ he).toWalk⟩
    rcases Nat.eq_zero_or_pos (k - j) with h0 | h0
    · rw [h0] at rest
      cases rest
      exact ⟨i, hi1, hij.trans hjk, hi⟩
    · obtain ⟨i', _, hi', w'⟩ := ih (k - j) (by omega) m hm (by omega) h0 rest
      exact ⟨i + i', by omega, by omega, hi.append w'⟩

theorem routes_eq_iff {E E' : List Edge} {I : List ℕ} {ℓ : ℕ} :
    (∀ F, Separated E F I → Separated E' F I → ∀ S T : List ℕ, S ⊆ I → T ⊆ I → ∀ k ≤ ℓ,
      (RouteP (E' ++ F) (· ∈ S) (· ∈ T) k ↔ RouteP (E ++ F) (· ∈ S) (· ∈ T) k)) ↔
      ∀ p ∈ I, ∀ q ∈ I, ∀ k ≤ ℓ, (RouteP E' (· ∈ [p]) (· ∈ [q]) k ↔ RouteP E (· ∈ [p]) (· ∈ [q]) k) := by
  constructor
  · intro h p hp q hq k hk
    simpa using h [] (by simp [Separated, Occ]) (by simp [Separated, Occ]) [p] [q] (by simpa) (by simpa) k hk
  · intro h F hs hs' S T hS hT k hk
    constructor
    · rintro ⟨s, t, n, hs1, ht1, h1, h2, w⟩
      obtain ⟨j, hj, hjn, w⟩ := walk_replace hs' (fun p hp q hq k hk => (h p hp q hq k hk).1) (hT ht1) n s (hS hs1)
        (h2.trans hk) h1 w
      exact ⟨s, t, j, hs1, ht1, hj, hjn.trans h2, w⟩
    · rintro ⟨s, t, n, hs1, ht1, h1, h2, w⟩
      obtain ⟨j, hj, hjn, w⟩ := walk_replace hs (fun p hp q hq k hk => (h p hp q hq k hk).2) (hT ht1) n s (hS hs1)
        (h2.trans hk) h1 w
      exact ⟨s, t, j, hs1, ht1, hj, hjn.trans h2, w⟩

theorem summary_may_change :
    summ [(1, 2), (1, 3), (3, 2)] [1, 2] 2 ≠ summ [(1, 2)] [1, 2] 2 ∧
      ∀ F, Separated [(1, 2)] F [1, 2] → Separated [(1, 2), (1, 3), (3, 2)] F [1, 2] → ∀ S T : List ℕ, S ⊆ [1, 2] →
        T ⊆ [1, 2] → ∀ k ≤ 2, (RouteP ([(1, 2), (1, 3), (3, 2)] ++ F) (· ∈ S) (· ∈ T) k ↔
          RouteP ([(1, 2)] ++ F) (· ∈ S) (· ∈ T) k) := by
  refine ⟨by decide, routes_eq_iff.2 fun p hp q hq k hk => ?_⟩
  rw [route_iff_summary (I := [1, 2]) (by simpa using hp) (by simpa using hq),
    route_iff_summary (I := [1, 2]) (by simpa using hp) (by simpa using hq), ← sRouteB_iff, ← sRouteB_iff]
  revert p q k
  decide

open Pres.Open.LocalCases.Reuse in
theorem agreement_may_fail :
    let R : Pres := { R0 with refs := 9 :: R0.refs, closedB := 9 :: R0.closedB }
    σ.outsideAgreeB R0 R = false ∧ σ.topSumm R 4 = σ.topSumm R0 4 := by decide

end Cascade.Form.Glue.ReplacedPieces
