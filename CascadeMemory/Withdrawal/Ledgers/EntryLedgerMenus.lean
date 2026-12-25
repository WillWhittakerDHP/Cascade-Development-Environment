import CascadeMemory.Withdrawal.Ledgers.EntryLedgerHorizon
import CascadeMemory.Withdrawal.SurvivalDepth

/-!
# Entry ledgers: other repertoires at bounded and unbounded depth

Accepting whole documents instead of single clauses changes no bounded-depth equivalence (`futUpTo_pool_iff`).  With
nothing only recorded the horizon condition is that of deletions alone (`noSep_empty_iff`).  With the same `n` accepted
documents on both sides, a difference in the recorded ones outside them shows from depth `n + 1` on
(`noSep_same_accepted_iff`).

Without a bound, and with every entry accepted by some choice, what has to be kept depends on the choices only if
documents cannot be withdrawn.  If they can, it is the status of every entry (`fut_withdraw_accept_iff`;
`fut_pool_iff` is the case of whole-document acceptance).  If they cannot, a content keeps whether it is accepted
anywhere and, if it is not, which choices reach an entry recording it (`fut_accept_iff`): where it is recorded when
acceptance names a document, and only whether it is when a content is accepted in all documents at once.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger.Horizon

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

theorem futUpTo_pool_iff (h : ℕ) (S S' : State P D) :
    (∀ w : List (PoolOp D), w.length ≤ h →
      inForce (runOps actPool S w) = inForce (runOps actPool S' w)) ↔ FutUpTo h S S' := by
  -- for one content, a word of either kind has a word of the other, no longer, with the same effect
  have toOp : ∀ (p : P) (w : List (PoolOp D)), ∃ v : List (Op P D), v.length ≤ w.length ∧
      ∀ T : State P D, p ∈ inForce (runOps actPool T w) ↔ p ∈ inForce (runOps act T v) := by
    intro p w
    refine ⟨w.map fun | .withdraw d => .withdraw d | .acceptDoc d => .accept p d, by simp, fun T => ?_⟩
    simp only [mem_inForce_iff_status, status_runPool, status_runOps, List.foldl_map]
    refine exists_congr fun d => ?_
    congr! 3
    refine funext fun o => ?_
    cases o <;> simp [stepPool, stepAt]
  have toPool : ∀ (p : P) (v : List (Op P D)), ∃ w : List (PoolOp D), w.length ≤ v.length ∧
      ∀ T : State P D, p ∈ inForce (runOps act T v) ↔ p ∈ inForce (runOps actPool T w) := by
    intro p v
    refine ⟨v.filterMap fun
      | .withdraw d => some (.withdraw d)
      | .accept p' d => if p = p' then some (.acceptDoc d) else none, List.length_filterMap_le _ _,
      fun T => ?_⟩
    simp only [mem_inForce_iff_status, status_runPool, status_runOps, List.foldl_filterMap]
    refine exists_congr fun d => ?_
    congr! 3
    refine funext fun o => ?_
    rcases o with d' | ⟨p', d'⟩
    · rfl
    · by_cases hp : p = p' <;> simp [stepPool, stepAt, hp]
  constructor
  · intro H v hv; ext p
    obtain ⟨w, hw, e⟩ := toPool p v
    rw [e, e, H w (hw.trans hv)]
  · intro H w hw; ext p
    obtain ⟨v, hv, e⟩ := toOp p w
    rw [e, e, H v (hv.trans hw)]

theorem noSep_empty_iff (h : ℕ) (a a' : Finset D) :
    NoSep h a ∅ a' ∅ ∧ NoSep h a' ∅ a ∅ ↔ SurvivalDepth.SameAtDepth h a a' := by
  rw [SurvivalDepth.sameAtDepth_iff]
  simp only [NoSep, Finset.empty_subset, true_or, and_true]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact .inl (h2.antisymm h1)
    · exact .inr ⟨h2.trans_le (Finset.card_le_card h1), h2⟩
    · exact .inr ⟨h1, h1.trans_le (Finset.card_le_card h2)⟩
    · exact .inr ⟨h1, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · simp
    · exact ⟨.inr h1, .inr h2⟩

theorem noSep_same_accepted_iff (h : ℕ) (a r r' : Finset D) :
    NoSep h a r a r' ∧ NoSep h a r' a r ↔ r \ a = r' \ a ∨ h ≤ a.card := by
  simp only [NoSep, subset_rfl, true_or, true_and]
  rw [← and_or_right]
  refine or_congr_left ?_
  simp only [Finset.ext_iff, Finset.subset_iff, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩ d; have := @h1 d; have := @h2 d; tauto
  · intro H; constructor <;> intro d hd <;> have := H d <;> tauto

theorem fut_accept_iff {K : Type*} (c : K → P → D → Bool) (S S' : State P D) :
    Fut (fun S k => acceptWhere (c k) S) inForce Set.univ S S' ↔ ∀ p, (p ∈ inForce S ↔ p ∈ inForce S') ∧
      (p ∉ inForce S → ∀ k, (∃ d, status S p d = .recorded ∧ c k p d) ↔ ∃ d, status S' p d = .recorded ∧ c k p d) := by
  have key (p : P) (w : List K) (T : State P D) : p ∈ inForce (runOps (fun S k => acceptWhere (c k) S) T w) ↔
      p ∈ inForce T ∨ ∃ k ∈ w, ∃ d, status T p d = .recorded ∧ c k p d := by
    induction w generalizing T with
    | nil => simp [runOps]
    | cons k w ih =>
      rw [runOps_cons, ih]
      simp only [mem_inForce_iff_status, status_acceptWhere, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (⟨d, h⟩ | ⟨j, hj, d, h, hc⟩)
        · cases hs : status T p d <;> cases hk : c k p d <;> simp [hs, hk] at h
          exacts [.inr (.inl ⟨d, hs, hk⟩), .inl ⟨d, hs⟩, .inl ⟨d, hs⟩]
        · cases hs : status T p d <;> cases hk : c k p d <;> simp [hs, hk] at h
          exact .inr (.inr ⟨j, hj, d, hs, hc⟩)
      · rintro (⟨d, h⟩ | ⟨d, h, hc⟩ | ⟨j, hj, d, h, hc⟩)
        · exact .inl ⟨d, by simp [h]⟩
        · exact .inl ⟨d, by simp [h, hc]⟩
        · cases hk : c k p d
          · exact .inr ⟨j, hj, d, by simp [h, hk], hc⟩
          · exact .inl ⟨d, by simp [h, hk]⟩
  constructor
  · intro H p
    have h0 : p ∈ inForce S ↔ p ∈ inForce S' := Set.ext_iff.1 (H [] (by simp)) p
    refine ⟨h0, fun hp k => ?_⟩
    simpa [key, hp, mt h0.2 hp] using Set.ext_iff.1 (H [k] (by simp)) p
  · intro H w _; ext p
    rw [key, key]
    by_cases hp : p ∈ inForce S
    · simp [hp, (H p).1.1 hp]
    · simp only [hp, mt (H p).1.2 hp, false_or, (H p).2 hp]

theorem fut_withdraw_accept_iff {K : Type*} (c : K → P → D → Bool) (hc : ∀ p d, ∃ k, c k p d)
    (S S' : State P D) :
    Fut (fun S o => Sum.elim (withdraw · S) (fun k => acceptWhere (c k) S) o) inForce Set.univ S S' ↔
      status S = status S' := by
  constructor
  · intro h
    funext p d
    have run (T : State P D) (L : List D) : runOps (fun S o => Sum.elim (withdraw · S)
        (fun k => acceptWhere (c k) S) o) T (L.map .inl) = runOps act T (L.map .withdraw) := by
      simp only [runOps, List.foldl_map]; rfl
    have hS := fun e => (mem_probe (S := S) (S' := S') (d := d) e).1
    have hS' := fun e => (mem_probe (S := S) (S' := S') (d := d) e).2
    obtain ⟨k, hk⟩ := hc p d
    have acc {T U : State P D} (hT : ∀ e, e ∈ T ↔ e ∈ U ∧ e.doc = d) :
        p ∈ inForce (acceptWhere (c k) T) ↔ ∃ b, (⟨p, d, b⟩ : Entry P D) ∈ U := by
      simp only [mem_inForce_iff, mem_acceptWhere, hT]
      constructor
      · rintro ⟨e, h⟩; split_ifs at h
        · obtain ⟨-, b, h, rfl⟩ := h; exact ⟨b, h⟩
        · obtain ⟨h, rfl⟩ := h; exact ⟨true, h⟩
      · rintro ⟨b, h⟩; exact ⟨d, by simp only [hk, if_true, true_and, and_true]; exact ⟨b, h⟩⟩
    have h1 := Set.ext_iff.1 (h ((others S S' d).map .inl) (by simp)) p
    have h2 := Set.ext_iff.1 (h ((others S S' d).map .inl ++ [.inr k]) (by simp)) p
    simp only [runOps_append, run, runOps_cons, runOps_nil, Sum.elim_inr] at h1 h2
    rw [inForce_of_onlyDoc hS, inForce_of_onlyDoc hS'] at h1
    rw [acc hS, acc hS'] at h2
    exact status_eq_iff.2 ⟨h1, h2⟩
  · refine le_fut (fun T T' => status T = status T') (fun T T' h => ?_) ?_
    · ext p; simp only [mem_inForce_iff_status, h]
    · rintro T T' (d | k) - h <;> funext p e <;> simp [status_withdraw, status_acceptWhere, h]

theorem fut_pool_iff (S S' : State P D) :
    Fut actPool inForce Set.univ S S' ↔ status S = status S' := by
  rw [← fut_withdraw_accept_iff (fun k _ d => decide (d = k)) (fun _ d => ⟨d, by simp⟩)]
  constructor <;> intro h w _
  · have e (T : State P D) := List.foldl_map (f := Sum.elim PoolOp.withdraw PoolOp.acceptDoc)
      (g := actPool) (l := w) (init := T)
    convert h (w.map (Sum.elim .withdraw .acceptDoc)) (by simp) using 2 <;>
      (rw [runOps, runOps, e]; congr! 1; funext T o; cases o <;> rfl)
  · have e (T : State P D) := List.foldl_map
      (f := fun o : PoolOp D => match o with | .withdraw d => Sum.inl d | .acceptDoc d => Sum.inr d)
      (g := fun S o => Sum.elim (withdraw · S) (fun k => acceptWhere (fun _ d => decide (d = k)) S) o)
      (l := w) (init := T)
    convert h (w.map fun | .withdraw d => .inl d | .acceptDoc d => .inr d) (by simp) using 2 <;>
      (rw [runOps, runOps, e]; congr! 1; funext T o; cases o <;> rfl)

end Cascade.Withdrawal.Ledgers.EntryLedger.Horizon
