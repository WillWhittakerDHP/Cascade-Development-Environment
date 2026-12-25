import CascadeMemory.Standin.HiddenRoutes.ExactCapLimits

/-!
# The least cap as a shortest walk

Give weight 1 to the hidden slots that are not forced and 0 to the others.  When a route of length `1..ℓ` exists in the
upper graph, the least cap is the forced hidden count plus the least weight of such a route, each listed slot weighed
once per visit and the start of a closed route not weighed twice (`isLeast_routeCost`): a route can be shortened to a
path or a simple cycle on its own slots (`RouteSlots.exists_simple`).  So the least cap is given by the recursion for
walks with a bounded number of steps (`leastCap_eq_inf`).

The least cap exceeds the forced hidden count by at most `ℓ + 1` (`leastCap_le_add`), and for every `ℓ ≥ 1` a chain
whose ends are hidden and not forced attains this (`HiddenEnds.least_cap`).  The budget that a baseline completion gives
can exceed the least cap: in `TwoTargets.baseline_overshoots` a baseline with two hidden slots that are not forced gives
3, and the least cap is 1.
-/

set_option autoImplicit false

namespace Cascade.Standin.HiddenRoutes.ExactCap

open Cascade.Standin Prep Limits

variable {n ℓ : ℕ} {S T V : List (Fin n)} {es : List GEdge} {a z : Fin n} {vs : List (Fin n)}

theorem hiddenCount_append (hidden : Finset (Fin n)) (A V : List (Fin n)) :
    hiddenCount hidden (A ++ V) = hiddenCount hidden A + hiddenCount (hidden \ A.toFinset) V := by
  unfold hiddenCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext u; simp; tauto
  · rw [Finset.disjoint_left]; intro u; simp; tauto

theorem VWalk.suffix (w : VWalk n es a vs z) {x : Fin n} (hx : x ∈ vs) :
    ∃ r, x :: r <:+ vs ∧ VWalk n es x r z := by
  induction w with
  | nil => simp at hx
  | @cons a m z vs e he hs hd w ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨vs, List.suffix_rfl, w⟩
    · obtain ⟨r, hr, h⟩ := ih hx
      exact ⟨r, hr.trans (List.suffix_cons _ _), h⟩

theorem VWalk.exists_path (w : VWalk n es a vs z) :
    ∃ vs', (a :: vs').Nodup ∧ vs' ⊆ vs ∧ vs'.length ≤ vs.length ∧ VWalk n es a vs' z := by
  induction w with
  | nil a => exact ⟨[], by simp, by simp, le_rfl, .nil a⟩
  | @cons a m z vs e he hs hd w ih =>
    obtain ⟨vs', hn, hsub, hl, w'⟩ := ih
    by_cases ha : a ∈ m :: vs'
    · obtain ⟨r, hr, h⟩ := (VWalk.cons e he hs hd w').suffix ha
      refine ⟨r, hn.sublist hr.sublist, fun u hu => ?_, ?_, h⟩
      · exact List.cons_subset_cons m hsub (hr.subset (List.mem_cons_of_mem _ hu))
      · have := hr.length_le; simp at this ⊢; omega
    · exact ⟨m :: vs', List.nodup_cons.2 ⟨ha, hn⟩, List.cons_subset_cons m hsub, by simpa using hl,
        .cons e he hs hd w'⟩

theorem VWalk.getLast? (w : VWalk n es a vs z) (h : vs ≠ []) : vs.getLast? = some z := by
  induction w with
  | nil => exact (h rfl).elim
  | @cons a m z vs e he hs hd w ih =>
    cases vs with
    | nil => cases w; rfl
    | cons v vs => rw [List.getLast?_cons_cons]; exact ih (by simp)

theorem RouteSlots.exists_simple (h : RouteSlots n ℓ S T es V) :
    ∃ V', RouteSlots n ℓ S T es V' ∧ V' ⊆ V ∧ (V'.Nodup ∨ V'.tail.Nodup ∧ V'.head? = V'.getLast?) := by
  obtain ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩ := h
  by_cases haz : a = z
  · subst haz
    cases w with
    | nil => simp at h1
    | @cons _ m _ vs e he hs hd w =>
      obtain ⟨vs', hn, hsub, hl, w'⟩ := w.exists_path
      have w'' := VWalk.cons e he hs hd w'
      refine ⟨_, ⟨a, ha, a, hz, _, rfl, by simp, by simp at h2 ⊢; omega, w''⟩,
        List.cons_subset_cons _ (List.cons_subset_cons _ hsub), .inr ⟨hn, ?_⟩⟩
      rw [List.getLast?_cons_cons, w''.getLast? (by simp)]; rfl
  · obtain ⟨vs', hn, hsub, hl, w'⟩ := w.exists_path
    refine ⟨_, ⟨a, ha, z, hz, vs', rfl, ?_, hl.trans h2, w'⟩, List.cons_subset_cons _ hsub, .inl hn⟩
    cases w' with
    | nil => exact (haz rfl).elim
    | cons => simp

/-! ## Weights -/

/-- The weight of a slot: 1 if it is hidden and not forced, else 0. -/
def weight (p : Standin n) (hidden : Finset (Fin n)) (u : Fin n) : ℕ :=
  if u ∈ hidden \ p.minSlots.toFinset then 1 else 0

/-- The sum of the weights along a slot list, without the start when the list ends where it starts. -/
def routeCost (w : Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | a :: vs => (vs.map w).sum + if vs.getLast? = some a then 0 else w a

section

variable (p : Standin n) (hidden : Finset (Fin n))

theorem hiddenCount_eq_sum (V : List (Fin n)) :
    hiddenCount (hidden \ p.minSlots.toFinset) V = ∑ u ∈ V.toFinset, weight p hidden u := by
  simp only [hiddenCount, weight, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]

theorem hiddenCount_le_sum (V : List (Fin n)) :
    hiddenCount (hidden \ p.minSlots.toFinset) V ≤ (V.map (weight p hidden)).sum := by
  rw [hiddenCount_eq_sum]
  induction V with
  | nil => simp
  | cons a V ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ V.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

theorem isLeast_leastCap (h : ULinkQ n ℓ S T p.hiN) :
    IsLeast ((fun V => hiddenCount hidden (p.minSlots ++ V)) '' {V | RouteSlots n ℓ S T p.hiN V})
      (leastCap p hidden ℓ S T h) :=
  ⟨leastCap_attained p hidden h, by rintro _ ⟨V, hV, rfl⟩; exact leastCap_le p hidden h hV⟩

theorem isLeast_routeCost (h : ULinkQ n ℓ S T p.hiN) :
    IsLeast ((fun V => hiddenCount hidden p.minSlots + routeCost (weight p hidden) V) ''
      {V | RouteSlots n ℓ S T p.hiN V}) (leastCap p hidden ℓ S T h) := by
  have hle (V : List (Fin n)) :
      hiddenCount hidden (p.minSlots ++ V) ≤ hiddenCount hidden p.minSlots + routeCost (weight p hidden) V := by
    rw [hiddenCount_append]
    refine Nat.add_le_add_left ?_ _
    cases V with
    | nil => simp [hiddenCount]
    | cons a vs =>
      simp only [routeCost]
      split_ifs with hl
      · refine (hiddenCount_mono _ fun u hu => ?_).trans (hiddenCount_le_sum p hidden vs)
        rcases List.mem_cons.1 hu with rfl | hu
        exacts [List.mem_of_getLast? hl, hu]
      · simpa [add_comm] using hiddenCount_le_sum p hidden (a :: vs)
  obtain ⟨⟨V, hV, hm⟩, hlb⟩ := isLeast_leastCap p hidden h
  refine ⟨?_, by rintro _ ⟨V, hV, rfl⟩; exact (hlb ⟨V, hV, rfl⟩).trans (hle V)⟩
  obtain ⟨V', hV', hsub, hs⟩ := hV.exists_simple
  refine ⟨V', hV', le_antisymm ?_ ((hlb ⟨V', hV', rfl⟩).trans (hle V'))⟩
  rw [← hm]
  refine le_trans ?_ (hiddenCount_mono hidden fun u hu => ?_ : hiddenCount hidden (p.minSlots ++ V') ≤ _)
  · dsimp only
    rw [hiddenCount_append, hiddenCount_eq_sum]
    refine Nat.add_le_add_left ?_ _
    obtain ⟨a, -, z, -, vs, rfl, -⟩ := hV'
    simp only [routeCost]
    rcases hs with hs | ⟨hs, hc⟩
    · rw [List.sum_toFinset _ hs, List.map_cons, List.sum_cons, add_comm (weight p hidden a)]
      exact Nat.add_le_add_left (by split_ifs <;> simp) _
    · rw [← List.sum_toFinset _ (show vs.Nodup from hs)]
      cases vs with
      | nil => simp
      | cons v vs =>
        rw [List.getLast?_cons_cons, List.head?_cons] at hc
        rw [if_pos hc.symm, add_zero]
        exact Finset.sum_le_sum_of_subset fun u hu => by simp at hu ⊢; tauto
  · exact (List.mem_append.1 hu).elim (List.mem_append_left _) fun hu => List.mem_append_right _ (hsub hu)

/-! ## The recursion -/

/-- The least sum of weights of the slots entered by a walk of exactly `k` steps from `a` to `z`; `⊤` if there is
none. -/
def stepCost (w : Fin n → ℕ) (es : List GEdge) (z : Fin n) : ℕ → Fin n → WithTop ℕ
  | 0, a => if a = z then 0 else ⊤
  | k + 1, a => Finset.univ.inf fun m =>
      if ∃ e ∈ es, e.src = a.val ∧ e.dst = m.val then w m + stepCost w es z k m else ⊤

theorem VWalk.stepCost_le (w : Fin n → ℕ) (h : VWalk n es a vs z) :
    stepCost w es z vs.length a ≤ (vs.map w).sum := by
  induction h with
  | nil => simp [stepCost]
  | @cons a m z vs e he hs hd _ ih =>
    refine (Finset.inf_le (Finset.mem_univ m)).trans ?_
    rw [if_pos ⟨e, he, hs, hd⟩, List.map_cons, List.sum_cons, Nat.cast_add]
    gcongr

theorem exists_stepCost_eq (w : Fin n → ℕ) (k : ℕ) (a : Fin n) (h : stepCost w es z k a ≠ ⊤) :
    ∃ vs, vs.length = k ∧ VWalk n es a vs z ∧ stepCost w es z k a = (vs.map w).sum := by
  induction k generalizing a with
  | zero =>
    obtain rfl : a = z := by by_contra h'; simp [stepCost, h'] at h
    exact ⟨[], rfl, .nil a, by simp [stepCost]⟩
  | succ k ih =>
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨a, Finset.mem_univ a⟩ fun m =>
      if ∃ e ∈ es, e.src = a.val ∧ e.dst = m.val then w m + stepCost w es z k m else ⊤
    rw [stepCost, hm] at h ⊢
    split_ifs at h ⊢ with he
    · obtain ⟨e, he, hs, hd⟩ := he
      obtain ⟨vs, hl, hw, hc⟩ := ih m fun h' => h (by simp [h'])
      exact ⟨m :: vs, by simp [hl], .cons e he hs hd hw, by simp [hc]⟩
    · exact (h rfl).elim

theorem leastCap_eq_inf (h : ULinkQ n ℓ S T p.hiN) :
    (leastCap p hidden ℓ S T h : WithTop ℕ) = S.toFinset.inf fun a =>
      T.toFinset.inf fun z => (Finset.Icc 1 ℓ).inf fun k =>
      hiddenCount hidden p.minSlots +
        (stepCost (weight p hidden) p.hiN z k a + if z = a then 0 else (weight p hidden a : WithTop ℕ)) := by
  obtain ⟨⟨V, ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩, hm⟩, hlb⟩ := isLeast_routeCost p hidden h
  have hc {a z : Fin n} {vs : List (Fin n)} (w : VWalk n p.hiN a vs z) (h1 : 1 ≤ vs.length) :
      (routeCost (weight p hidden) (a :: vs) : WithTop ℕ) =
        (vs.map (weight p hidden)).sum + if z = a then 0 else (weight p hidden a : WithTop ℕ) := by
    rw [routeCost, w.getLast? (List.ne_nil_of_length_pos h1)]
    simp only [Option.some.injEq]
    split_ifs <;> simp
  apply le_antisymm
  · simp only [Finset.le_inf_iff, List.mem_toFinset, Finset.mem_Icc]
    rintro a ha z hz k ⟨h1, h2⟩
    by_cases ht : stepCost (weight p hidden) p.hiN z k a = ⊤
    · simp [ht]
    · obtain ⟨vs, rfl, w, he⟩ := exists_stepCost_eq _ _ _ ht
      rw [he, ← hc w h1]
      exact_mod_cast hlb ⟨_, ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩, rfl⟩
  · refine (Finset.inf_le (List.mem_toFinset.2 ha)).trans <| (Finset.inf_le (List.mem_toFinset.2 hz)).trans <|
      (Finset.inf_le (Finset.mem_Icc.2 ⟨h1, h2⟩)).trans ?_
    rw [← hm]
    push_cast
    rw [hc w h1]
    gcongr
    exact w.stepCost_le _

/-! ## Hidden ends, and the budget of a baseline -/

theorem leastCap_le_add (h : ULinkQ n ℓ S T p.hiN) :
    leastCap p hidden ℓ S T h ≤ hiddenCount hidden p.minSlots + (ℓ + 1) := by
  obtain ⟨V, hV⟩ := ulinkQ_iff_routeSlots.1 h
  refine (leastCap_le p hidden h hV).trans ((hiddenCount_append_le _ _ _).trans (Nat.add_le_add_left ?_ _))
  obtain ⟨a, -, z, -, vs, rfl, -, h2, -⟩ := hV
  simpa using h2

end

namespace Examples

namespace HiddenEnds

/-- The possible chain `0 → 1 → … → ℓ`, every slot of unknown existence. -/
def p (ℓ : ℕ) : Standin (ℓ + 1) :=
  { ports := [], named := [], presentLo := [], maybe := List.finRange (ℓ + 1), known := [],
    possible := (List.range ℓ).map fun i => ge i (i + 1), excluded := [] }

theorem least_cap (hℓ : 1 ≤ ℓ) (cap : ℕ) :
    (∃ c ∈ capped (p ℓ) Finset.univ cap, ULinkQ (ℓ + 1) ℓ [0] [Fin.last ℓ] c.2) ↔
      hiddenCount Finset.univ (p ℓ).minSlots + (ℓ + 1) ≤ cap := by
  have h0 : hiddenCount Finset.univ (p ℓ).minSlots = 0 := by simp [hiddenCount, minSlots, p]
  have hN : (p ℓ).hiN = (ChainGeneral.p ℓ).hiN := by
    have hu (i : Fin (ℓ + 1)) : i ∈ (p ℓ).upSlots := by simp [p, Standin.upSlots]
    refine List.filter_congr fun e _ => Bool.eq_iff_iff.2 ?_
    rw [edgeOK_iff, edgeOK_iff]
    exact and_congr_left' ⟨onSlots_mono fun u _ => ChainGeneral.mem_upSlots u, onSlots_mono fun u _ => hu u⟩
  rw [capped_yes_iff, h0, zero_add, hN]
  constructor
  · rintro ⟨-, V, ⟨a, ha, z, hz, vs, rfl, -, h2, w⟩, hcap⟩
    obtain rfl := List.mem_singleton.1 ha
    obtain rfl := List.mem_singleton.1 hz
    obtain ⟨hl, hin⟩ := chain_walk (fun e he => ChainGeneral.hiN_step he) w
    refine le_trans ?_ ((hiddenCount_mono Finset.univ (fun u _ => ?_ : ∀ u ∈ List.finRange (ℓ + 1), _)).trans hcap)
    · simp [hiddenCount]
    · refine List.mem_append_right _ (List.mem_cons.2 ?_)
      rcases Nat.eq_zero_or_pos u.val with h | h
      · exact .inl (Fin.ext h)
      · obtain ⟨v, hv, e⟩ := hin u h (by have := u.isLt; simp at hl; omega)
        exact .inr ((Fin.ext (by simpa using e) : v = u) ▸ hv)
  · intro h
    obtain ⟨vs, hl, w⟩ := ChainGeneral.walk_to_last ℓ (0 : Fin (ℓ + 1)) (by simp)
    exact ⟨rfl, _, ⟨0, by simp, _, by simp, vs, rfl, by omega, by omega, w⟩,
      (Finset.card_le_univ _).trans (by simpa using h)⟩

end HiddenEnds

theorem TwoTargets.baseline_overshoots (h : ULinkQ 5 2 [0] [3] TwoTargets.p.hiN) :
    (List.finRange 5, []) ∈ TwoTargets.p.Γ ∧ hiddenCount TwoTargets.hidden (List.finRange 5) + (2 - 1) = 3 ∧
      leastCap TwoTargets.p TwoTargets.hidden 2 [0] [3] h = 1 := by
  refine ⟨by simp only [Standin.Γ, Set.mem_ofPred_eq]; decide, by decide, ?_⟩
  exact WithTop.coe_injective ((leastCap_eq_inf TwoTargets.p TwoTargets.hidden h).trans (by decide))

end Examples

end Cascade.Standin.HiddenRoutes.ExactCap
