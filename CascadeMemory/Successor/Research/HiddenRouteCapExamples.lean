import Research.HiddenRouteCap

/-! # Examples for the exact hidden-member cap

* `Chain3` — sharpness: ports 0 and 3, hidden internal slots 1, 2, chain 0→1→2→3, ℓ = 3.
  The least cap for the route question `[0] → [3]` is exactly 2 = ℓ - 1 above
  `hiddenCount (forced p) = 0`.
* `KnownForced` — a known edge 0→4 forces hidden slot 4 into every completion, so the least
  cap is 3, one more than the two internal route slots.
* `TwoTargets` — two questions each possible under cap 1 that no single cap-1 completion serves
  together; cap 2 serves both (the installation pattern {a}, {b}, {a, b}).
-/

namespace HiddenRoute.Exact.Examples
open Cascade Cascade.Standin Prep Reduce HiddenRoute HiddenRoute.Exact

namespace Chain3

def p : Standin 4 :=
  { ports := [0, 3], named := [], presentLo := [0, 3], maybe := [1, 2], known := [],
    possible := [GEdge.ungated 0 1, GEdge.ungated 1 2, GEdge.ungated 2 3], excluded := [] }

def hidden : Finset (Fin 4) := {1, 2}

theorem forced_eq : forced p = [0, 3] := by decide

theorem hiddenCount_forced : hiddenCount hidden (forced p) = 0 := by decide

theorem route : RouteSlots 4 3 [0] [3] p.hiN [0, 1, 2, 3] :=
  ⟨0, by simp, 3, by simp, [1, 2, 3], rfl, by decide, by decide,
    VWalk.cons (GEdge.ungated 0 1) (by decide) rfl rfl (VWalk.cons (GEdge.ungated 1 2) (by decide) rfl rfl
      (VWalk.cons (GEdge.ungated 2 3) (by decide) rfl rfl (VWalk.nil 3)))⟩

/-- **Sharpness at ℓ = 3.** Yes is possible under the cap exactly when the cap is at least 2. -/
theorem least_cap (cap : Nat) :
    (∃ c ∈ capped p hidden cap, Ops.LinkQ (fun _ => True) 4 3 [0] [3] c.2) ↔ 2 ≤ cap := by
  constructor
  · rintro ⟨c, ⟨hc, hcap⟩, hq⟩
    by_contra hlt
    have hup := hc.2.1
    have key1 : ∀ u : Fin 4, u ∈ p.upSlots → u ≠ 1 → u ∈ ([0, 2, 3] : List (Fin 4)) := by
      decide
    have key2 : ∀ u : Fin 4, u ∈ p.upSlots → u ≠ 2 → u ∈ ([0, 1, 3] : List (Fin 4)) := by
      decide
    by_cases h1 : (1 : Fin 4) ∈ c.1
    · by_cases h2 : (2 : Fin 4) ∈ c.1
      · have hle : hiddenCount hidden [1, 2] ≤ hiddenCount hidden c.1 :=
          hiddenCount_mono hidden (by
            intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl <;> assumption)
        have h12 : hiddenCount hidden ([1, 2] : List (Fin 4)) = 2 := by decide
        omega
      · have := route_on_slots p hc (fun u hu => key2 u (hup u hu) (fun h => h2 (h ▸ hu))) hq
        exact absurd (routeB_iff.mpr this) (by decide)
    · have := route_on_slots p hc (fun u hu => key1 u (hup u hu) (fun h => h1 (h ▸ hu))) hq
      exact absurd (routeB_iff.mpr this) (by decide)
  · intro hcap
    refine (capped_yes_iff p hidden cap 3 [0] [3]).mpr ⟨by decide, _, route, ?_⟩
    have : hiddenCount hidden (forced p ++ [0, 1, 2, 3]) = 2 := by decide
    omega

/-- The least cap equals `hiddenCount hidden (forced p) + (ℓ - 1) = 0 + 2`. -/
theorem leastCap_eq (h : Ops.LinkQ (fun _ => True) 4 3 [0] [3] p.hiN) :
    leastCap p hidden 3 [0] [3] h = 2 := by
  have e := fun cap =>
    (capped_yes_iff_leastCap p hidden (by decide) h cap).symm.trans (least_cap cap)
  exact le_antisymm ((e 2).mpr le_rfl) ((e _).mp le_rfl)

end Chain3

namespace KnownForced

def p : Standin 5 :=
  { ports := [0, 3], named := [], presentLo := [0, 3], maybe := [1, 2, 4], known := [GEdge.ungated 0 4],
    possible := [GEdge.ungated 0 1, GEdge.ungated 1 2, GEdge.ungated 2 3], excluded := [] }

def hidden : Finset (Fin 5) := {1, 2, 4}

theorem forced_eq : forced p = [0, 3, 0, 4] := by decide

theorem hiddenCount_forced : hiddenCount hidden (forced p) = 1 := by decide

/-- The hidden slot 4, an endpoint of a known edge, is present in every completion. -/
theorem four_in_every (c : List (Fin 5) × List GEdge) (hc : c ∈ p.Γ) : (4 : Fin 5) ∈ c.1 :=
  forced_mem p hc 4 (by decide)

theorem route : RouteSlots 5 3 [0] [3] p.hiN [0, 1, 2, 3] :=
  ⟨0, by simp, 3, by simp, [1, 2, 3], rfl, by decide, by decide,
    VWalk.cons (GEdge.ungated 0 1) (by decide) rfl rfl (VWalk.cons (GEdge.ungated 1 2) (by decide) rfl rfl
      (VWalk.cons (GEdge.ungated 2 3) (by decide) rfl rfl (VWalk.nil 3)))⟩

/-- The route's own internal slots carry hidden count 2 ... -/
theorem internal_count : hiddenCount hidden ([1, 2] : List (Fin 5)) = 2 := by decide

/-- ... but the least cap is 3: the forced hidden slot 4 counts too. -/
theorem least_cap (cap : Nat) :
    (∃ c ∈ capped p hidden cap, Ops.LinkQ (fun _ => True) 5 3 [0] [3] c.2) ↔ 3 ≤ cap := by
  constructor
  · rintro ⟨c, ⟨hc, hcap⟩, hq⟩
    by_contra hlt
    have hup := hc.2.1
    have h4 := four_in_every c hc
    have key1 : ∀ u : Fin 5, u ∈ p.upSlots → u ≠ 1 → u ∈ ([0, 2, 3, 4] : List (Fin 5)) := by
      decide
    have key2 : ∀ u : Fin 5, u ∈ p.upSlots → u ≠ 2 → u ∈ ([0, 1, 3, 4] : List (Fin 5)) := by
      decide
    by_cases h1 : (1 : Fin 5) ∈ c.1
    · by_cases h2 : (2 : Fin 5) ∈ c.1
      · have hle : hiddenCount hidden [1, 2, 4] ≤ hiddenCount hidden c.1 :=
          hiddenCount_mono hidden (by
            intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl <;> assumption)
        have h3 : hiddenCount hidden ([1, 2, 4] : List (Fin 5)) = 3 := by decide
        omega
      · have := route_on_slots p hc (fun u hu => key2 u (hup u hu) (fun h => h2 (h ▸ hu))) hq
        exact absurd (routeB_iff.mpr this) (by decide)
    · have := route_on_slots p hc (fun u hu => key1 u (hup u hu) (fun h => h1 (h ▸ hu))) hq
      exact absurd (routeB_iff.mpr this) (by decide)
  · intro hcap
    refine (capped_yes_iff p hidden cap 3 [0] [3]).mpr ⟨by decide, _, route, ?_⟩
    have : hiddenCount hidden (forced p ++ [0, 1, 2, 3]) = 3 := by decide
    omega

/-- In particular the internal-slot count 2 is not a sufficient cap. -/
theorem internal_count_insufficient :
    ¬ ∃ c ∈ capped p hidden 2, Ops.LinkQ (fun _ => True) 5 3 [0] [3] c.2 :=
  fun h => absurd ((least_cap 2).mp h) (by decide)

end KnownForced

namespace TwoTargets

def p : Standin 5 :=
  { ports := [0, 3, 4], named := [], presentLo := [0, 3, 4], maybe := [1, 2], known := [],
    possible := [GEdge.ungated 0 1, GEdge.ungated 1 3, GEdge.ungated 0 2, GEdge.ungated 2 4], excluded := [] }

def hidden : Finset (Fin 5) := {1, 2}

theorem route1 : RouteSlots 5 2 [0] [3] p.hiN [0, 1, 3] :=
  ⟨0, by simp, 3, by simp, [1, 3], rfl, by decide, by decide,
    VWalk.cons (GEdge.ungated 0 1) (by decide) rfl rfl (VWalk.cons (GEdge.ungated 1 3) (by decide) rfl rfl
      (VWalk.nil 3))⟩

theorem route2 : RouteSlots 5 2 [0] [4] p.hiN [0, 2, 4] :=
  ⟨0, by simp, 4, by simp, [2, 4], rfl, by decide, by decide,
    VWalk.cons (GEdge.ungated 0 2) (by decide) rfl rfl (VWalk.cons (GEdge.ungated 2 4) (by decide) rfl rfl
      (VWalk.nil 4))⟩

/-- Each question alone is possibly yes under cap 1. -/
theorem each_cap1 :
    (∃ c ∈ capped p hidden 1, Ops.LinkQ (fun _ => True) 5 2 [0] [3] c.2) ∧
      (∃ c ∈ capped p hidden 1, Ops.LinkQ (fun _ => True) 5 2 [0] [4] c.2) :=
  ⟨(capped_yes_iff p hidden 1 2 [0] [3]).mpr ⟨by decide, _, route1, by decide⟩,
    (capped_yes_iff p hidden 1 2 [0] [4]).mpr ⟨by decide, _, route2, by decide⟩⟩

/-- No single cap-1 completion answers yes to both. -/
theorem not_shared_cap1 :
    ¬ ∃ c ∈ capped p hidden 1,
      Ops.LinkQ (fun _ => True) 5 2 [0] [3] c.2 ∧ Ops.LinkQ (fun _ => True) 5 2 [0] [4] c.2 := by
  rintro ⟨c, ⟨hc, hcap⟩, hq1, hq2⟩
  have hup := hc.2.1
  have key1 : ∀ u : Fin 5, u ∈ p.upSlots → u ≠ 1 → u ∈ ([0, 2, 3, 4] : List (Fin 5)) := by
    decide
  have key2 : ∀ u : Fin 5, u ∈ p.upSlots → u ≠ 2 → u ∈ ([0, 1, 3, 4] : List (Fin 5)) := by
    decide
  have h1 : (1 : Fin 5) ∈ c.1 := by
    by_contra h1
    have := route_on_slots p hc (fun u hu => key1 u (hup u hu) (fun h => h1 (h ▸ hu))) hq1
    exact absurd (routeB_iff.mpr this) (by decide)
  have h2 : (2 : Fin 5) ∈ c.1 := by
    by_contra h2
    have := route_on_slots p hc (fun u hu => key2 u (hup u hu) (fun h => h2 (h ▸ hu))) hq2
    exact absurd (routeB_iff.mpr this) (by decide)
  have hle : hiddenCount hidden [1, 2] ≤ hiddenCount hidden c.1 :=
    hiddenCount_mono hidden (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> assumption)
  have h12 : hiddenCount hidden ([1, 2] : List (Fin 5)) = 2 := by decide
  omega

/-- Cap 2 serves both, by the union completion of the two walks. -/
theorem shared_cap2 :
    ∃ c ∈ capped p hidden 2,
      Ops.LinkQ (fun _ => True) 5 2 [0] [3] c.2 ∧ Ops.LinkQ (fun _ => True) 5 2 [0] [4] c.2 := by
  refine ⟨slotCompletion p ([0, 1, 3] ++ [0, 2, 4]),
    ⟨slotCompletion_mem p (by decide) (by decide), by decide⟩, ?_, ?_⟩
  · exact route1.lift (P := forced p ++ ([0, 1, 3] ++ [0, 2, 4])) (by decide)
  · exact route2.lift (P := forced p ++ ([0, 1, 3] ++ [0, 2, 4])) (by decide)

end TwoTargets

/-- In a graph whose every edge steps from `i` to `i + 1`, a walk from `a` entering `vs` ends at
`a + |vs|` and visits `a + j` for every `1 ≤ j ≤ |vs|`. -/
theorem chain_walk {n : Nat} {es : List GEdge} (hs : ∀ e ∈ es, e.dst = e.src + 1)
    {a z : Fin n} {vs : List (Fin n)} (w : VWalk n es a vs z) :
    z.val = a.val + vs.length ∧ ∀ j, 1 ≤ j → j ≤ vs.length → ∃ u ∈ vs, u.val = a.val + j := by
  induction w with
  | nil a =>
    refine ⟨by simp, fun j h1 h2 => ?_⟩
    simp only [List.length_nil] at h2
    omega
  | @cons a m z vs e he hsrc hdst _ ih =>
    have hm : m.val = a.val + 1 := by rw [← hdst, ← hsrc]; exact hs e he
    obtain ⟨hz, hin⟩ := ih
    simp only [List.length_cons]
    refine ⟨by omega, fun j h1 h2 => ?_⟩
    rcases Nat.lt_or_ge j 2 with hj | hj
    · exact ⟨m, by simp, by omega⟩
    · obtain ⟨u, hu, hu'⟩ := hin (j - 1) (by omega) (by omega)
      exact ⟨u, List.mem_cons_of_mem _ hu, by omega⟩

/-! ## Sharpness for every ℓ ≥ 1 -/

namespace ChainGeneral

/-- The internal slots `1 .. ℓ-1`. -/
def internal (ℓ : Nat) : List (Fin (ℓ + 1)) :=
  (List.finRange (ℓ + 1)).filter (fun i => decide (0 < i.val ∧ i.val < ℓ))

/-- Ports `0` and `ℓ` present; internal slots of unknown existence; possible chain `i → i+1`. -/
def p (ℓ : Nat) : Standin (ℓ + 1) :=
  { ports := [0, Fin.last ℓ], named := [], presentLo := [0, Fin.last ℓ], maybe := internal ℓ,
    known := [], possible := (List.range ℓ).map (fun i => GEdge.ungated i (i + 1)), excluded := [] }

/-- Hidden slots: the internal ones. -/
def hidden (ℓ : Nat) : Finset (Fin (ℓ + 1)) := (internal ℓ).toFinset

theorem mem_internal {ℓ : Nat} {i : Fin (ℓ + 1)} : i ∈ internal ℓ ↔ 0 < i.val ∧ i.val < ℓ := by
  simp [internal]

theorem mem_hidden {ℓ : Nat} {i : Fin (ℓ + 1)} : i ∈ hidden ℓ ↔ 0 < i.val ∧ i.val < ℓ := by
  simp only [hidden, List.mem_toFinset, mem_internal]

theorem card_hidden (ℓ : Nat) : (hidden ℓ).card = ℓ - 1 := by
  have h : (hidden ℓ).map Fin.valEmbedding = Finset.Ioo 0 ℓ := by
    ext x
    simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_Ioo, mem_hidden]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Nat.card_Ioo]
  omega

theorem mem_upSlots {ℓ : Nat} (i : Fin (ℓ + 1)) : i ∈ (p ℓ).upSlots := by
  have hi := i.isLt
  simp only [Standin.upSlots, p, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    mem_internal]
  rcases Nat.eq_zero_or_pos i.val with h | h
  · exact Or.inl (Or.inl (Fin.ext (by simp [h])))
  · by_cases h' : i.val = ℓ
    · exact Or.inl (Or.inr (Fin.ext (by simp [h'])))
    · exact Or.inr ⟨h, by omega⟩

theorem chain_mem_hiN {ℓ i : Nat} (hi : i < ℓ) : GEdge.ungated i (i + 1) ∈ (p ℓ).hiN := by
  refine List.mem_filter.mpr ⟨List.mem_append_right _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), ?_⟩
  rw [edgeOK_iff]
  refine ⟨edge_on (mem_upSlots ⟨i, by omega⟩) (mem_upSlots ⟨i + 1, by omega⟩) rfl rfl, ?_⟩
  simp [p]

theorem hiN_step {ℓ : Nat} {e : GEdge} (he : e ∈ (p ℓ).hiN) : e.dst = e.src + 1 := by
  have h := (List.mem_filter.mp he).1
  simp only [p, List.nil_append, List.mem_map, List.mem_range] at h
  obtain ⟨i, -, rfl⟩ := h
  rfl

theorem walk_to_last {ℓ : Nat} : ∀ j, ∀ a : Fin (ℓ + 1), a.val + j = ℓ →
    ∃ vs, vs.length = j ∧ VWalk (ℓ + 1) (p ℓ).hiN a vs (Fin.last ℓ) := by
  intro j
  induction j with
  | zero =>
    intro a ha
    obtain rfl : a = Fin.last ℓ := Fin.ext (by rw [Fin.val_last]; omega)
    exact ⟨[], rfl, VWalk.nil _⟩
  | succ j ih =>
    intro a ha
    obtain ⟨vs, hl, w⟩ := ih ⟨a.val + 1, by omega⟩ (by show a.val + 1 + j = ℓ; omega)
    exact ⟨⟨a.val + 1, by omega⟩ :: vs, by simp [hl],
      VWalk.cons (GEdge.ungated a.val (a.val + 1)) (chain_mem_hiN (by omega)) rfl rfl w⟩

theorem hiddenCount_forced (ℓ : Nat) : hiddenCount (hidden ℓ) (forced (p ℓ)) = 0 := by
  unfold hiddenCount
  rw [Finset.card_eq_zero]
  ext i
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  intro hi hh
  have hh := mem_hidden.mp hh
  simp only [forced, knownEnds, p, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_filter, List.any_nil, Bool.false_eq_true, and_false] at hi
  rcases hi with rfl | rfl
  · simp at hh
  · simp at hh

/-- **Sharpness for every ℓ ≥ 1.** The least cap for the route question `[0] → [ℓ]` within `ℓ`
steps is exactly `ℓ - 1`, i.e. `hiddenCount (forced p) + (ℓ - 1)` with the forced count 0. -/
theorem least_cap {ℓ : Nat} (hℓ : 1 ≤ ℓ) (cap : Nat) :
    (∃ c ∈ capped (p ℓ) (hidden ℓ) cap, Ops.LinkQ (fun _ => True) (ℓ + 1) ℓ [0] [Fin.last ℓ] c.2) ↔
      ℓ - 1 ≤ cap := by
  constructor
  · rintro ⟨c, ⟨hc, hcap⟩, hq⟩
    obtain ⟨V, -, hV, hsub⟩ := route_extract (p ℓ) hc hq
    obtain ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩ := hV
    simp only [List.mem_singleton] at ha hz
    subst ha
    subst hz
    obtain ⟨hzv, hin⟩ := chain_walk (fun e he => hiN_step he) w
    simp only [Fin.val_last, Fin.val_zero, Nat.zero_add] at hzv
    have hall : hidden ℓ ⊆ c.1.toFinset ∩ hidden ℓ := by
      intro i hi
      have hi' := mem_hidden.mp hi
      obtain ⟨u, hu, hui⟩ := hin i.val (by omega) (by omega)
      have hui' : u = i := Fin.ext (by simp only [Fin.val_zero, Nat.zero_add] at hui; exact hui)
      subst hui'
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr
        (hsub u (List.mem_append_right _ (List.mem_cons_of_mem _ hu))), hi⟩
    have hle := Finset.card_le_card hall
    rw [card_hidden] at hle
    unfold hiddenCount at hcap
    omega
  · intro hcap
    obtain ⟨vs, hl, w⟩ := walk_to_last ℓ (0 : Fin (ℓ + 1)) (by simp)
    refine (capped_yes_iff (p ℓ) (hidden ℓ) cap ℓ [0] [Fin.last ℓ]).mpr
      ⟨rfl, (0 : Fin (ℓ + 1)) :: vs, ⟨0, by simp, Fin.last ℓ, by simp, vs, rfl, by omega,
        by omega, w⟩, ?_⟩
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by rw [card_hidden]; exact hcap)

theorem leastCap_eq {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    (h : Ops.LinkQ (fun _ => True) (ℓ + 1) ℓ [0] [Fin.last ℓ] (p ℓ).hiN) :
    leastCap (p ℓ) (hidden ℓ) ℓ [0] [Fin.last ℓ] h =
      hiddenCount (hidden ℓ) (forced (p ℓ)) + (ℓ - 1) := by
  rw [hiddenCount_forced, Nat.zero_add]
  have e := fun cap =>
    (capped_yes_iff_leastCap (p ℓ) (hidden ℓ) rfl h cap).symm.trans (least_cap hℓ cap)
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

end ChainGeneral

end HiddenRoute.Exact.Examples
