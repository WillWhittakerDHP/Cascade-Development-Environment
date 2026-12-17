import Research.RepresentativesAfterRestriction

/-! # Exact, baseline-free hidden-member caps for bounded-route stand-in questions

Over the released slot stand-in `Cascade.Standin` (1.0.1) and the hidden-member count
`HiddenRoute.hiddenCount` / capped family `HiddenRoute.capped` of
`Research/RepresentativesAfterRestriction.lean`:

* `forced p` — the slots present in every completion: `presentLo` together with every slot of
  `upSlots` that is an endpoint of a known edge (`forced_mem`, `forced_completion`);
* `RouteSlots n ℓ S T es V` — `V` is the slot list (start, then every slot entered) of a walk of
  length `1..ℓ` in `es` from `S` to `T` (`ulinkQ_iff_routeSlots`);
* `shared_capped_iff` — one capped completion answers yes to every question of a finite family iff
  there are walks in `hiN` whose slots together with `forced p` have hidden count `≤ cap`;
* `capped_yes_iff` (one question, a corollary), `capped_yes_iff_leastCap` (exact threshold),
  `capped_yes_of_baseline` (the earlier `r + (ℓ - 1)` budget as a corollary),
  `capped_no_iff` (possible no);
* examples: `Chain3` (least cap exactly `ℓ - 1 = 2` above `hiddenCount (forced p) = 0`),
  `KnownForced` (a known edge forces a hidden slot, raising the least cap to 3),
  `TwoTargets` (two questions each possible under cap 1, not jointly).
-/

namespace HiddenRoute.Exact
open Cascade Cascade.Standin Prep Reduce HiddenRoute
variable {n : Nat}

/-! ## Walks that list their slots -/

/-- A walk from `a` to `z` in `es` listing, in order, every slot it enters. -/
inductive VWalk (n : Nat) (es : List GEdge) : Fin n → List (Fin n) → Fin n → Prop
  | nil (a : Fin n) : VWalk n es a [] a
  | cons {a m z : Fin n} {vs : List (Fin n)} (e : GEdge) :
      e ∈ es → e.src = a.val → e.dst = m.val → VWalk n es m vs z → VWalk n es a (m :: vs) z

theorem uwalk_iff_vwalk {es : List GEdge} {k : Nat} {a z : Fin n} :
    UWalk n es k a z ↔ ∃ vs : List (Fin n), vs.length = k ∧ VWalk n es a vs z := by
  constructor
  · intro w
    induction w with
    | nil a => exact ⟨[], rfl, VWalk.nil a⟩
    | @cons k a m z e he hs hd _ ih =>
      obtain ⟨vs, hl, w⟩ := ih
      exact ⟨m :: vs, by simp [hl], VWalk.cons e he hs hd w⟩
  · rintro ⟨vs, rfl, w⟩
    induction w with
    | nil a => exact UWalk.nil a
    | cons e he hs hd _ ih => exact UWalk.cons e he hs hd ih

theorem VWalk.mono {es es' : List GEdge} (h : ∀ e ∈ es, e ∈ es') {a z : Fin n}
    {vs : List (Fin n)} (w : VWalk n es a vs z) : VWalk n es' a vs z := by
  induction w with
  | nil a => exact VWalk.nil a
  | cons e he hs hd _ ih => exact VWalk.cons e (h e he) hs hd ih

/-- If every edge lies on `P`, a walk's entered slots lie in `P`, and so does its start
when it has at least one step. -/
theorem VWalk.slots_on {es : List GEdge} {P : List (Fin n)}
    (h : ∀ e ∈ es, onSlots P e = true) {a z : Fin n} {vs : List (Fin n)}
    (w : VWalk n es a vs z) : (∀ u ∈ vs, u ∈ P) ∧ (vs ≠ [] → a ∈ P) := by
  induction w with
  | nil a => simp
  | @cons a m z vs e he hs hd _ ih =>
    have hp := h e he
    simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨u, hu, hus⟩, ⟨v, hv, hvd⟩⟩ := hp
    have hua : u = a := Fin.ext (hus.trans hs)
    have hvm : v = m := Fin.ext (hvd.trans hd)
    refine ⟨?_, fun _ => hua ▸ hu⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hvm ▸ hv
    · exact ih.1 x hx

theorem edge_on' {P : List (Fin n)} {e : GEdge} {a b : Fin n}
    (ha : a ∈ P) (hb : b ∈ P) (hs : e.src = a.val) (hd : e.dst = b.val) :
    onSlots P e = true := by
  simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  exact ⟨⟨a, ha, hs.symm⟩, ⟨b, hb, hd.symm⟩⟩

/-- A walk whose slots all lie in `P` survives restricting the edges to those on `P`. -/
theorem VWalk.filter_on {es : List GEdge} {P : List (Fin n)} {a z : Fin n}
    {vs : List (Fin n)} (w : VWalk n es a vs z) :
    a ∈ P → (∀ u ∈ vs, u ∈ P) → VWalk n (es.filter (onSlots P)) a vs z := by
  induction w with
  | nil a => exact fun _ _ => VWalk.nil a
  | @cons a m z vs e he hs hd _ ih =>
    intro ha hvs
    have hm : m ∈ P := hvs m (by simp)
    exact VWalk.cons e (List.mem_filter.mpr ⟨he, edge_on' ha hm hs hd⟩) hs hd
      (ih hm fun u hu => hvs u (by simp [hu]))

/-- Every entered slot but the last is in `dropLast`; the last is the endpoint. -/
theorem VWalk.mem_dropLast {es : List GEdge} {a z : Fin n} {vs : List (Fin n)}
    (w : VWalk n es a vs z) : ∀ u ∈ vs, u ∈ vs.dropLast ∨ u = z := by
  induction w with
  | nil a => simp
  | @cons a m z vs e he hs hd tail ih =>
    intro u hu
    cases vs with
    | nil =>
      cases tail
      right
      simpa using hu
    | cons v vs' =>
      rw [List.dropLast_cons_cons]
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl (by simp)
      · rcases ih u hu with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-! ## Route slot lists -/

/-- `V` is the slot list of a walk of length `1..ℓ` in `es` from a slot of `S` to a slot of `T`:
its start followed by every slot it enters. -/
def RouteSlots (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) (V : List (Fin n)) : Prop :=
  ∃ a ∈ S, ∃ z ∈ T, ∃ vs : List (Fin n),
    V = a :: vs ∧ 1 ≤ vs.length ∧ vs.length ≤ ℓ ∧ VWalk n es a vs z

theorem ulinkQ_iff_routeSlots {ℓ : Nat} {S T : List (Fin n)} {es : List GEdge} :
    ULinkQ n ℓ S T es ↔ ∃ V, RouteSlots n ℓ S T es V := by
  constructor
  · rintro ⟨a, ha, z, hz, k, h1, h2, w⟩
    obtain ⟨vs, rfl, w'⟩ := uwalk_iff_vwalk.mp w
    exact ⟨a :: vs, a, ha, z, hz, vs, rfl, h1, h2, w'⟩
  · rintro ⟨V, a, ha, z, hz, vs, -, h1, h2, w⟩
    exact ⟨a, ha, z, hz, vs.length, h1, h2, uwalk_iff_vwalk.mpr ⟨vs, rfl, w⟩⟩

theorem RouteSlots.mono {ℓ : Nat} {S T : List (Fin n)} {es es' : List GEdge}
    {V : List (Fin n)} (h : ∀ e ∈ es, e ∈ es') (r : RouteSlots n ℓ S T es V) :
    RouteSlots n ℓ S T es' V := by
  obtain ⟨a, ha, z, hz, vs, hV, h1, h2, w⟩ := r
  exact ⟨a, ha, z, hz, vs, hV, h1, h2, w.mono h⟩

theorem RouteSlots.on {ℓ : Nat} {S T : List (Fin n)} {es : List GEdge} {V P : List (Fin n)}
    (h : ∀ e ∈ es, onSlots P e = true) (r : RouteSlots n ℓ S T es V) : ∀ u ∈ V, u ∈ P := by
  obtain ⟨a, -, z, -, vs, rfl, h1, -, w⟩ := r
  obtain ⟨hvs, ha⟩ := w.slots_on h
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ha (List.ne_nil_of_length_pos h1)
  · exact hvs u hu

theorem RouteSlots.lift {ℓ : Nat} {S T : List (Fin n)} {es : List GEdge} {V P : List (Fin n)}
    (r : RouteSlots n ℓ S T es V) (hP : ∀ u ∈ V, u ∈ P) :
    ULinkQ n ℓ S T (es.filter (onSlots P)) := by
  obtain ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩ := r
  exact ulinkQ_iff_routeSlots.mpr ⟨_, a, ha, z, hz, vs, rfl, h1, h2,
    w.filter_on (hP a (by simp)) (fun u hu => hP u (by simp [hu]))⟩

theorem hiN_on (p : Standin n) : ∀ e ∈ p.hiN, onSlots p.upSlots e = true :=
  fun e he => ((edgeOK_iff p e).mp (List.mem_filter.mp he).2).1

/-! ## Forced slots (target 1) -/

/-- Slots that may be present and are the source or destination of some known edge. -/
def knownEnds (p : Standin n) : List (Fin n) :=
  p.upSlots.filter (fun u => p.known.any (fun e => e.src == u.val || e.dst == u.val))

/-- The forced slots: `presentLo`, then the possible slots that are endpoints of known edges. -/
def forced (p : Standin n) : List (Fin n) := p.presentLo ++ knownEnds p

theorem forced_sub_upSlots (p : Standin n) : ∀ u ∈ forced p, u ∈ p.upSlots := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact List.mem_append_left _ hu
  · exact (List.mem_filter.mp hu).1

/-- **Forced slots.** Every completion contains every forced slot. -/
theorem forced_mem (p : Standin n) {c : List (Fin n) × List GEdge} (hc : c ∈ p.Γ) :
    ∀ u ∈ forced p, u ∈ c.1 := by
  obtain ⟨hlo, -, hkn, -, -, hon⟩ := hc
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hlo u hu
  · simp only [knownEnds, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hu
    obtain ⟨-, e, he, hsd⟩ := hu
    have hp := hon e (hkn e he)
    simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨v, hv, hvs⟩, ⟨w, hw, hwd⟩⟩ := hp
    rcases hsd with h | h
    · exact (Fin.ext (hvs.trans h) : v = u) ▸ hv
    · exact (Fin.ext (hwd.trans h) : w = u) ▸ hw

theorem known_on_forced (p : Standin n) (hok : p.loOK = true) :
    ∀ e ∈ p.known, onSlots (forced p) e = true := by
  intro e he
  have hup := ((edgeOK_iff p e).mp (List.all_eq_true.mp hok e he)).1
  simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hup
  obtain ⟨⟨u, hu, hus⟩, ⟨v, hv, hvd⟩⟩ := hup
  refine edge_on' (a := u) (b := v) (List.mem_append_right _ ?_) (List.mem_append_right _ ?_)
    hus.symm hvd.symm
  · simp only [knownEnds, List.mem_filter, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨hu, e, he, Or.inl hus.symm⟩
  · simp only [knownEnds, List.mem_filter, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨hv, e, he, Or.inr hvd.symm⟩

/-- **The forced completion.** With consistent declared facts, the forced slots with the known
edges form a completion. -/
theorem forced_completion (p : Standin n) (hok : p.loOK = true) :
    (forced p, p.known) ∈ p.Γ :=
  ⟨fun u hu => List.mem_append_left _ hu, forced_sub_upSlots p, fun _ h => h,
    fun _ h => Or.inl h, fun e he => ((edgeOK_iff p e).mp (List.all_eq_true.mp hok e he)).2,
    known_on_forced p hok⟩

/-! ## Counting -/

theorem hiddenCount_mono (hidden : Finset (Fin n)) {A B : List (Fin n)}
    (h : ∀ u ∈ A, u ∈ B) : hiddenCount hidden A ≤ hiddenCount hidden B := by
  unfold hiddenCount
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hu, hh⟩ := Finset.mem_inter.mp hu
  exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (h u (List.mem_toFinset.mp hu)), hh⟩

theorem hiddenCount_append_le (hidden : Finset (Fin n)) (B xs : List (Fin n)) :
    hiddenCount hidden (B ++ xs) ≤ hiddenCount hidden B + xs.length := by
  have hsub : (B ++ xs).toFinset ∩ hidden ⊆ (B.toFinset ∩ hidden) ∪ xs.toFinset := by
    intro u hu
    obtain ⟨hu, hh⟩ := Finset.mem_inter.mp hu
    rcases List.mem_append.mp (List.mem_toFinset.mp hu) with hb | hx
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb, hh⟩)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le xs) _))

/-! ## The slot completion and the two bounds (target 2) -/

/-- The completion keeping the forced slots, the slots `V`, and every admissible edge on them. -/
abbrev slotCompletion (p : Standin n) (V : List (Fin n)) : List (Fin n) × List GEdge :=
  (forced p ++ V, p.hiN.filter (onSlots (forced p ++ V)))

theorem slotCompletion_mem (p : Standin n) (hok : p.loOK = true) {V : List (Fin n)}
    (hV : ∀ u ∈ V, u ∈ p.upSlots) : slotCompletion p V ∈ p.Γ := by
  refine ⟨fun u hu => List.mem_append_left _ (List.mem_append_left _ hu), ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact forced_sub_upSlots p u hu
    · exact hV u hu
  · intro e he
    exact List.mem_filter.mpr ⟨known_sub_hiN p hok e he,
      onSlots_mono (fun u hu => List.mem_append_left _ hu) (known_on_forced p hok e he)⟩
  · intro f hf
    exact List.mem_append.mp (List.mem_filter.mp (List.mem_filter.mp hf).1).1
  · intro f hf
    exact ((edgeOK_iff p f).mp (List.mem_filter.mp (List.mem_filter.mp hf).1).2).2
  · intro f hf
    exact (List.mem_filter.mp hf).2

/-- **Upper bound (2a).** A walk in `hiN` is realized by the completion on the forced slots and
the walk's slots, whose hidden count is exactly `hiddenCount hidden (forced p ++ V)`. -/
theorem upper (p : Standin n) (hidden : Finset (Fin n)) (hok : p.loOK = true)
    {ℓ : Nat} {S T V : List (Fin n)} (hV : RouteSlots n ℓ S T p.hiN V) :
    slotCompletion p V ∈ p.Γ ∧ ULinkQ n ℓ S T (slotCompletion p V).2 ∧
      hiddenCount hidden (slotCompletion p V).1 = hiddenCount hidden (forced p ++ V) :=
  ⟨slotCompletion_mem p hok (hV.on (hiN_on p)),
    hV.lift fun u hu => List.mem_append_right _ hu, rfl⟩

/-- **Lower bound (2b), slot form.** A completion answering yes contains the forced slots and the
slots of one of its own walks, which is a walk of `hiN`. -/
theorem route_extract (p : Standin n) {c : List (Fin n) × List GEdge} (hc : c ∈ p.Γ)
    {ℓ : Nat} {S T : List (Fin n)} (hq : ULinkQ n ℓ S T c.2) :
    ∃ V, RouteSlots n ℓ S T c.2 V ∧ RouteSlots n ℓ S T p.hiN V ∧
      ∀ u ∈ forced p ++ V, u ∈ c.1 := by
  obtain ⟨V, hV⟩ := ulinkQ_iff_routeSlots.mp hq
  obtain ⟨-, -, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  refine ⟨V, hV, hV.mono hhi, ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact forced_mem p hc u hu
  · exact hV.on hc.2.2.2.2.2 u hu

/-- **Lower bound (2b), count form.** -/
theorem lower (p : Standin n) (hidden : Finset (Fin n)) {c : List (Fin n) × List GEdge}
    (hc : c ∈ p.Γ) {ℓ : Nat} {S T : List (Fin n)} (hq : ULinkQ n ℓ S T c.2) :
    ∃ V, RouteSlots n ℓ S T p.hiN V ∧
      hiddenCount hidden (forced p ++ V) ≤ hiddenCount hidden c.1 := by
  obtain ⟨V, -, hV, hsub⟩ := route_extract p hc hq
  exact ⟨V, hV, hiddenCount_mono hidden hsub⟩

/-! ## Sharing one capped completion among several questions (target 4, general) -/

/-- A bounded route question: sources, targets and length bound. -/
structure RouteQ (n : Nat) where
  S : List (Fin n)
  T : List (Fin n)
  ℓ : Nat

/-- **Sharing.** One capped completion answers yes to every question `Q i` iff the declared facts
are consistent and there are walks `W i` in `hiN`, one per question, whose slots together with the
forced slots have hidden count at most `cap`. -/
theorem shared_capped_iff (p : Standin n) (hidden : Finset (Fin n)) (cap : Nat) {m : Nat}
    (Q : Fin m → RouteQ n) :
    (∃ c ∈ capped p hidden cap, ∀ i, ULinkQ n (Q i).ℓ (Q i).S (Q i).T c.2) ↔
      p.loOK = true ∧ ∃ W : Fin m → List (Fin n),
        (∀ i, RouteSlots n (Q i).ℓ (Q i).S (Q i).T p.hiN (W i)) ∧
        hiddenCount hidden (forced p ++ (List.ofFn W).flatten) ≤ cap := by
  constructor
  · rintro ⟨c, ⟨hc, hcap⟩, hq⟩
    have hok : p.loOK = true := ((edges_family p c.2).mp ⟨c.1, hc⟩).1
    have hx : ∀ i, ∃ V, RouteSlots n (Q i).ℓ (Q i).S (Q i).T p.hiN V ∧
        ∀ u ∈ forced p ++ V, u ∈ c.1 := fun i => by
      obtain ⟨V, -, hV, hs⟩ := route_extract p hc (hq i)
      exact ⟨V, hV, hs⟩
    choose W hW hs using hx
    refine ⟨hok, W, hW, le_trans (hiddenCount_mono hidden ?_) hcap⟩
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact forced_mem p hc u hu
    · obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact hs i u (List.mem_append_right _ hul)
  · rintro ⟨hok, W, hW, hcap⟩
    have hWi : ∀ i, ∀ u ∈ W i, u ∈ (List.ofFn W).flatten := fun i u hu =>
      List.mem_flatten.mpr ⟨W i, List.mem_ofFn.mpr ⟨i, rfl⟩, hu⟩
    have hup : ∀ u ∈ (List.ofFn W).flatten, u ∈ p.upSlots := by
      intro u hu
      obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact (hW i).on (hiN_on p) u hul
    refine ⟨slotCompletion p (List.ofFn W).flatten, ⟨slotCompletion_mem p hok hup, hcap⟩, ?_⟩
    intro i
    exact (hW i).lift fun u hu => List.mem_append_right _ (hWi i u hu)

/-! ## One question: exact, baseline-free cap (target 2, conclusion) -/

/-- **Exact cap for a possible yes**, a corollary of `shared_capped_iff` with one question. -/
theorem capped_yes_iff (p : Standin n) (hidden : Finset (Fin n)) (cap ℓ : Nat)
    (S T : List (Fin n)) :
    (∃ c ∈ capped p hidden cap, ULinkQ n ℓ S T c.2) ↔
      p.loOK = true ∧ ∃ V, RouteSlots n ℓ S T p.hiN V ∧
        hiddenCount hidden (forced p ++ V) ≤ cap := by
  have h := shared_capped_iff p hidden cap (fun _ : Fin 1 => ⟨S, T, ℓ⟩)
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h
  constructor
  · rintro ⟨c, hc, hq⟩
    obtain ⟨hok, W, hW, hcap⟩ := h.mp ⟨c, hc, fun _ => hq⟩
    exact ⟨hok, W 0, hW 0, hcap⟩
  · rintro ⟨hok, V, hV, hcap⟩
    obtain ⟨c, hc, hq⟩ := h.mpr ⟨hok, fun _ => V, fun _ => hV, hcap⟩
    exact ⟨c, hc, hq 0⟩

theorem exists_cost (p : Standin n) (hidden : Finset (Fin n)) {ℓ : Nat} {S T : List (Fin n)}
    (h : ULinkQ n ℓ S T p.hiN) :
    ∃ k, ∃ V, RouteSlots n ℓ S T p.hiN V ∧ hiddenCount hidden (forced p ++ V) ≤ k := by
  obtain ⟨V, hV⟩ := ulinkQ_iff_routeSlots.mp h
  exact ⟨_, V, hV, le_rfl⟩

open Classical in
/-- The least hidden count of `forced p ++ V` over walks `V` in `hiN` answering the question. -/
noncomputable def leastCap (p : Standin n) (hidden : Finset (Fin n)) (ℓ : Nat)
    (S T : List (Fin n)) (h : ULinkQ n ℓ S T p.hiN) : Nat :=
  Nat.find (exists_cost p hidden h)

/-- **Exact threshold.** When yes is possible at all, it is possible in the capped family exactly
when the cap is at least `leastCap`. -/
theorem capped_yes_iff_leastCap (p : Standin n) (hidden : Finset (Fin n)) (hok : p.loOK = true)
    {ℓ : Nat} {S T : List (Fin n)} (h : ULinkQ n ℓ S T p.hiN) (cap : Nat) :
    (∃ c ∈ capped p hidden cap, ULinkQ n ℓ S T c.2) ↔ leastCap p hidden ℓ S T h ≤ cap := by
  classical
  rw [capped_yes_iff, leastCap, Nat.find_le_iff]
  constructor
  · rintro ⟨-, V, hV, hc⟩
    exact ⟨cap, le_rfl, V, hV, hc⟩
  · rintro ⟨k, hk, V, hV, hc⟩
    exact ⟨hok, V, hV, hc.trans hk⟩

/-- **The earlier baseline budget as a corollary.** With any admissible baseline completion
containing `S` and `T`, the budget `hiddenCount hidden B + (ℓ - 1)` suffices. -/
theorem capped_yes_of_baseline (p : Standin n) (hidden : Finset (Fin n))
    {B : List (Fin n)} {baseEdges : List GEdge} (hB : (B, baseEdges) ∈ p.Γ)
    {S T : List (Fin n)} {ℓ cap : Nat}
    (hS : ∀ u ∈ S, u ∈ B) (hT : ∀ u ∈ T, u ∈ B)
    (budget : hiddenCount hidden B + (ℓ - 1) ≤ cap)
    (hy : ∃ c ∈ p.Γ, ULinkQ n ℓ S T c.2) :
    ∃ c ∈ capped p hidden cap, ULinkQ n ℓ S T c.2 := by
  obtain ⟨hok, hhi⟩ := (possYes_iff p S T ℓ).mp hy
  obtain ⟨V, hV⟩ := ulinkQ_iff_routeSlots.mp hhi
  refine (capped_yes_iff p hidden cap ℓ S T).mpr ⟨hok, V, hV, ?_⟩
  obtain ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩ := hV
  have hsub : ∀ u ∈ forced p ++ a :: vs, u ∈ B ++ vs.dropLast := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (forced_mem p hB u hu)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_append_left _ (hS u ha)
      · rcases w.mem_dropLast u hu with h | rfl
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ (hT u hz)
  refine (hiddenCount_mono hidden hsub).trans ((hiddenCount_append_le hidden B _).trans ?_)
  rw [List.length_dropLast]
  omega

/-- **Possible no in the capped family.** -/
theorem capped_no_iff (p : Standin n) (hidden : Finset (Fin n)) (cap ℓ : Nat)
    (S T : List (Fin n)) :
    (∃ c ∈ capped p hidden cap, ¬ ULinkQ n ℓ S T c.2) ↔
      p.loOK = true ∧ ¬ ULinkQ n ℓ S T p.known ∧ hiddenCount hidden (forced p) ≤ cap := by
  constructor
  · rintro ⟨c, ⟨hc, hcap⟩, hq⟩
    obtain ⟨hok, hkn, -⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, fun h => hq (ulinkQ_mono hkn h),
      (hiddenCount_mono hidden (forced_mem p hc)).trans hcap⟩
  · rintro ⟨hok, hq, hcap⟩
    exact ⟨(forced p, p.known), ⟨forced_completion p hok, hcap⟩, hq⟩

/-- Restricting the edges of `hiN` to any slot list containing a completion's slots keeps its
routes. Used to refute small caps on concrete stand-ins by evaluation. -/
theorem route_on_slots (p : Standin n) {c : List (Fin n) × List GEdge} (hc : c ∈ p.Γ)
    {P : List (Fin n)} (hP : ∀ u ∈ c.1, u ∈ P) {ℓ : Nat} {S T : List (Fin n)}
    (hq : ULinkQ n ℓ S T c.2) : ULinkQ n ℓ S T (p.hiN.filter (onSlots P)) := by
  obtain ⟨-, -, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  refine ulinkQ_mono (fun e he => List.mem_filter.mpr ⟨hhi e he, ?_⟩) hq
  exact onSlots_mono hP (hc.2.2.2.2.2 e he)

end HiddenRoute.Exact
