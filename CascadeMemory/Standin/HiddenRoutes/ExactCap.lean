import Cascade.Standin.Presence
import CascadeMemory.Standin.HiddenRoutes.HiddenCount

/-!
# Exact hidden-slot caps for bounded route questions

* The forced slots `p.minSlots` are present in every completion, and with consistent facts they form a completion with
  the known edges (`Standin.minSlots_sub`, `Standin.bot_mem`).
* `RouteSlots n ℓ S T es V` says that `V` is the slot list of a walk of length `1..ℓ` in `es` from `S` to `T`
  (`ulinkQ_iff_routeSlots`).
* `exists_serving_open_iff`: `k ≥ 1` completions, each within its own cap, answer yes between them to finitely many
  questions, each read through its own set of open edges, iff the declared facts are consistent and there are an
  assignment of the questions to the completions and routes in the open part of the upper graph, one per question, such
  that the forced slots and the routes assigned to each completion have hidden count at most its cap.  For `k = 0` and
  no questions the left side holds whether or not the facts are consistent.
* `shared_capped_iff` is the case of one completion with all edges open, `capped_yes_open_iff` and `capped_yes_iff` that
  of one question.
* `capped_yes_iff_leastCap`: with consistent facts and a route in the upper graph, yes is possible within a cap iff the
  cap is at least `leastCap`.
* `capped_no_iff`: no is possible within a cap iff the facts are consistent, the known edges give no route, and the
  forced slots alone meet the cap.
-/

namespace Cascade.Standin.HiddenRoutes.ExactCap
open Cascade Cascade.Standin Prep Reduce HiddenRoutes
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

theorem VWalk.filter_on {es : List GEdge} {P : List (Fin n)} {a z : Fin n}
    {vs : List (Fin n)} (w : VWalk n es a vs z) :
    a ∈ P → (∀ u ∈ vs, u ∈ P) → VWalk n (es.filter (onSlots P)) a vs z := by
  induction w with
  | nil a => exact fun _ _ => VWalk.nil a
  | @cons a m z vs e he hs hd _ ih =>
    intro ha hvs
    have hm : m ∈ P := hvs m (by simp)
    exact VWalk.cons e (List.mem_filter.mpr ⟨he, edge_on ha hm hs hd⟩) hs hd
      (ih hm fun u hu => hvs u (by simp [hu]))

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

theorem hiN_on (p : Standin n) : ∀ e ∈ p.hiN, onSlots p.upSlots e = «true» :=
  fun e he => ((edgeOK_iff p e).mp (List.mem_filter.mp he).2).1

/-! ## Counting -/

theorem hiddenCount_mono (hidden : Finset (Fin n)) {A B : List (Fin n)}
    (h : ∀ u ∈ A, u ∈ B) : hiddenCount hidden A ≤ hiddenCount hidden B := by
  unfold hiddenCount
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hu, hh⟩ := Finset.mem_inter.mp hu
  exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (h u (List.mem_toFinset.mp hu)), hh⟩

/-! ## The slot completion and the two bounds -/

/-- The completion keeping the forced slots, the slots `V`, and every admissible edge on them. -/
abbrev slotCompletion (p : Standin n) (V : List (Fin n)) : List (Fin n) × List GEdge :=
  (p.minSlots ++ V, p.hiN.filter (onSlots (p.minSlots ++ V)))

theorem slotCompletion_mem (p : Standin n) (hok : p.loOK = true) {V : List (Fin n)}
    (hV : ∀ u ∈ V, u ∈ p.upSlots) : slotCompletion p V ∈ p.Γ := by
  obtain ⟨-, hup, -, -, -, hon⟩ := bot_mem p hok
  refine ⟨fun u hu => List.mem_append_left _ (List.mem_append_left _ hu), ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hup u hu
    · exact hV u hu
  · intro e he
    exact List.mem_filter.mpr ⟨known_sub_hiN p hok e he,
      onSlots_mono (fun u hu => List.mem_append_left _ hu) (hon e he)⟩
  · intro f hf
    exact List.mem_append.mp (List.mem_filter.mp (List.mem_filter.mp hf).1).1
  · intro f hf
    exact ((edgeOK_iff p f).mp (List.mem_filter.mp (List.mem_filter.mp hf).1).2).2
  · intro f hf
    exact (List.mem_filter.mp hf).2

theorem route_extract (p : Standin n) {c : List (Fin n) × List GEdge} (hc : c ∈ p.Γ)
    {ℓ : Nat} {S T : List (Fin n)} (hq : ULinkQ n ℓ S T c.2) :
    ∃ V, RouteSlots n ℓ S T c.2 V ∧ RouteSlots n ℓ S T p.hiN V ∧
      ∀ u ∈ p.minSlots ++ V, u ∈ c.1 := by
  obtain ⟨V, hV⟩ := ulinkQ_iff_routeSlots.mp hq
  obtain ⟨-, -, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  refine ⟨V, hV, hV.mono hhi, ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact minSlots_sub hc u hu
  · exact hV.on hc.2.2.2.2.2 u hu

/-! ## Serving several questions within caps -/

/-- A bounded route question: sources, targets and length bound. -/
structure RouteQ (n : Nat) where
  S : List (Fin n)
  T : List (Fin n)
  ℓ : Nat

theorem exists_serving_open_iff {m k : ℕ} [NeZero k] (p : Standin n) (hidden : Finset (Fin n)) (cap : Fin k → ℕ)
    (Q : Fin m → RouteQ n) (O : Fin m → GEdge → Bool) :
    (∃ c : Fin k → List (Fin n) × List GEdge, (∀ j, c j ∈ capped p hidden (cap j)) ∧
        ∀ i, ∃ j, ULinkQ n (Q i).ℓ (Q i).S (Q i).T ((c j).2.filter (O i))) ↔
      p.loOK = true ∧ ∃ (f : Fin m → Fin k) (W : Fin m → List (Fin n)),
        (∀ i, RouteSlots n (Q i).ℓ (Q i).S (Q i).T (p.hiN.filter (O i)) (W i)) ∧
        ∀ j, hiddenCount hidden (p.minSlots ++ ((List.finRange m).filter (f · = j)).flatMap W) ≤ cap j := by
  constructor
  · rintro ⟨c, hc, hq⟩
    choose f hf using hq
    choose W hW using fun i => ulinkQ_iff_routeSlots.1 (hf i)
    have hE j := (edges_family p (c j).2).1 ⟨_, (hc j).1⟩
    refine ⟨(hE 0).1, f, W, fun i => (hW i).mono fun e he => ?_, fun j => (hiddenCount_mono hidden ?_).trans (hc j).2⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 he
      exact List.mem_filter.2 ⟨(hE _).2.2 e h1, h2⟩
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact minSlots_sub (hc j).1 u hu
      · obtain ⟨i, hi, hu'⟩ := List.mem_flatMap.1 hu
        obtain rfl : f i = j := by simpa using hi
        exact (hW i).on (fun e he => (hc _).1.2.2.2.2.2 e (List.mem_filter.1 he).1) u hu'
  · rintro ⟨hok, f, W, hW, hcap⟩
    refine ⟨fun j => slotCompletion p (((List.finRange m).filter (f · = j)).flatMap W),
      fun j => ⟨slotCompletion_mem p hok fun u hu => ?_, hcap j⟩, fun i => ⟨f i, ?_⟩⟩
    · obtain ⟨i, -, hu⟩ := List.mem_flatMap.1 hu
      exact (hW i).on (fun e he => hiN_on p e (List.mem_filter.1 he).1) u hu
    · refine ulinkQ_mono (fun e he => ?_) ((hW i).lift
        (P := p.minSlots ++ ((List.finRange m).filter (f · = f i)).flatMap W)
        fun u hu => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, by simp, hu⟩))
      simp only [List.mem_filter] at he ⊢
      exact ⟨⟨he.1.1, he.2⟩, he.1.2⟩

theorem shared_capped_iff {m : ℕ} (p : Standin n) (hidden : Finset (Fin n)) (cap : ℕ) (Q : Fin m → RouteQ n) :
    (∃ c ∈ capped p hidden cap, ∀ i, ULinkQ n (Q i).ℓ (Q i).S (Q i).T c.2) ↔
      p.loOK = true ∧ ∃ W : Fin m → List (Fin n), (∀ i, RouteSlots n (Q i).ℓ (Q i).S (Q i).T p.hiN (W i)) ∧
        hiddenCount hidden (p.minSlots ++ (List.ofFn W).flatten) ≤ cap := by
  have h := exists_serving_open_iff p hidden (fun _ : Fin 1 => cap) Q fun _ _ => true
  have e (W : Fin m → List (Fin n)) : (List.ofFn W).flatten = (List.finRange m).flatMap W := by
    rw [List.ofFn_eq_map]; rfl
  simpa [Fin.exists_fin_succ_pi, Unique.exists_iff, Subsingleton.elim _ (0 : Fin 1), e] using h

/-! ## One question -/

theorem capped_yes_open_iff (p : Standin n) (hidden : Finset (Fin n)) (cap ℓ : ℕ) (S T : List (Fin n))
    (O : GEdge → Bool) :
    (∃ c ∈ capped p hidden cap, ULinkQ n ℓ S T (c.2.filter O)) ↔
      p.loOK = true ∧ ∃ V, RouteSlots n ℓ S T (p.hiN.filter O) V ∧ hiddenCount hidden (p.minSlots ++ V) ≤ cap := by
  have h := exists_serving_open_iff p hidden (fun _ : Fin 1 => cap) (fun _ : Fin 1 => ⟨S, T, ℓ⟩) fun _ => O
  constructor
  · rintro ⟨c, hc, hq⟩
    obtain ⟨hok, f, W, hW, hcap⟩ := h.1 ⟨fun _ => c, fun _ => hc, fun _ => ⟨0, hq⟩⟩
    exact ⟨hok, W 0, hW 0, by simpa [Subsingleton.elim _ (0 : Fin 1), List.finRange_succ] using hcap 0⟩
  · rintro ⟨hok, V, hV, hcap⟩
    obtain ⟨c, hc, hq⟩ := h.2 ⟨hok, fun _ => 0, fun _ => V, fun _ => hV, fun j => by
      simpa [Subsingleton.elim _ (0 : Fin 1), List.finRange_succ] using hcap⟩
    obtain ⟨j, hq⟩ := hq 0
    exact ⟨c j, hc j, hq⟩

theorem capped_yes_iff (p : Standin n) (hidden : Finset (Fin n)) (cap ℓ : Nat)
    (S T : List (Fin n)) :
    (∃ c ∈ capped p hidden cap, ULinkQ n ℓ S T c.2) ↔
      p.loOK = true ∧ ∃ V, RouteSlots n ℓ S T p.hiN V ∧
        hiddenCount hidden (p.minSlots ++ V) ≤ cap := by
  simpa using capped_yes_open_iff p hidden cap ℓ S T fun _ => true

theorem exists_cost (p : Standin n) (hidden : Finset (Fin n)) {ℓ : Nat} {S T : List (Fin n)}
    (h : ULinkQ n ℓ S T p.hiN) :
    ∃ k, ∃ V, RouteSlots n ℓ S T p.hiN V ∧ hiddenCount hidden (p.minSlots ++ V) ≤ k := by
  obtain ⟨V, hV⟩ := ulinkQ_iff_routeSlots.mp h
  exact ⟨_, V, hV, le_rfl⟩

open Classical in
/-- The least hidden count of `p.minSlots ++ V` over walks `V` in `hiN` answering the question. -/
noncomputable def leastCap (p : Standin n) (hidden : Finset (Fin n)) (ℓ : Nat)
    (S T : List (Fin n)) (h : ULinkQ n ℓ S T p.hiN) : Nat :=
  Nat.find (exists_cost p hidden h)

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

theorem capped_no_iff (p : Standin n) (hidden : Finset (Fin n)) (cap ℓ : Nat)
    (S T : List (Fin n)) :
    (∃ c ∈ capped p hidden cap, ¬ ULinkQ n ℓ S T c.2) ↔
      p.loOK = true ∧ ¬ ULinkQ n ℓ S T p.known ∧ hiddenCount hidden p.minSlots ≤ cap := by
  constructor
  · rintro ⟨c, ⟨hc, hcap⟩, hq⟩
    obtain ⟨hok, hkn, -⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, fun h => hq (ulinkQ_mono hkn h),
      (hiddenCount_mono hidden (minSlots_sub hc)).trans hcap⟩
  · rintro ⟨hok, hq, hcap⟩
    exact ⟨(p.minSlots, p.known), ⟨bot_mem p hok, hcap⟩, hq⟩

theorem route_on_slots (p : Standin n) {c : List (Fin n) × List GEdge} (hc : c ∈ p.Γ)
    {P : List (Fin n)} (hP : ∀ u ∈ c.1, u ∈ P) {ℓ : Nat} {S T : List (Fin n)}
    (hq : ULinkQ n ℓ S T c.2) : ULinkQ n ℓ S T (p.hiN.filter (onSlots P)) := by
  obtain ⟨-, -, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  refine ulinkQ_mono (fun e he => List.mem_filter.mpr ⟨hhi e he, ?_⟩) hq
  exact onSlots_mono hP (hc.2.2.2.2.2 e he)

end Cascade.Standin.HiddenRoutes.ExactCap
