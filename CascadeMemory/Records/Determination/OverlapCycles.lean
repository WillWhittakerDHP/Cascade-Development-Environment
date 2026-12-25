import CascadeMemory.Records.Determination.LinearReadings
import CascadeMemory.Records.Determination.Reliability

/-!
# Two overlapping records and the cycles of the allowed pairs

Records on `X × S` and `S × Y` of a law on `G ⊆ X × S × Y` see, for each overlap value `s`, a bipartite graph
of allowed pairs.  They fix the probability of `Q` iff `Q` has alternating sum zero around every cycle of
every one of these graphs (`overlap_determines_iff_cycles`), so they fix every question iff the graphs are
forests (`overlap_determines_all_iff_acyclic`).  If moreover the two sides are conditionally independent given
the overlap, the two records fix the whole law (`eq_of_condIndep`).  The graph fact used is that an antisymmetric
step function is a difference of vertex values iff it sums to zero around every cycle
(`exists_potential_iff_cycles`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination.OverlapCycles

open Finset SimpleGraph
open Reliability (xsMarg syMarg mass)

section Potential

variable {V A : Type*} [AddCommGroup A] {H : SimpleGraph V}

/-- The sum of `σ` along the steps of a walk. -/
def walkSum (σ : V → V → A) {u v : V} (p : H.Walk u v) : A := (p.darts.map fun d => σ d.fst d.snd).sum

@[simp] lemma walkSum_nil (σ : V → V → A) (u : V) : walkSum σ (Walk.nil : H.Walk u u) = 0 := rfl

@[simp] lemma walkSum_cons (σ : V → V → A) {u v w : V} (h : H.Adj u v) (p : H.Walk v w) :
    walkSum σ (Walk.cons h p) = σ u v + walkSum σ p := by simp [walkSum]

lemma walkSum_append (σ : V → V → A) {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    walkSum σ (p.append q) = walkSum σ p + walkSum σ q := by simp [walkSum]

lemma walkSum_reverse {σ : V → V → A} (hσ : ∀ u v, σ v u = -σ u v) {u v : V} (p : H.Walk u v) :
    walkSum σ p.reverse = -walkSum σ p := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.reverse_cons, walkSum_append, ih, walkSum_cons, walkSum_cons, walkSum_nil, hσ u v]
    abel

theorem exists_potential_iff_cycles (σ : V → V → A) (hσ : ∀ u v, σ v u = -σ u v) :
    (∃ f : V → A, ∀ u v, H.Adj u v → σ u v = f v - f u) ↔
      ∀ (u : V) (c : H.Walk u u), c.IsCycle → walkSum σ c = 0 := by
  classical
  constructor
  · rintro ⟨f, hf⟩ u c _
    have : ∀ {u v : V} (p : H.Walk u v), walkSum σ p = f v - f u := by
      intro u v p
      induction p with
      | nil => simp
      | cons h p ih => rw [walkSum_cons, ih, hf _ _ h]; abel
    rw [this, sub_self]
  · intro h
    have hby : ∀ {u v : V} (p : H.Walk u v), walkSum σ p.bypass = walkSum σ p := by
      intro u v p
      induction p with
      | nil => rfl
      | @cons u v w e p ih =>
        rw [walkSum_cons, ← ih, Walk.bypass]
        split_ifs with hs
        · have hsplit := congrArg (walkSum σ) (p.bypass.take_spec hs)
          rw [walkSum_append] at hsplit
          have hp : (p.bypass.takeUntil u hs).IsPath := (p.bypass_isPath).takeUntil hs
          have hz : σ u v + walkSum σ (p.bypass.takeUntil u hs) = 0 := by
            by_cases he : s(u, v) ∈ (p.bypass.takeUntil u hs).edges
            · generalize p.bypass.takeUntil u hs = t at hp he
              cases t with
              | nil => simp at he
              | @cons _ x _ e' t =>
                rw [Walk.cons_isPath_iff] at hp
                rw [Walk.edges_cons, List.mem_cons] at he
                rcases he with he | he
                · have hx : x = u := by
                    rcases Sym2.eq_iff.1 he with ⟨a, _⟩ | ⟨a, _⟩
                    · exact absurd a e.ne
                    · exact a.symm
                  subst hx
                  rw [Walk.isPath_iff_eq_nil.1 hp.1]
                  rw [walkSum_cons, walkSum_nil, hσ v x]; abel
                · exact absurd (t.snd_mem_support_of_mem_edges he) hp.2
            · exact h u (Walk.cons e _) (Walk.cons_isCycle_iff _ e |>.2 ⟨hp, he⟩) ▸
                (walkSum_cons σ e _).symm
          rw [← hsplit, ← add_assoc, hz, zero_add]
        · rw [walkSum_cons]
    have hclosed : ∀ {u : V} (c : H.Walk u u), walkSum σ c = 0 := by
      intro u c
      rw [← hby, Walk.isPath_iff_eq_nil.1 c.bypass_isPath, walkSum_nil]
    let r : V → V := fun v => (H.connectedComponentMk v).out
    have hr : ∀ v, H.Reachable (r v) v := fun v =>
      ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v))
    refine ⟨fun v => walkSum σ (hr v).some, fun u v e => ?_⟩
    have hruv : r u = r v := by
      simp only [r, ConnectedComponent.sound e.reachable]
    have key : ∀ (a b : V) (_ : a = b) (p : H.Walk a u) (q : H.Walk b v),
        σ u v = walkSum σ q - walkSum σ p := by
      rintro a _ rfl p q
      have := hclosed ((p.append (Walk.cons e Walk.nil)).append q.reverse)
      rw [walkSum_append, walkSum_append, walkSum_reverse hσ, walkSum_cons, walkSum_nil] at this
      rw [← sub_eq_zero, ← this]; abel
    exact key _ _ hruv _ _

end Potential

variable {X S Y : Type*}

/-- The bipartite graph of the pairs allowed with the overlap value `s`. -/
def allowedPairs (G : Set (X × S × Y)) (s : S) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x, .inr y => (x, s, y) ∈ G
    | .inr y, .inl x => (x, s, y) ∈ G
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- A function of pairs, signed by the direction in which a step crosses from one side to the other. -/
def alternating (h : X → Y → ℚ) : X ⊕ Y → X ⊕ Y → ℚ
  | .inl x, .inr y => h x y
  | .inr y, .inl x => -h x y
  | _, _ => 0

variable [Fintype X] [Fintype S] [Fintype Y]

/-- The two records fix the weight of `Q` over nonnegative laws vanishing off `G`. -/
def OverlapDetermines (G : Set (X × S × Y)) (Q : X → S → Y → Bool) : Prop :=
  ∀ μ ν : X → S → Y → ℚ, (∀ x s y, 0 ≤ μ x s y) → (∀ x s y, 0 ≤ ν x s y) →
    (∀ x s y, (x, s, y) ∉ G → μ x s y = 0) → (∀ x s y, (x, s, y) ∉ G → ν x s y = 0) →
    xsMarg μ = xsMarg ν → syMarg μ = syMarg ν → mass Q μ = mass Q ν

theorem overlap_determines_iff_sum (G : Set (X × S × Y)) (Q : X → S → Y → Bool) :
    OverlapDetermines G Q ↔ ∃ (f : X → S → ℚ) (g : S → Y → ℚ),
      ∀ x s y, (x, s, y) ∈ G → (if Q x s y then (1 : ℚ) else 0) = f x s + g s y := by
  classical
  have hmass : ∀ μ : X → S → Y → ℚ,
      mass Q μ = ∑ x, ∑ s, ∑ y, μ x s y * (if Q x s y then (1 : ℚ) else 0) := fun μ => by
    simp [mass]
  constructor
  · intro h
    let L : (X × S × Y → ℚ) →ₗ[ℚ] (X → S → ℚ) × (S → Y → ℚ) :=
      { toFun := fun μ => (xsMarg fun x s y => μ (x, s, y), syMarg fun x s y => μ (x, s, y))
        map_add' := fun μ ν => by
          ext <;> simp [xsMarg, syMarg, sum_add_distrib]
        map_smul' := fun c μ => by
          ext <;> simp [xsMarg, syMarg, mul_sum] }
    obtain ⟨g, hg⟩ := (reading_determines_iff G L fun p => if Q p.1 p.2.1 p.2.2 then 1 else 0).1 (by
      intro μ ν hμ hν hμG hνG hL
      have := h (fun x s y => μ (x, s, y)) (fun x s y => ν (x, s, y)) (fun _ _ _ => hμ _)
        (fun _ _ _ => hν _) (fun _ _ _ => hμG _) (fun _ _ _ => hνG _)
        (congrArg Prod.fst hL) (congrArg Prod.snd hL)
      rw [hmass, hmass] at this
      simpa [dotProduct, Fintype.sum_prod_type] using this)
    refine ⟨fun x s => g (Pi.single x (Pi.single s 1), 0), fun s y => g (0, Pi.single s (Pi.single y 1)),
      fun x s y hG => ?_⟩
    rw [hg _ hG, ← map_add]
    congr 1
    refine Prod.ext ?_ ?_
    · funext x' s'
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, xsMarg, Pi.single_apply, Prod.mk.injEq,
        Prod.fst_add, add_zero]
      by_cases hx : x' = x <;> by_cases hs : s' = s <;> simp [hx, hs]
    · funext s' y'
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, syMarg, Pi.single_apply, Prod.mk.injEq,
        Prod.snd_add, zero_add]
      by_cases hy : y' = y <;> by_cases hs : s' = s <;> simp [hy, hs]
  · rintro ⟨f, g, hfg⟩ μ ν _ _ hμ hν hxs hsy
    have key : ∀ w : X → S → Y → ℚ, (∀ x s y, (x, s, y) ∉ G → w x s y = 0) →
        mass Q w = (∑ x, ∑ s, xsMarg w x s * f x s) + ∑ s, ∑ y, syMarg w s y * g s y := by
      intro w hw
      have e : ∀ x s y, w x s y * (if Q x s y then (1 : ℚ) else 0) =
          w x s y * f x s + w x s y * g s y := by
        intro x s y
        by_cases hG : (x, s, y) ∈ G
        · rw [hfg x s y hG, mul_add]
        · simp [hw x s y hG]
      simp only [hmass, e, sum_add_distrib, xsMarg, syMarg, sum_mul]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_comm
    rw [key μ hμ, key ν hν, hxs, hsy]

theorem overlap_determines_iff_cycles (G : Set (X × S × Y)) (Q : X → S → Y → Bool) :
    OverlapDetermines G Q ↔ ∀ (s : S) (v : X ⊕ Y) (c : (allowedPairs G s).Walk v v), c.IsCycle →
      walkSum (alternating fun x y => if Q x s y then 1 else 0) c = 0 := by
  rw [overlap_determines_iff_sum]
  have hσ : ∀ (h : X → Y → ℚ) (u v : X ⊕ Y), alternating h v u = -alternating h u v := by
    rintro h (x | y) (x' | y') <;> simp [alternating]
  constructor
  · rintro ⟨f, g, hfg⟩ s
    refine (exists_potential_iff_cycles _ (hσ _)).1 ⟨Sum.elim (fun x => -f x s) (g s), ?_⟩
    rintro (x | y) (x' | y') h
    · exact h.elim
    · simp only [alternating, Sum.elim_inl, Sum.elim_inr, hfg x s y' h]; ring
    · simp only [alternating, Sum.elim_inl, Sum.elim_inr, hfg x' s y h]; ring
    · exact h.elim
  · intro h
    choose p hp using fun s => (exists_potential_iff_cycles _ (hσ _)).2 (h s)
    refine ⟨fun x s => -p s (.inl x), fun s y => p s (.inr y), fun x s y hG => ?_⟩
    have := hp s (.inl x) (.inr y) hG
    simp only [alternating] at this
    rw [this]; ring

theorem overlap_determines_all_iff_acyclic (G : Set (X × S × Y)) :
    (∀ Q, OverlapDetermines G Q) ↔ ∀ s, (allowedPairs G s).IsAcyclic := by
  classical
  constructor
  · intro h s v c hc
    -- the question "is it this one edge of the cycle?" has alternating sum `±1`
    cases c with
    | nil => exact hc.not_nil Walk.Nil.nil
    | @cons _ w _ e p =>
      obtain ⟨hp, he⟩ := (Walk.cons_isCycle_iff p e).1 hc
      have key : ∀ (x : X) (y : Y), s(v, w) = s(Sum.inl x, Sum.inr y) → False := by
        intro x y hxy
        have h0 := (overlap_determines_iff_cycles G fun x' _ y' => decide (x' = x ∧ y' = y)).1
          (h _) s v _ hc
        have hpz : walkSum (alternating fun x' y' =>
            if decide (x' = x ∧ y' = y) = true then (1 : ℚ) else 0) p = 0 := by
          refine List.sum_eq_zero fun q hq => ?_
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
          have hne : s(d.fst, d.snd) ≠ s(Sum.inl x, Sum.inr y) := fun e' =>
            he (hxy ▸ e' ▸ List.mem_map.2 ⟨d, hd, rfl⟩)
          rcases hd1 : d.fst with a | a <;> rcases hd2 : d.snd with b | b <;>
            rw [hd1, hd2] at hne <;> simp [alternating] <;> rintro rfl rfl
          · exact hne rfl
          · exact hne Sym2.eq_swap
        rw [walkSum_cons, hpz, add_zero] at h0
        rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [alternating] at h0
      rcases v with x | y <;> rcases w with x' | y'
      · exact e.elim
      · exact key _ _ rfl
      · exact key _ _ Sym2.eq_swap
      · exact e.elim
  · intro h Q
    exact (overlap_determines_iff_cycles G Q).2 fun s v c hc => absurd hc (h s c)

omit [Fintype S] in
theorem eq_of_condIndep (μ ν : X → S → Y → ℚ) (hμ : ∀ x s y, 0 ≤ μ x s y)
    (hν : ∀ x s y, 0 ≤ ν x s y)
    (hiμ : ∀ x s y, μ x s y * ∑ x', xsMarg μ x' s = xsMarg μ x s * syMarg μ s y)
    (hiν : ∀ x s y, ν x s y * ∑ x', xsMarg ν x' s = xsMarg ν x s * syMarg ν s y)
    (hxs : xsMarg μ = xsMarg ν) (hsy : syMarg μ = syMarg ν) : μ = ν := by
  funext x s y
  have hz : ∀ w : X → S → Y → ℚ, (∀ x s y, 0 ≤ w x s y) → ∑ x', xsMarg w x' s = 0 → w x s y = 0 := by
    intro w hw h
    have h1 := (sum_eq_zero_iff_of_nonneg fun x' _ => sum_nonneg fun y _ => hw x' s y).1 h x (mem_univ x)
    exact (sum_eq_zero_iff_of_nonneg fun y _ => hw x s y).1 h1 y (mem_univ y)
  by_cases h : ∑ x', xsMarg μ x' s = 0
  · rw [hz μ hμ h, hz ν hν (hxs ▸ h)]
  · exact mul_right_cancel₀ h (by rw [hiμ, hxs, hiν, hsy])

end Cascade.Records.Determination.OverlapCycles
