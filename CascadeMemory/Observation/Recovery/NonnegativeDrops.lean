import CascadeMemory.Form.Graph.Certificates.CutsAndBundles
import CascadeMemory.Observation.Recovery.ConstrainedReadings

/-!
# Linear questions about nonnegative drops

On a finite oriented graph, cycles included, let every drop be nonnegative and the potential be read on `S`, with some
potential meeting both.  The drop on an edge is forced iff a directed path leads back from its head to its tail, or
both its ends lie on directed paths between nodes of `S` with equal readings (`nonneg_forced_iff`).

Every admissible value at `v` lies between `L v`, the greatest reading at a node of `S` leading to `v`, and `U v`, the
least reading at a node of `S` to which `v` leads, with infinite bounds where there is no such node.  A linear question
is determined at the reading iff its divergence sums to zero over every strongly connected component with `L < U`
(`nonneg_iff_div`, where `L v < U v` is written out as an inequality between each two such readings).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.PotentialReadings

variable {V E : Type*}

/-- A directed path, possibly of length zero, leads from the first node to the second: the reachability of
`CutsAndBundles` along the edges `(tail e, head e)` (`leads_iff_reach`). -/
def Leads (head tail : E → V) : V → V → Prop :=
  Relation.ReflTransGen fun u w => ∃ e, tail e = u ∧ head e = w

theorem leads_iff_reach {head tail : E → V} {u v : V} : Leads head tail u v ↔
    Form.Graph.Certificates.CutsAndBundles.Reach (Set.range fun e => (tail e, head e)) u v := by
  simp [Leads, Form.Graph.Certificates.CutsAndBundles.Reach]

/-- `v` lies on a directed path between nodes of `S` with equal readings.  A node of `S` does. -/
def Between (head tail : E → V) (S : Set V) (r : V → ℝ) (v : V) : Prop :=
  ∃ s ∈ S, ∃ t ∈ S, Leads head tail s v ∧ Leads head tail v t ∧ r s = r t

theorem Leads.le {head tail : E → V} {S : Set V} {r φ : V → ℝ}
    (hφ : φ ∈ compatible head tail S r fun _ => Set.Ici 0) {u v : V} (h : Leads head tail u v) : φ u ≤ φ v := by
  induction h with
  | refl => rfl
  | tail _ he ih => obtain ⟨e, rfl, rfl⟩ := he; exact ih.trans (sub_nonneg.1 (hφ.2 e))

theorem Between.eq {head tail : E → V} {S : Set V} {r φ ψ : V → ℝ}
    (hφ : φ ∈ compatible head tail S r fun _ => Set.Ici 0) (hψ : ψ ∈ compatible head tail S r fun _ => Set.Ici 0)
    {v : V} (h : Between head tail S r v) : φ v = ψ v := by
  obtain ⟨s, hs, t, ht, h1, h2, e⟩ := h
  have := h1.le hφ; have := h2.le hφ; have := h1.le hψ; have := h2.le hψ
  rw [hφ.1 s hs] at *; rw [hφ.1 t ht] at *; rw [hψ.1 s hs] at *; rw [hψ.1 t ht] at *
  linarith

theorem exists_raise [Finite V] {head tail : E → V} {S : Set V} {r φ : V → ℝ}
    (hφ : φ ∈ compatible head tail S r fun _ => Set.Ici 0) {w : V} (hw : ∀ t ∈ S, Leads head tail w t → r t ≠ φ w)
    {M : ℝ} (hM : φ w < M) :
    ∃ m, φ w < m ∧ m ≤ M ∧ ∃ ψ ∈ compatible head tail S r fun _ => Set.Ici 0,
      (∀ v, Leads head tail w v → ψ v = max (φ v) m) ∧ ∀ v, ¬ Leads head tail w v → ψ v = φ v := by
  classical
  have near : ∀ᶠ m in nhdsWithin (φ w) (Set.Ioi (φ w)), ∀ t, t ∈ S → Leads head tail w t → m ≤ r t :=
    Filter.eventually_all.2 fun t => by
      by_cases h : t ∈ S ∧ Leads head tail w t
      · have := lt_of_le_of_ne (hφ.1 t h.1 ▸ h.2.le hφ) (hw t h.1 h.2).symm
        exact ((eventually_le_nhds this).filter_mono nhdsWithin_le_nhds).mono fun m hm _ _ => hm
      · exact .of_forall fun m h1 h2 => (h ⟨h1, h2⟩).elim
  obtain ⟨m, ⟨hm, hmM⟩, h0⟩ :=
    ((near.and ((eventually_le_nhds hM).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  refine ⟨m, h0, hmM, fun v => if Leads head tail w v then max (φ v) m else φ v, ⟨fun v hv => ?_, fun e => ?_⟩,
    fun v hv => if_pos hv, fun v hv => if_neg hv⟩
  · dsimp only
    split_ifs with h
    · rw [hφ.1 v hv, max_eq_left (hm v hv h)]
    · exact hφ.1 v hv
  · have he : φ (tail e) ≤ φ (head e) := sub_nonneg.1 (hφ.2 e)
    refine Set.mem_Ici.2 (sub_nonneg.2 ?_)
    by_cases h : Leads head tail w (tail e)
    · have h' : Leads head tail w (head e) := h.tail ⟨e, rfl, rfl⟩
      simpa only [if_pos h, if_pos h'] using max_le_max_right m he
    · simp only [if_neg h]
      split_ifs
      exacts [he.trans (le_max_left ..), he]

theorem leads_swap {head tail : E → V} {u v : V} : Leads tail head u v ↔ Leads head tail v u := by
  unfold Leads
  rw [← Relation.reflTransGen_swap]
  simp only [and_comm]

theorem neg_mem_compatible {head tail : E → V} {S : Set V} {r φ : V → ℝ} :
    -φ ∈ compatible tail head S (-r) (fun _ => Set.Ici 0) ↔ φ ∈ compatible head tail S r fun _ => Set.Ici 0 := by
  simp [compatible]

theorem readings_of_forced [Finite V] {head tail : E → V} {S : Set V} {r φ : V → ℝ}
    (hφ : φ ∈ compatible head tail S r fun _ => Set.Ici 0) {e : E} (hn : ¬ Leads head tail (head e) (tail e))
    (h : ∀ φ ∈ compatible head tail S r fun _ => Set.Ici 0, ∀ ψ ∈ compatible head tail S r fun _ => Set.Ici 0,
      φ (head e) - φ (tail e) = ψ (head e) - ψ (tail e)) :
    (∃ t ∈ S, Leads head tail (head e) t ∧ r t = φ (head e)) ∧
      (φ (tail e) < φ (head e) → ∃ t ∈ S, Leads head tail (tail e) t ∧ r t = φ (tail e)) := by
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨m, hm, -, ψ, hψ, h1, h2⟩ := exists_raise hφ hc (lt_add_one _)
    have := h φ hφ ψ hψ
    rw [h1 _ .refl, h2 _ hn, max_eq_right hm.le] at this
    linarith
  · intro hlt
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hM, ψ, hψ, h1, -⟩ := exists_raise hφ hc hlt
    have := h φ hφ ψ hψ
    rw [h1 _ .refl, h1 _ (.single ⟨e, rfl, rfl⟩), max_eq_right hm.le, max_eq_left hM] at this
    linarith

theorem nonneg_forced_iff [Finite V] {head tail : E → V} {S : Set V} {r : V → ℝ}
    (hne : (compatible head tail S r fun _ => Set.Ici 0).Nonempty) (e : E) :
    let A := compatible head tail S r fun _ => Set.Ici 0
    (∀ φ ∈ A, ∀ ψ ∈ A, φ (head e) - φ (tail e) = ψ (head e) - ψ (tail e)) ↔
      Leads head tail (head e) (tail e) ∨ Between head tail S r (tail e) ∧ Between head tail S r (head e) := by
  intro A
  have step : Leads head tail (tail e) (head e) := .single ⟨e, rfl, rfl⟩
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun hn => ?_
    obtain ⟨φ, hφ⟩ := hne
    obtain ⟨⟨t, ht, hbt, et⟩, h1⟩ := readings_of_forced hφ hn h
    obtain ⟨⟨s, hs, hsa, es⟩, h2⟩ := readings_of_forced (head := tail) (tail := head) (neg_mem_compatible.2 hφ)
      (e := e) (mt leads_swap.1 hn) fun φ' hφ' ψ' hψ' => by
        have := h (-φ') (neg_mem_compatible.1 (by simpa using hφ')) (-ψ') (neg_mem_compatible.1 (by simpa using hψ'))
        simp only [Pi.neg_apply] at this
        linarith
    simp only [Pi.neg_apply, neg_inj, neg_lt_neg_iff, leads_swap] at hsa es h2
    rcases (step.le hφ).eq_or_lt with he | hlt
    · have er : r s = r t := by rw [es, et, he]
      exact ⟨⟨s, hs, t, ht, hsa, step.trans hbt, er⟩, ⟨s, hs, t, ht, hsa.trans step, hbt, er⟩⟩
    · obtain ⟨t', ht', h3, e3⟩ := h1 hlt
      obtain ⟨s', hs', h4, e4⟩ := h2 hlt
      exact ⟨⟨s, hs, t', ht', hsa, h3, es.trans e3.symm⟩, ⟨s', hs', t, ht, h4, hbt, e4.trans et.symm⟩⟩
  · rintro (h | ⟨h1, h2⟩) φ hφ ψ hψ
    · rw [(h.le hφ).antisymm (step.le hφ), (h.le hψ).antisymm (step.le hψ), sub_self, sub_self]
    · rw [h1.eq hφ hψ, h2.eq hφ hψ]

open Classical in
theorem nonneg_iff_div [Fintype V] [Fintype E] (head tail : E → V) (c : E → ℝ) (S : Set V) (r : V → ℝ)
    (hne : (compatible head tail S r fun _ => Set.Ici 0).Nonempty) :
    let A := compatible head tail S r fun _ => Set.Ici 0
    (∀ φ ∈ A, ∀ ψ ∈ A, val head tail c φ = val head tail c ψ) ↔
      ∀ v, (∀ s ∈ S, ∀ t ∈ S, Leads head tail s v → Leads head tail v t → r s < r t) →
        ∑ w with Leads head tail v w ∧ Leads head tail w v, div head tail c w = 0 := by
  intro A
  constructor
  · intro h v hv
    refine (constrained_iff_div head tail c S r (fun _ => convex_Ici 0) hne).1 h _ (fun w hw hS => ?_) fun e he => ?_
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hw).2
      exact (hv w hS w hS h2 h1).false
    · have free : ∀ w, Between head tail S r w → ¬ (Leads head tail v w ∧ Leads head tail w v) :=
        fun w ⟨s, hs, t, ht, h1, h2, er⟩ ⟨h3, h4⟩ => (hv s hs t ht (h1.trans h4) (h3.trans h2)).ne er
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (nonneg_forced_iff hne e).1 he with hc | ⟨h1, h2⟩
      · have step : Leads head tail (tail e) (head e) := .single ⟨e, rfl, rfl⟩
        exact ⟨fun h => ⟨h.1.trans hc, step.trans h.2⟩, fun h => ⟨h.1.trans step, hc.trans h.2⟩⟩
      · exact iff_of_false (free _ h2) (free _ h1)
  · intro h φ hφ ψ hψ
    let K := fun v => Finset.univ.filter fun w => Leads head tail v w ∧ Leads head tail w v
    rw [← sub_eq_zero, val_sub, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image K) (g := K)
      fun v hv => Finset.mem_image_of_mem _ hv]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hk
    have hK : (Finset.univ.filter fun w => K w = K v) = K v := by
      ext w
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff]
      exact ⟨fun h => (h w).1 ⟨.refl, .refl⟩, fun h u =>
        ⟨fun h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩, fun h' => ⟨h.2.trans h'.1, h'.2.trans h.1⟩⟩⟩
    rw [hK, Finset.sum_congr rfl fun w hw => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hw).2
      rw [(h2.le hφ).antisymm (h1.le hφ), (h2.le hψ).antisymm (h1.le hψ)], ← Finset.sum_mul]
    by_cases hb : Between head tail S r v
    · rw [hb.eq hφ hψ, sub_self, mul_zero]
    · rw [h v fun s hs t ht h1 h2 => lt_of_le_of_ne ?_ fun er => hb ⟨s, hs, t, ht, h1, h2, er⟩, zero_mul]
      rw [← hφ.1 s hs, ← hφ.1 t ht]
      exact Leads.le hφ (h1.trans h2)

end Cascade.Observation.Recovery.PotentialReadings
