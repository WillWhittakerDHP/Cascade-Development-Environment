import CascadeMemory.Matching.Transportation
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Which demands a set of connections can carry

Sources `a` are connected to the carriers `N a`, and carrier `b` holds `cap b`.  A demand `w` is routable when it can be
divided among the carriers within the capacities (`Routable`); `transport_iff_hall` gives the criterion.

* A demand is routable iff its units, taken as separate things, can each be put at a carrier of their source with no
  carrier over capacity (`routable_iff_units`).
* The excess of a set of sources over everything connected to it is supermodular (`excess_supermodular`), so the sets
  of greatest excess are closed under union and intersection (`worst_sets_closed`).
* Two networks on the same sources carry the same demands iff every set of sources reaches the same total capacity in
  both (`same_demands_iff`), iff for every nonempty set `S` of sources the carriers connected to exactly `S` have the
  same total capacity, the weight of `S` (`same_demands_iff_same_weights`).  With positive capacities the same sets of
  sources then occur as profiles of carriers (`profiles_of_same_demands`); the converse fails
  (`Examples.same_profiles_not_same_demands`).
* They carry the same demands among those that leave some source idle iff the totals agree on every proper set of
  sources (`same_idle_demands_iff`), iff the weights of each `S` differ by one integer `Δ` with the sign
  `(-1) ^ (#S + 1)` (`same_idle_demands_iff_weights`).  This happens with `Δ ≠ 0` for every nonempty finite set of
  sources (`exists_same_idle_demands`), so no bound on the number of sources in use tests equality.  With
  `n` sources it takes at least `2 ^ (n - 1)` carriers in one network and at least `2 ^ (n - 1) - 1` in the other
  (`carriers_of_same_idle_demands`).
* Two networks can have different profiles of carriers that agree when restricted to any proper set of sources, while a
  demand of any single source tells the networks apart (`single_demand_beyond_restrictions`).
* No fixed division of each source's demand serves every routable demand (`Examples.no_fixed_split`).
-/

set_option autoImplicit false

namespace Cascade.Matching.Transportation

open Finset

section Network

variable {A B : Type*} [DecidableEq B]

/-- The demand `w` can be laid on the carriers, each source using only its own connections `N a`, within `cap`. -/
def Routable (N : A → Finset B) (cap : B → ℕ) (w : A → ℕ) : Prop :=
  ∃ x : A → B → ℕ, (∀ a, ∑ b ∈ N a, x a b = w a) ∧ ∀ (s : Finset A) (b : B), ∑ a ∈ s with b ∈ N a, x a b ≤ cap b

private theorem routable_iff (N : A → Finset B) (cap : B → ℕ) (w : A → ℕ) :
    Routable N cap w ↔ ∀ s : Finset A, ∑ a ∈ s, w a ≤ ∑ b ∈ s.biUnion N, cap b :=
  transport_iff_hall N w cap

/-- By how much the sources `s` ask more than everything connected to them can hold. -/
def excess (N : A → Finset B) (cap : B → ℕ) (w : A → ℕ) (s : Finset A) : ℤ :=
  (∑ a ∈ s, w a : ℕ) - (∑ b ∈ s.biUnion N, cap b : ℕ)

theorem excess_supermodular [DecidableEq A] (N : A → Finset B) (cap : B → ℕ) (w : A → ℕ) (s t : Finset A) :
    excess N cap w s + excess N cap w t ≤ excess N cap w (s ∪ t) + excess N cap w (s ∩ t) := by
  have hw := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
  have hc := Finset.sum_union_inter (s₁ := s.biUnion N) (s₂ := t.biUnion N) (f := cap)
  have hu : (s ∪ t).biUnion N = s.biUnion N ∪ t.biUnion N := by
    ext b; simp [or_and_right, exists_or]
  have hi : ∑ b ∈ (s ∩ t).biUnion N, cap b ≤ ∑ b ∈ s.biUnion N ∩ t.biUnion N, cap b :=
    Finset.sum_le_sum_of_subset <| Finset.subset_inter
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_left)
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right)
  simp only [excess, hu]
  omega

theorem worst_sets_closed [DecidableEq A] (N : A → Finset B) (cap : B → ℕ) (w : A → ℕ) {s t : Finset A}
    (hs : ∀ u, excess N cap w u ≤ excess N cap w s) (ht : ∀ u, excess N cap w u ≤ excess N cap w t) :
    (∀ u, excess N cap w u ≤ excess N cap w (s ∪ t)) ∧ ∀ u, excess N cap w u ≤ excess N cap w (s ∩ t) := by
  have := excess_supermodular N cap w s t
  have := hs (s ∪ t)
  have := hs (s ∩ t)
  have := hs t
  have := ht s
  exact ⟨fun u => le_trans (hs u) (by omega), fun u => le_trans (hs u) (by omega)⟩

theorem exists_filling (N : A → Finset B) (cap : B → ℕ) (s : Finset A) :
    ∃ w, Routable N cap w ∧ ∑ a ∈ s, w a = ∑ b ∈ s.biUnion N, cap b := by
  classical
  have key : ∀ b ∈ s.biUnion N, ∃ a ∈ s, b ∈ N a := fun b hb => Finset.mem_biUnion.1 hb
  let x : A → B → ℕ := fun a b => if h : b ∈ s.biUnion N then (if (key b h).choose = a then cap b else 0) else 0
  refine ⟨fun a => ∑ b ∈ N a, x a b, ⟨x, fun _ => rfl, fun t b => ?_⟩, ?_⟩
  · by_cases h : b ∈ s.biUnion N
    · simp only [x, dite_eq_left h, Finset.sum_ite_eq]
      split <;> omega
    · have h0 : ∀ a, x a b = 0 := fun a => dite_eq_right h
      simp [h0]
  · calc ∑ a ∈ s, ∑ b ∈ N a, x a b = ∑ a ∈ s, ∑ b ∈ s.biUnion N, if b ∈ N a then x a b else 0 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h => ⟨⟨a, ha, h⟩, h⟩, fun h => h.2⟩
      _ = ∑ b ∈ s.biUnion N, ∑ a ∈ s, if b ∈ N a then x a b else 0 := Finset.sum_comm
      _ = ∑ b ∈ s.biUnion N, cap b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hc := (key b hb).choose_spec
          rw [Finset.sum_eq_single (key b hb).choose]
          · simp only [x, dite_eq_left hb, ite_eq_left hc.2, ite_true]
          · intro a _ ha
            simp only [x, dite_eq_left hb, ite_eq_right (Ne.symm ha), ite_self]
          · exact fun h => absurd hc.1 h

theorem same_demands_iff {B' : Type*} [DecidableEq B'] (N : A → Finset B) (cap : B → ℕ)
    (N' : A → Finset B') (cap' : B' → ℕ) :
    (∀ w, Routable N cap w ↔ Routable N' cap' w) ↔
      ∀ s : Finset A, ∑ b ∈ s.biUnion N, cap b = ∑ b ∈ s.biUnion N', cap' b := by
  constructor
  · intro h s
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw, e⟩ := exists_filling N cap s
      exact e ▸ (routable_iff _ _ _).1 ((h w).1 hw) s
    · obtain ⟨w, hw, e⟩ := exists_filling N' cap' s
      exact e ▸ (routable_iff _ _ _).1 ((h w).2 hw) s
  · intro h w
    simp only [routable_iff, h]

end Network

section Wiring

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] [Fintype B] in
theorem routable_iff_units (N : A → Finset B) (cap : B → ℕ) (w : A → ℕ) :
    Routable N cap w ↔ ∃ σ : (Σ a, Fin (w a)) → B, (∀ u, σ u ∈ N u.1) ∧ ∀ b, #{u | σ u = b} ≤ cap b := by
  constructor
  · rintro ⟨x, h1, h2⟩
    have e : ∀ a, Fin (w a) ≃ Σ b : N a, Fin (x a b) := fun a =>
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_sigma, ← h1 a, ← Finset.sum_coe_sort (N a) (x a)]
        simp)
    refine ⟨fun u => ((e u.1 u.2).1 : B), fun u => (e u.1 u.2).1.2, fun b => ?_⟩
    refine le_trans ?_ (h2 Finset.univ b)
    calc #{u : Σ a, Fin (w a) | ((e u.1 u.2).1 : B) = b}
        ≤ #((Finset.univ.filter fun a => b ∈ N a).sigma fun a => Finset.range (x a b)) := by
          refine Finset.card_le_card_of_injOn (fun u => ⟨u.1, ((e u.1 u.2).2 : ℕ)⟩) ?_ ?_
          · rintro ⟨a, i⟩ hu
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
            simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
            exact ⟨hu ▸ (e a i).1.2, hu ▸ (e a i).2.isLt⟩
          · rintro ⟨a, i⟩ hu ⟨a', j⟩ hv h
            simp only [Sigma.mk.injEq] at h
            obtain ⟨rfl, h⟩ := h
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
            have h1' : (e a i).1 = (e a j).1 := Subtype.ext (hu.trans hv.symm)
            have : e a i = e a j :=
              Sigma.ext h1' ((Fin.heq_ext_iff (by rw [h1'])).2 (eq_of_heq h))
            rw [(e a).injective this]
      _ = ∑ a with b ∈ N a, x a b := by simp [Finset.card_sigma]
  · rintro ⟨σ, hN, hc⟩
    refine ⟨fun a b => #{i : Fin (w a) | σ ⟨a, i⟩ = b}, fun a => ?_, fun s b => ?_⟩
    · rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => hN ⟨a, i⟩)]
      simp
    · refine le_trans ?_ (hc b)
      rw [← Finset.card_sigma]
      refine Finset.card_le_card fun u hu => ?_
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2

/-- The profile of carrier `b`: the set of sources connected to it. -/
def prof (N : A → Finset B) (b : B) : Finset A := Finset.univ.filter fun a => b ∈ N a

/-- The total capacity of the carriers with profile `S`. -/
def weight (N : A → Finset B) (cap : B → ℕ) (S : Finset A) : ℕ := ∑ b with prof N b = S, cap b

theorem cap_union (N : A → Finset B) (cap : B → ℕ) (s : Finset A) :
    ∑ b ∈ s.biUnion N, cap b = ∑ S with ¬Disjoint S s, weight N cap S := by
  unfold weight
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
  simp [prof, Finset.not_disjoint_iff, and_comm]

theorem meets_inversion {M : Type*} [AddCommGroup M] (δ : Finset A → M)
    (h : ∀ s : Finset A, ∑ S with ¬Disjoint S s, δ S = 0) :
    ∀ S : Finset A, S.Nonempty → δ S = 0 := by
  have sub : ∀ U : Finset A, ∑ S ∈ U.powerset.erase ∅, δ S = 0 := by
    intro U
    have e : (Finset.univ.filter fun S : Finset A => ¬Disjoint S Finset.univ) =
        U.powerset.erase ∅ ∪ Finset.univ.filter fun S => ¬Disjoint S Uᶜ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase,
        Finset.mem_powerset, Finset.not_disjoint_iff_nonempty_inter, Finset.inter_univ,
        ← Finset.sdiff_eq_inter_compl, Finset.sdiff_nonempty, Finset.nonempty_iff_ne_empty (s := S)]
      constructor
      · intro hS
        by_cases hU : S ⊆ U
        exacts [Or.inl ⟨hS, hU⟩, Or.inr hU]
      · rintro (⟨hS, _⟩ | hU)
        exacts [hS, fun h0 => hU (h0 ▸ Finset.empty_subset _)]
    have d : Disjoint (U.powerset.erase ∅) (Finset.univ.filter fun S => ¬Disjoint S Uᶜ) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      simp only [Finset.mem_erase, Finset.mem_powerset] at hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ← Finset.subset_compl_iff_disjoint_right, compl_compl] at hS'
      exact hS' hS.2
    have := h Finset.univ
    rw [e, Finset.sum_union d, h Uᶜ, add_zero] at this
    exact this
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    have hm : S ∈ S.powerset.erase ∅ := by simp [hS.ne_empty]
    have := sub S
    rw [← Finset.add_sum_erase _ _ hm, Finset.sum_eq_zero, add_zero] at this
    · exact this
    · intro T hT
      simp only [Finset.mem_erase, Finset.mem_powerset] at hT
      exact ih T ⟨hT.2.2, fun hs => hT.1 (hT.2.2.antisymm hs)⟩ (Finset.nonempty_iff_ne_empty.2 hT.2.1)

theorem same_demands_iff_same_weights {B' : Type*} [Fintype B'] [DecidableEq B'] (N : A → Finset B) (cap : B → ℕ)
    (N' : A → Finset B') (cap' : B' → ℕ) :
    (∀ w, Routable N cap w ↔ Routable N' cap' w) ↔
      ∀ S : Finset A, S.Nonempty → weight N cap S = weight N' cap' S := by
  rw [same_demands_iff]
  constructor
  · intro h S hS
    have := meets_inversion (fun S => (weight N cap S : ℤ) - weight N' cap' S) (fun s => by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← cap_union, ← cap_union, h s, sub_self]) S hS
    omega
  · intro h s
    rw [cap_union, cap_union]
    refine Finset.sum_congr rfl fun S hS => h S ?_
    obtain ⟨a, ha, _⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hS).2
    exact ⟨a, ha⟩

omit [DecidableEq B] [Fintype B] in
private theorem odd_even_count [Nonempty A] :
    #{S : Finset A | Odd #S} = 2 ^ (Fintype.card A - 1) ∧ #{S : Finset A | Even #S} = 2 ^ (Fintype.card A - 1) := by
  have h1 : #{S : Finset A | Even #S} + #{S : Finset A | ¬Even #S} = 2 ^ Fintype.card A := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset]
  have h2 : (∑ S : Finset A, (-1 : ℤ) ^ #S) = 0 := by
    rw [← Finset.powerset_univ, Finset.sum_powerset_neg_one_pow_card, ite_eq_right Finset.univ_nonempty.ne_empty]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset A => Even #S),
    Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun S hS => (Finset.mem_filter.1 hS).2.neg_one_pow),
    Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))
      (fun S hS => (Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hS).2).neg_one_pow)] at h2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h2
  simp only [Nat.not_even_iff_odd] at h1 h2
  have h3 : 2 ^ Fintype.card A = 2 * 2 ^ (Fintype.card A - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  omega

omit [Fintype A] [DecidableEq B] [Fintype B] in
private theorem idle_le {C C' : Type*} [DecidableEq C] [DecidableEq C'] (M : A → Finset C) (c : C → ℕ)
    (M' : A → Finset C') (c' : C' → ℕ) (s : Finset A) (a₀ : A) (ha₀ : a₀ ∉ s)
    (h : ∀ w, (∃ a, w a = 0) → Routable M c w → Routable M' c' w) :
    ∑ b ∈ s.biUnion M, c b ≤ ∑ b ∈ s.biUnion M', c' b := by
  obtain ⟨w, hw, e⟩ := exists_filling M c s
  have hr : Routable M c (fun a => if a ∈ s then w a else 0) := by
    rw [routable_iff] at hw ⊢
    intro t
    refine (Finset.sum_le_sum fun a _ => ?_).trans (hw t)
    split <;> omega
  have := (routable_iff _ _ _).1 (h _ ⟨a₀, ite_eq_right ha₀⟩ hr) s
  rw [Finset.sum_congr rfl (g := w) (fun a ha => ite_eq_left ha), e] at this
  exact this

omit [DecidableEq B] [Fintype B] in
private theorem card_of_weights {C : Type*} [Fintype C] [DecidableEq C] (M : A → Finset C) (c : C → ℕ)
    (F : Finset (Finset A)) (h : ∀ S ∈ F, 0 < weight M c S) : #F ≤ Fintype.card C := by
  have : F ⊆ Finset.univ.image (prof M) := fun S hS => by
    obtain ⟨b, hb, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h S hS).ne'
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, (Finset.mem_filter.1 hb).2⟩
  exact (Finset.card_le_card this).trans Finset.card_image_le

omit [DecidableEq B] [Fintype B] in
private theorem sums_of_idle {C C' : Type*} [DecidableEq C] [DecidableEq C'] (M : A → Finset C) (c : C → ℕ)
    (M' : A → Finset C') (c' : C' → ℕ) (h : ∀ s : Finset A, s ≠ univ →
      ∑ b ∈ s.biUnion M, c b ≤ ∑ b ∈ s.biUnion M', c' b) {w : A → ℕ} {a : A} (ha : w a = 0) (hr : Routable M c w) :
    Routable M' c' w := by
  rw [routable_iff] at hr ⊢
  intro s
  by_cases hs : s = univ
  · subst hs
    have e : univ.erase a ≠ univ := fun h => notMem_erase a univ (h.symm ▸ mem_univ a)
    rw [← sum_erase univ ha]
    exact (hr _).trans ((h _ e).trans
      (sum_le_sum_of_subset (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))))
  · exact (hr s).trans (h s hs)

omit [Fintype B] in
theorem same_idle_demands_iff {B' : Type*} [DecidableEq B'] (N : A → Finset B) (cap : B → ℕ) (N' : A → Finset B')
    (cap' : B' → ℕ) : (∀ w, (∃ a, w a = 0) → (Routable N cap w ↔ Routable N' cap' w)) ↔
      ∀ s : Finset A, s ≠ univ → ∑ b ∈ s.biUnion N, cap b = ∑ b ∈ s.biUnion N', cap' b := by
  refine ⟨fun h s hs => ?_, fun h w ⟨a, ha⟩ => ⟨sums_of_idle N cap N' cap' (fun s hs => (h s hs).le) ha,
    sums_of_idle N' cap' N cap (fun s hs => (h s hs).ge) ha⟩⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a, a ∉ s := by
    by_contra h
    exact hs (eq_univ_iff_forall.2 fun a => by_contra fun ha => h ⟨a, ha⟩)
  exact le_antisymm (idle_le N cap N' cap' s a₀ ha₀ fun w h' => (h w h').1)
    (idle_le N' cap' N cap s a₀ ha₀ fun w h' => (h w h').2)

theorem sum_sign_meets [Nonempty A] (s : Finset A) :
    ∑ S with ¬Disjoint S s, (-1 : ℤ) ^ (#S + 1) = if s = univ then 1 else 0 := by
  have e : (univ.filter fun S : Finset A => ¬Disjoint S s) = univ.powerset \ sᶜ.powerset := by
    ext S
    simp [subset_compl_iff_disjoint_right]
  rw [e, sum_sdiff_eq_sub (powerset_mono.2 (subset_univ _))]
  simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib, sum_powerset_neg_one_pow_card, compl_eq_empty_iff]
  by_cases hs : s = univ <;> simp [hs, univ_nonempty.ne_empty]

theorem same_idle_demands_iff_weights [Nonempty A] {B' : Type*} [Fintype B'] [DecidableEq B'] (N : A → Finset B)
    (cap : B → ℕ) (N' : A → Finset B') (cap' : B' → ℕ) :
    (∀ w, (∃ a, w a = 0) → (Routable N cap w ↔ Routable N' cap' w)) ↔
      ∃ Δ : ℤ, ∀ S : Finset A, S.Nonempty →
        (weight N cap S : ℤ) - weight N' cap' S = (-1) ^ (#S + 1) * Δ := by
  rw [same_idle_demands_iff]
  have total (s : Finset A) : ((∑ b ∈ s.biUnion N, cap b : ℕ) : ℤ) - (∑ b ∈ s.biUnion N', cap' b : ℕ) =
      ∑ S with ¬Disjoint S s, ((weight N cap S : ℤ) - weight N' cap' S) := by
    rw [cap_union, cap_union, sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]
  constructor
  · intro proper
    refine ⟨(∑ b ∈ univ.biUnion N, cap b : ℕ) - (∑ b ∈ univ.biUnion N', cap' b : ℕ), fun S hS => sub_eq_zero.1 ?_⟩
    refine meets_inversion (fun S => (weight N cap S : ℤ) - weight N' cap' S - (-1) ^ (#S + 1) *
      ((∑ b ∈ univ.biUnion N, cap b : ℕ) - (∑ b ∈ univ.biUnion N', cap' b : ℕ))) (fun s => ?_) S hS
    rw [sum_sub_distrib, ← sum_mul, sum_sign_meets, ← total]
    by_cases hs : s = univ
    · subst hs; simp
    · rw [ite_eq_right hs, proper s hs]; simp
  · rintro ⟨Δ, h⟩ s hs
    have := total s
    rw [sum_congr rfl fun S hS => h S (not_disjoint_iff.1 (mem_filter.1 hS).2 |>.imp fun _ h => h.1), ← sum_mul,
      sum_sign_meets, ite_eq_right hs, zero_mul] at this
    omega

theorem carriers_of_same_idle_demands [Nonempty A] {B' : Type*} [Fintype B'] [DecidableEq B'] (N : A → Finset B)
    (cap : B → ℕ) (N' : A → Finset B') (cap' : B' → ℕ)
    (idle : ∀ w, (∃ a, w a = 0) → (Routable N cap w ↔ Routable N' cap' w))
    (differ : ¬∀ w, Routable N cap w ↔ Routable N' cap' w) :
    (2 ^ (Fintype.card A - 1) ≤ Fintype.card B ∧ 2 ^ (Fintype.card A - 1) ≤ Fintype.card B' + 1) ∨
      (2 ^ (Fintype.card A - 1) ≤ Fintype.card B + 1 ∧ 2 ^ (Fintype.card A - 1) ≤ Fintype.card B') := by
  classical
  obtain ⟨Δ, key⟩ := (same_idle_demands_iff_weights N cap N' cap').1 idle
  have hne : Δ ≠ 0 := by
    rintro rfl
    refine differ ((same_demands_iff_same_weights _ _ _ _).2 fun S hS => ?_)
    have := key S hS
    omega
  have count := odd_even_count (A := A)
  have odd_ne : ∀ S : Finset A, Odd #S → S.Nonempty := fun S h => card_pos.1 h.pos
  have evens : 2 ^ (Fintype.card A - 1) ≤ #(({S : Finset A | Even #S} : Finset _).erase ∅) + 1 := by
    rw [← count.2]
    have := pred_card_le_card_erase (a := (∅ : Finset A)) (s := {S : Finset A | Even #S})
    omega
  have pos (S : Finset A) (h : Odd #S) : (weight N cap S : ℤ) - weight N' cap' S = Δ := by
    rw [key S (odd_ne S h), h.add_one.neg_one_pow, one_mul]
  have neg (S : Finset A) (hS : S ∈ ({S : Finset A | Even #S} : Finset _).erase ∅) :
      (weight N cap S : ℤ) - weight N' cap' S = -Δ := by
    obtain ⟨h0, h⟩ := mem_erase.1 hS
    rw [key S (nonempty_iff_ne_empty.2 h0), (mem_filter.1 h).2.add_one.neg_one_pow, neg_one_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have o := card_of_weights N' cap' {S : Finset A | Odd #S} fun S hS => by
      have := pos S (mem_filter.1 hS).2; omega
    have e := card_of_weights N cap _ fun S hS => by have := neg S hS; omega
    omega
  · have o := card_of_weights N cap {S : Finset A | Odd #S} fun S hS => by
      have := pos S (mem_filter.1 hS).2; omega
    have e := card_of_weights N' cap' _ fun S hS => by have := neg S hS; omega
    omega

theorem exists_same_idle_demands (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] :
    ∃ (N : A → Finset (Finset A)) (cap cap' : Finset A → ℕ),
      (∀ w, (∃ a, w a = 0) → (Routable N cap w ↔ Routable N cap' w)) ∧
      ¬∀ w, Routable N cap w ↔ Routable N cap' w := by
  let N : A → Finset (Finset A) := fun a => univ.filter (a ∈ ·)
  have wt (c : Finset A → ℕ) (S : Finset A) : weight N c S = c S := by
    have : ∀ T, prof N T = T := fun T => by ext a; simp [prof, N]
    simp [weight, this, filter_eq']
  refine ⟨N, fun T => if Odd #T then 1 else 0, fun T => if Odd #T then 0 else 1,
    (same_idle_demands_iff_weights _ _ _ _).2 ⟨1, fun S _ => ?_⟩, fun h => ?_⟩
  · rw [wt, wt]
    by_cases h : Odd #S
    · simp [h, h.add_one.neg_one_pow]
    · simp [h, (Nat.not_odd_iff_even.1 h).add_one.neg_one_pow]
  · obtain ⟨a⟩ := ‹Nonempty A›
    have := (same_demands_iff_same_weights _ _ _ _).1 h {a} (singleton_nonempty a)
    rw [wt, wt] at this
    simp at this

theorem profiles_of_same_demands {B' : Type*} [Fintype B'] [DecidableEq B'] (N : A → Finset B) (cap : B → ℕ)
    (N' : A → Finset B') (cap' : B' → ℕ) (hc : ∀ b, 0 < cap b) (hc' : ∀ b, 0 < cap' b)
    (h : ∀ w, Routable N cap w ↔ Routable N' cap' w) {S : Finset A} (hS : S.Nonempty) :
    (∃ b, prof N b = S) ↔ ∃ b, prof N' b = S := by
  have pos {C : Type _} [Fintype C] [DecidableEq C] (M : A → Finset C) (c : C → ℕ) (hc : ∀ b, 0 < c b) :
      0 < weight M c S ↔ ∃ b, prof M b = S := by
    simp [weight, sum_pos_iff, hc]
  rw [← pos N cap hc, (same_demands_iff_same_weights N cap N' cap').1 h S hS]
  simp [weight, sum_pos_iff, hc']

omit [Fintype B] [DecidableEq B] in
theorem single_demand_beyond_restrictions [Nontrivial A] :
    ∃ (N : A → Finset A) (N' : A → Finset (Option A)),
      (∀ M : Finset A, M ≠ univ → (Set.range fun b => prof N b ∩ M) = Set.range fun b => prof N' b ∩ M) ∧
      Set.range (prof N) ≠ Set.range (prof N') ∧
      ∀ a, ¬(Routable N (fun _ => 1) (Pi.single a (Fintype.card A)) ↔
        Routable N' (fun _ => 1) (Pi.single a (Fintype.card A))) := by
  refine ⟨fun a => univ.erase a, fun a => univ.erase (some a), fun M hM => ?_, fun h => ?_, fun a h => ?_⟩
  · have some_eq (b : A) : prof (fun a => univ.erase (some a)) (some b) = prof (fun a => univ.erase a) b := by
      ext a; simp [prof]
    obtain ⟨c, hc⟩ : ∃ c, c ∉ M := by
      by_contra h
      exact hM (eq_univ_iff_forall.2 fun a => by_contra fun ha => h ⟨a, ha⟩)
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨b, rfl⟩
      exact ⟨some b, by simp only [some_eq]⟩
    · rintro _ ⟨_ | b, rfl⟩
      · refine ⟨c, ?_⟩
        ext a
        simp only [prof, mem_inter, mem_filter, mem_univ, true_and, mem_erase, and_true]
        exact and_congr_left fun ha => iff_of_true (fun e => hc (e ▸ ha)) (by simp)
      · exact ⟨b, by simp only [some_eq]⟩
  · obtain ⟨b, hb⟩ : univ ∈ Set.range (prof fun a : A => univ.erase a) := h ▸ ⟨none, by simp [prof]⟩
    have := hb ▸ mem_univ b
    simp [prof] at this
  · have h' : Routable (fun a => univ.erase (some a)) (fun _ => 1) (Pi.single a (Fintype.card A)) := by
      refine (routable_iff _ _ _).2 fun s => ?_
      rw [sum_pi_single']
      split
      case isTrue ha =>
        refine le_trans ?_ (sum_le_sum_of_subset (subset_biUnion_of_mem _ ha))
        simp [card_erase_of_mem]
      case isFalse => exact Nat.zero_le _
    have := (routable_iff _ _ _).1 (h.2 h') {a}
    have p : 0 < Fintype.card A := Fintype.card_pos
    simp [card_erase_of_mem] at this
    omega

end Wiring

namespace Examples

theorem same_profiles_not_same_demands :
    (Set.range (prof fun _ : Unit => (univ : Finset Unit)) = Set.range (prof fun _ : Unit => (univ : Finset Bool))) ∧
      ¬∀ w, Routable (fun _ : Unit => (univ : Finset Unit)) (fun _ => 1) w ↔
        Routable (fun _ : Unit => (univ : Finset Bool)) (fun _ => 1) w := by
  refine ⟨by simp [prof], fun h => ?_⟩
  have := (same_demands_iff _ _ _ _).1 h univ
  simp at this

theorem no_fixed_split (t : ℚ) : ∃ w : Bool → ℕ,
    Routable (fun a => if a then {true} else Finset.univ) (fun _ => 1) w ∧
    ¬ (t * w false ≤ 1 ∧ (1 - t) * w false + w true ≤ 1) := by
  by_cases ht : t = 1 / 2
  · refine ⟨fun _ => 1, ⟨fun a b => if a = b then 1 else 0, fun a => ?_, fun s b => ?_⟩, ?_⟩
    · cases a <;> simp
    · rw [Finset.sum_ite_eq']; split <;> simp
    · subst ht; norm_num
  · refine ⟨fun a => if a then 0 else 2, ⟨fun a _ => if a then 0 else 1, fun a => ?_, fun s b => ?_⟩, ?_⟩
    · cases a <;> simp
    · exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (by simp)
    · rintro ⟨h1, h2⟩
      norm_num at h1 h2
      exact ht (by linarith)

end Examples

end Cascade.Matching.Transportation
