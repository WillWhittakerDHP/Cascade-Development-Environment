import Cascade.Excursion
import CascadeMemory.Form.Graph.Certificates.CutsAndBundles
import CascadeMemory.Form.Graph.Certificates.TranslatedObservation

/-!
# The reliability of routes that use an uncertain part once

On each demand `ω` a part offers the passages `c ω` between ports, each of length one, the same throughout the demand.
A one-use question asks whether some offered passage `(x, y)` keeps `pre x + post y` within a budget, where `pre` and
`post` are the costs outside the part of reaching its entry and of leaving from its exit.  The probabilities of these
questions and the total mass fix the joint law of all distances from one source (`cost_weight_eq_of_oneUse`), hence the
probability of every route question with one source, bounded (`route_weight_eq_of_oneUse`) or not
(`reach_weight_eq_of_oneUse`), however often the route goes through the part.  They do not fix the joint law of the
passages, nor whether two sources are both served (`oneUse_not_two_sources`).

Distances are read through inequalities on single edges (`cost_eq_iff`): a function bounded by `n > 0`
and zero exactly at `s` is the distance from `s` capped at `n` iff no edge raises it by more than one and every
value strictly between `0` and `n` is reached by an edge from a smaller value.
-/

set_option autoImplicit false

namespace Cascade.Records.Determination.OneUse

open Finset
open Cascade.Excursion (Steps)
open Cascade.Form.Graph.Certificates.CutsAndBundles (Reach)
open Cascade.Form.Graph.Certificates.TranslatedObservation (nreach_iff_steps nreach_succ_iff reflTransGen_iff_nreach)

open Classical in
/-- The weight of an event, on any finite type and for any proposition.  `Reliability.P` is the same for Boolean events
on `ι → Bool`, and `Reliability.mass` for Boolean events on a product of three types, in curried form. -/
noncomputable def weight {Ω : Type*} [Fintype Ω] (μ : Ω → ℚ) (E : Ω → Prop) : ℚ :=
  ∑ ω, if E ω then μ ω else 0

variable {V : Type}

/-- Some offered passage fits the budget `ℓ` with the outside costs `pre` and `post`. -/
def Within (c : Set (V × V)) (pre post : V → ℕ) (ℓ : ℕ) : Prop :=
  ∃ e ∈ c, pre e.1 + post e.2 ≤ ℓ

/-- The least number of steps along `F` from `s` to `v`, or `n` if that is not below `n`. -/
noncomputable def cost (F : Set (V × V)) (s : V) (n : ℕ) (v : V) : ℕ :=
  sInf {k | k = n ∨ Steps (fun x y => (x, y) ∈ F) k s v}

section Cost

variable {F : Set (V × V)} {s : V} {n : ℕ}

lemma cost_le_cap (v : V) : cost F s n v ≤ n := Nat.sInf_le (.inl rfl)

lemma cost_le_of_steps {k : ℕ} {v : V} (h : Steps (fun x y => (x, y) ∈ F) k s v) :
    cost F s n v ≤ k := Nat.sInf_le (.inr h)

lemma steps_cost {v : V} (h : cost F s n v < n) :
    Steps (fun x y => (x, y) ∈ F) (cost F s n v) s v := by
  have := Nat.sInf_mem (s := {k | k = n ∨ Steps (fun x y => (x, y) ∈ F) k s v}) ⟨n, .inl rfl⟩
  exact this.resolve_left h.ne

lemma cost_lt_iff {v : V} : cost F s n v < n ↔ ∃ k < n, Steps (fun x y => (x, y) ∈ F) k s v :=
  ⟨fun h => ⟨_, h, steps_cost h⟩, fun ⟨_, hk, h⟩ => (cost_le_of_steps h).trans_lt hk⟩

theorem cost_eq_iff (d : V → ℕ) (hn : 0 < n) :
    cost F s n = d ↔ ((∀ v, d v ≤ n) ∧ ∀ v, d v = 0 ↔ v = s) ∧ (∀ e ∈ F, d e.2 ≤ d e.1 + 1) ∧
      ∀ v, 0 < d v → d v < n → ∃ e ∈ F, e.2 = v ∧ d e.1 < d v := by
  constructor
  · rintro rfl
    refine ⟨⟨cost_le_cap, fun v => ⟨fun h => ?_, ?_⟩⟩, ?_, ?_⟩
    · have := steps_cost (h ▸ hn : cost F s n v < n)
      rw [h] at this; cases this; rfl
    · rintro rfl; exact Nat.le_zero.1 (cost_le_of_steps (.nil v))
    · rintro ⟨x, y⟩ he
      by_cases h : cost F s n x < n
      · exact cost_le_of_steps ((steps_cost h).append (.cons he (.nil y)))
      · exact (cost_le_cap y).trans (by dsimp only; omega)
    · intro v h0 hv
      obtain ⟨k, hk⟩ : ∃ k, cost F s n v = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
      obtain ⟨x, hx, hxv⟩ := nreach_succ_iff.1 (nreach_iff_steps.2 (hk ▸ steps_cost hv))
      exact ⟨(x, v), hxv, rfl, by have := cost_le_of_steps (n := n) (nreach_iff_steps.1 hx); dsimp only; omega⟩
  · rintro ⟨⟨hcap, hz⟩, hup, hdown⟩
    funext v
    apply le_antisymm
    · induction hk : d v using Nat.strong_induction_on generalizing v with
      | _ k ih =>
        subst hk
        rcases Nat.eq_zero_or_pos (d v) with h0 | h0
        · rw [(hz v).1 h0]; exact (cost_le_of_steps (.nil s)).trans (Nat.zero_le _)
        by_cases hv : d v < n
        · obtain ⟨⟨x, y⟩, he, rfl, hx⟩ := hdown v h0 hv
          have h1 := ih _ hx x rfl
          have := cost_le_of_steps (n := n)
            ((steps_cost (lt_of_le_of_lt h1 (hx.trans hv))).append (.cons he (.nil y)))
          dsimp only at *; omega
        · exact (cost_le_cap v).trans (not_lt.1 hv)
    · have key : ∀ {k : ℕ} {a : V}, Steps (fun x y => (x, y) ∈ F) k a v → d v ≤ d a + k := by
        intro k a w
        induction w with
        | nil => simp
        | cons e _ ih => have := hup _ e; dsimp only at this; omega
      by_cases h : cost F s n v < n
      · have := key (steps_cost h); rw [(hz s).2 rfl] at this; omega
      · exact (hcap v).trans (not_lt.1 h)

end Cost

variable [Fintype V] {Ω : Type*} [Fintype Ω]

private lemma prod_ind {α : Type*} (R : Finset α) (p : α → Prop) [∀ v, Decidable (p v)]
    [Decidable (∀ v ∈ R, p v)] :
    ∏ v ∈ R, (if p v then (1 : ℚ) else 0) = if ∀ v ∈ R, p v then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun v hv => if_pos (h v hv)
  · push Not at h
    obtain ⟨v, hv, h⟩ := h
    exact prod_eq_zero hv (if_neg h)

private lemma ind_mul (a b : Prop) [Decidable a] [Decidable b] [Decidable (a ∧ b)] :
    (if a then (1 : ℚ) else 0) * (if b then 1 else 0) = if a ∧ b then 1 else 0 := by
  by_cases a <;> by_cases b <;> simp [*]

private lemma ind_not (a : Prop) [Decidable a] [Decidable (¬ a)] :
    (1 : ℚ) - (if ¬ a then 1 else 0) = if a then 1 else 0 := by by_cases a <;> simp [*]

open Classical in
private lemma cost_indicator (E c : Set (V × V)) (s : V) (n : ℕ) (hn : 0 < n) (d : V → ℕ) :
    (if cost (E ∪ c) s n = d then (1 : ℚ) else 0) =
      (if ((∀ v, d v ≤ n) ∧ ∀ v, d v = 0 ↔ v = s) ∧ ∀ e ∈ E, d e.2 ≤ d e.1 + 1 then 1 else 0) *
        ∑ R ∈ (univ.filter fun v => (0 < d v ∧ d v < n) ∧ ¬ ∃ e ∈ E, e.2 = v ∧ d e.1 < d v).powerset,
          (-1) ^ #R * if ∀ v, d v ≤ n then
            (1 - if Within c d (fun y => n + 3 - (d y + if y ∈ R then 1 else 0)) (n + 1) then 1 else 0)
            else 0 := by
  set N := univ.filter fun v => (0 < d v ∧ d v < n) ∧ ¬ ∃ e ∈ E, e.2 = v ∧ d e.1 < d v
  by_cases hE : ((∀ v, d v ≤ n) ∧ ∀ v, d v = 0 ↔ v = s) ∧ ∀ e ∈ E, d e.2 ≤ d e.1 + 1
  swap
  · rw [if_neg hE, zero_mul, if_neg]
    rw [cost_eq_iff d hn]
    exact fun h => hE ⟨h.1, fun e he => h.2.1 e (.inl he)⟩
  have hcap := hE.1.1
  rw [if_pos hE, one_mul]
  have hterm : ∀ R ∈ N.powerset, ((-1 : ℚ) ^ #R * if ∀ v, d v ≤ n then
      (1 - if Within c d (fun y => n + 3 - (d y + if y ∈ R then 1 else 0)) (n + 1) then 1 else 0) else 0) =
      (if ∀ e ∈ c, d e.2 ≤ d e.1 + 1 then 1 else 0) *
        ∏ v ∈ R, -(if ∃ e ∈ c, e.2 = v ∧ d e.1 < d v then (0 : ℚ) else 1) := by
    intro R _
    have hb : ∏ v ∈ R, (if ∃ e ∈ c, e.2 = v ∧ d e.1 < d v then (0 : ℚ) else 1) =
        if ∀ v ∈ R, ¬ ∃ e ∈ c, e.2 = v ∧ d e.1 < d v then 1 else 0 := by
      rw [← prod_ind]
      exact prod_congr rfl fun v _ => by split_ifs <;> simp_all
    rw [if_pos hcap, prod_neg, hb, mul_left_comm]
    congr 1
    have hW : Within c d (fun y => n + 3 - (d y + if y ∈ R then 1 else 0)) (n + 1) ↔
        ¬ ((∀ e ∈ c, d e.2 ≤ d e.1 + 1) ∧ ∀ v ∈ R, ¬ ∃ e ∈ c, e.2 = v ∧ d e.1 < d v) := by
      constructor
      · rintro ⟨e, he, h⟩ ⟨h1, h2⟩
        have a := h1 e he
        have b := hcap e.2
        dsimp only at h
        split_ifs at h with hR
        · exact h2 _ hR ⟨e, he, rfl, by omega⟩
        · omega
      · intro h
        rw [not_and_or] at h
        push Not at h
        rcases h with ⟨e, he, h⟩ | ⟨v, hv, e, he, rfl, h⟩
        · exact ⟨e, he, by have := hcap e.2; dsimp only; split_ifs <;> omega⟩
        · exact ⟨e, he, by have := hcap e.2; dsimp only; rw [if_pos hv]; omega⟩
    rw [ind_mul, if_congr hW rfl rfl, ind_not]
  rw [sum_congr rfl hterm, ← mul_sum, ← prod_one_add]
  have hprod : ∏ v ∈ N, (1 + -(if ∃ e ∈ c, e.2 = v ∧ d e.1 < d v then (0 : ℚ) else 1)) =
      if ∀ v ∈ N, ∃ e ∈ c, e.2 = v ∧ d e.1 < d v then 1 else 0 := by
    rw [← prod_ind]
    exact prod_congr rfl fun v _ => by split_ifs <;> simp
  rw [hprod, ind_mul]
  refine if_congr ?_ rfl rfl
  rw [cost_eq_iff d hn]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨fun e he => h1 e (.inr he), fun v hv => ?_⟩
    obtain ⟨_, ⟨h0, h3⟩, h4⟩ := mem_filter.1 hv
    obtain ⟨e, he, h⟩ := h2 v h0 h3
    exact he.elim (fun he => absurd ⟨e, he, h⟩ h4) fun he => ⟨e, he, h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hE.1, fun e he => he.elim (hE.2 e) (h1 e), fun v h0 h3 => ?_⟩
    by_cases h4 : ∃ e ∈ E, e.2 = v ∧ d e.1 < d v
    · obtain ⟨e, he, h⟩ := h4; exact ⟨e, .inl he, h⟩
    · obtain ⟨e, he, h⟩ := h2 v (mem_filter.2 ⟨mem_univ v, ⟨h0, h3⟩, h4⟩)
      exact ⟨e, .inr he, h⟩

theorem cost_weight_eq_of_oneUse (c : Ω → Set (V × V)) (μ ν : Ω → ℚ)
    (hmass : ∑ ω, μ ω = ∑ ω, ν ω)
    (h : ∀ (pre post : V → ℕ) (ℓ : ℕ),
      weight μ (fun ω => Within (c ω) pre post ℓ) = weight ν (fun ω => Within (c ω) pre post ℓ))
    (E : Set (V × V)) (s : V) (n : ℕ) (q : (V → ℕ) → Prop) :
    weight μ (fun ω => q (cost (E ∪ c ω) s n)) = weight ν (fun ω => q (cost (E ∪ c ω) s n)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ ω, cost (E ∪ c ω) s 0 = 0 := fun ω => funext fun v => Nat.le_zero.1 (cost_le_cap v)
    simp only [h0, weight]
    split_ifs <;> simp [hmass]
  -- one value of the distance function at a time
  have hpt : ∀ d : V → ℕ, ∑ ω, μ ω * (if cost (E ∪ c ω) s n = d then (1 : ℚ) else 0) =
      ∑ ω, ν ω * (if cost (E ∪ c ω) s n = d then (1 : ℚ) else 0) := by
    intro d
    have hlin : ∀ w : Ω → ℚ, ∑ ω, w ω * (if cost (E ∪ c ω) s n = d then (1 : ℚ) else 0) =
        (if ((∀ v, d v ≤ n) ∧ ∀ v, d v = 0 ↔ v = s) ∧ ∀ e ∈ E, d e.2 ≤ d e.1 + 1 then 1 else 0) *
        ∑ R ∈ (univ.filter fun v => (0 < d v ∧ d v < n) ∧ ¬ ∃ e ∈ E, e.2 = v ∧ d e.1 < d v).powerset,
          (-1) ^ #R * if ∀ v, d v ≤ n then
            (∑ ω, w ω - weight w fun ω =>
              Within (c ω) d (fun y => n + 3 - (d y + if y ∈ R then 1 else 0)) (n + 1)) else 0 := by
      intro w
      simp only [cost_indicator E _ s n hn d, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun R _ => ?_
      by_cases hcap : ∀ v, d v ≤ n
      · simp only [if_pos hcap, weight, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
      · simp [if_neg hcap]
    rw [hlin, hlin]
    simp only [hmass, h]
  have hsum : ∀ w : Ω → ℚ, weight w (fun ω => q (cost (E ∪ c ω) s n)) =
      ∑ d ∈ univ.image (fun ω => cost (E ∪ c ω) s n), if q d then
        ∑ ω, w ω * (if cost (E ∪ c ω) s n = d then (1 : ℚ) else 0) else 0 := by
    intro w
    rw [weight, ← sum_fiberwise_of_maps_to (s := univ)
      (t := univ.image fun ω => cost (E ∪ c ω) s n) (g := fun ω => cost (E ∪ c ω) s n) (by simp)]
    refine sum_congr rfl fun d _ => ?_
    have hd : ∀ ω ∈ univ.filter (fun ω => cost (E ∪ c ω) s n = d),
        (if q (cost (E ∪ c ω) s n) then w ω else 0) = if q d then w ω else 0 := fun ω hω => by
      rw [(mem_filter.1 hω).2]
    rw [sum_congr rfl hd]
    simp only [mul_ite, mul_one, mul_zero]
    split_ifs <;> simp [sum_filter]
  rw [hsum, hsum]
  simp only [hpt]

theorem route_weight_eq_of_oneUse (c : Ω → Set (V × V)) (μ ν : Ω → ℚ)
    (hmass : ∑ ω, μ ω = ∑ ω, ν ω)
    (h : ∀ (pre post : V → ℕ) (ℓ : ℕ),
      weight μ (fun ω => Within (c ω) pre post ℓ) = weight ν (fun ω => Within (c ω) pre post ℓ))
    (E : Set (V × V)) (s t : V) (ℓ : ℕ) :
    weight μ (fun ω => ∃ k ≤ ℓ, Steps (fun x y => (x, y) ∈ E ∪ c ω) k s t) =
      weight ν (fun ω => ∃ k ≤ ℓ, Steps (fun x y => (x, y) ∈ E ∪ c ω) k s t) := by
  have := cost_weight_eq_of_oneUse c μ ν hmass h E s (ℓ + 1) fun d => d t < ℓ + 1
  simp only [cost_lt_iff] at this
  simpa only [Nat.lt_succ_iff] using this

theorem reach_weight_eq_of_oneUse (c : Ω → Set (V × V)) (μ ν : Ω → ℚ)
    (hmass : ∑ ω, μ ω = ∑ ω, ν ω)
    (h : ∀ (pre post : V → ℕ) (ℓ : ℕ),
      weight μ (fun ω => Within (c ω) pre post ℓ) = weight ν (fun ω => Within (c ω) pre post ℓ))
    (E : Set (V × V)) (s t : V) :
    weight μ (fun ω => Reach (E ∪ c ω) s t) = weight ν (fun ω => Reach (E ∪ c ω) s t) := by
  classical
  have hR (F : Set (V × V)) : Reach F s t ↔ ∃ k, Steps (fun x y => (x, y) ∈ F) k s t :=
    reflTransGen_iff_nreach.trans (exists_congr fun _ => nreach_iff_steps)
  -- finitely many demands have a common bound on the shortest routes
  have hb : ∀ ω, ∃ b, Reach (E ∪ c ω) s t → ∃ k ≤ b, Steps (fun x y => (x, y) ∈ E ∪ c ω) k s t := by
    intro ω
    by_cases hω : Reach (E ∪ c ω) s t
    · obtain ⟨k, w⟩ := (hR _).1 hω; exact ⟨k, fun _ => ⟨k, le_rfl, w⟩⟩
    · exact ⟨0, fun h => absurd h hω⟩
  choose b hb using hb
  have hiff : ∀ ω, Reach (E ∪ c ω) s t ↔
      ∃ k ≤ univ.sup b, Steps (fun x y => (x, y) ∈ E ∪ c ω) k s t := fun ω =>
    ⟨fun h => by
      obtain ⟨k, hk, w⟩ := hb ω h
      exact ⟨k, hk.trans (le_sup (mem_univ ω)), w⟩, fun ⟨k, _, w⟩ => (hR _).2 ⟨k, w⟩⟩
  simp only [hiff]
  exact route_weight_eq_of_oneUse c μ ν hmass h E s t _

/-- Entries `0`, `1` and exits `2`, `3`: the passages `0 → 3` and `1 → 2` are always offered, `0 → 2` and
`1 → 3` as `ω` says. -/
def crossed (ω : Bool × Bool) : Set (Fin 4 × Fin 4) :=
  {e | e = (0, 3) ∨ e = (1, 2) ∨ (e = (0, 2) ∧ ω.1 = true) ∨ (e = (1, 3) ∧ ω.2 = true)}

theorem oneUse_not_two_sources :
    (∀ (pre post : Fin 4 → ℕ) (ℓ : ℕ),
      weight (fun ω : Bool × Bool => if ω.1 = ω.2 then 1 / 2 else 0)
          (fun ω => Within (crossed ω) pre post ℓ) =
        weight (fun ω : Bool × Bool => if ω.1 = ω.2 then 0 else 1 / 2)
          (fun ω => Within (crossed ω) pre post ℓ)) ∧
      weight (fun ω : Bool × Bool => if ω.1 = ω.2 then 1 / 2 else 0)
          (fun ω => (0, 2) ∈ crossed ω ∧ (1, 3) ∈ crossed ω) = 1 / 2 ∧
      weight (fun ω : Bool × Bool => if ω.1 = ω.2 then 0 else 1 / 2)
          (fun ω => (0, 2) ∈ crossed ω ∧ (1, 3) ∈ crossed ω) = 0 := by
  refine ⟨fun pre post ℓ => ?_, ?_, ?_⟩
  · have hW : ∀ ω, Within (crossed ω) pre post ℓ ↔ pre 0 + post 3 ≤ ℓ ∨ pre 1 + post 2 ≤ ℓ ∨
        (pre 0 + post 2 ≤ ℓ ∧ ω.1 = true) ∨ (pre 1 + post 3 ≤ ℓ ∧ ω.2 = true) := by
      intro ω
      simp only [Within, crossed, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩, he⟩ <;> simp_all
      · rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨(0, 3), by simp, h⟩
        · exact ⟨(1, 2), by simp, h⟩
        · exact ⟨(0, 2), by simp [h'], h⟩
        · exact ⟨(1, 3), by simp [h'], h⟩
    simp only [weight, hW, Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases h1 : pre 0 + post 3 ≤ ℓ
    · simp [h1]
    by_cases h2 : pre 1 + post 2 ≤ ℓ
    · simp [h2]
    by_cases h3 : pre 0 + post 2 ≤ ℓ
    · have h4 : ¬ pre 1 + post 3 ≤ ℓ := by omega
      simp [h1, h2, h3, h4]
    · by_cases h4 : pre 1 + post 3 ≤ ℓ <;> simp [h1, h2, h3, h4]
  · simp [weight, crossed, Fintype.sum_prod_type]
  · simp [weight, crossed, Fintype.sum_prod_type]

end Cascade.Records.Determination.OneUse
