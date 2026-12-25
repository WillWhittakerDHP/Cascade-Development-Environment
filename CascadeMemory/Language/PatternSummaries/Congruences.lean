import Mathlib
import CascadeMemory.Language.PatternSummaries.Retention

/-!
# Which pattern summaries are congruences for operations on descriptions

A description up to bijection is a multiset `M : Multiset (Finset F)` of patterns, `desc t` for a description
`t : X → Finset F`; it has the multiplicities and the support of `t` (`mult_eq_count`, `supp_eq_toFinset`), and
`desc t = desc u` iff a bijection carries `t` to `u` (`desc_eq_iff_iso`).

A summary `α` is a congruence for an operation `op` when `α M = α N → α (op M) = α (op N)` (`Congr`).

* Positive co-occurrence `coDown` is a congruence for `add` and `forget`, not for `del` (`coDown_not_congr_del`).  `M1`
  and `N1` agree on it, and once the constituents lacking a property are selected they differ even in a marginal
  (`coDown_M1_N1`, `marginal_sel_lacksQ`).
* The support is a congruence for `add`, `sel` and `forget`, not for `del` (`supp_not_congr_del`).
* The clipped multiplicity `clip r` is a congruence for `add`, `sel` and `forget`; for `0 < r` it is not one for `del`
  (`clip_not_congr_del`), but agreement at `r + k` gives agreement at `r` after `k` deletions (`clip_delWord`).
* If a pattern has a smaller count in `M` than in `N`, some word of deletions empties `M` and leaves of `N` one
  constituent with that pattern (`isolating_word`).
* Coarsening keeps every positive co-occurrence, and adds none iff the union of each portion lies in the pattern of one
  fine constituent (`coDown_coarse_eq_fine_iff`).
-/

set_option linter.unusedSectionVars false

namespace Cascade.Language.PatternSummaries.Congruence

open Finset

variable {F : Type} [Fintype F] [DecidableEq F]

/-! ## The multiset of patterns of a description -/

/-- The description `t` up to bijection: the multiset of its patterns. -/
def desc {X : Type} [Fintype X] (t : X → Finset F) : Multiset (Finset F) :=
  (univ : Finset X).val.map t

theorem mult_eq_count {X : Type} [Fintype X] (t : X → Finset F) (T : Finset F) :
    mult t T = (desc t).count T := by
  unfold mult desc
  rw [Multiset.count_map, Multiset.filter_congr (q := fun x => t x = T) (fun x _ => eq_comm)]
  rfl

theorem supp_eq_toFinset {X : Type} [Fintype X] (t : X → Finset F) :
    supp t = (desc t).toFinset := by
  ext T; simp [supp, desc]

theorem desc_eq_iff_mult {X Y : Type} [Fintype X] [Fintype Y] (t : X → Finset F)
    (u : Y → Finset F) : desc t = desc u ↔ ∀ T, mult t T = mult u T := by
  constructor
  · intro h T; rw [mult_eq_count, mult_eq_count, h]
  · intro h; ext T; rw [← mult_eq_count, ← mult_eq_count]; exact h T

theorem desc_eq_iff_iso {X Y : Type} [Fintype X] [Fintype Y] (t : X → Finset F)
    (u : Y → Finset F) : desc t = desc u ↔ ∃ e : X ≃ Y, ∀ x, u (e x) = t x := by
  rw [desc_eq_iff_mult, iso_iff_mult]

/-! ## Operations, summaries, congruence -/

/-- Add one constituent of pattern `T`. -/
def add (T : Finset F) (M : Multiset (Finset F)) : Multiset (Finset F) := T ::ₘ M
/-- Withdraw one constituent of pattern `T` (no effect if none).  This models a constituent on which no other rests:
if a second one of pattern `T` is a copy of the first, withdrawing the first leaves nothing, while `del T {T, T} = {T}`
(see `DependentWithdrawal`). -/
def del (T : Finset F) (M : Multiset (Finset F)) : Multiset (Finset F) := M.erase T
/-- Restrict to constituents whose pattern satisfies `φ`. -/
def sel (φ : Finset F → Prop) [DecidablePred φ] (M : Multiset (Finset F)) :
    Multiset (Finset F) := M.filter φ
/-- Restrict every pattern to the properties in `G`. -/
def forget (G : Finset F) (M : Multiset (Finset F)) : Multiset (Finset F) := M.map (· ∩ G)

/-- Positive co-occurrence summary. -/
def coDown (M : Multiset (Finset F)) : Finset (Finset F) := down M.toFinset
/-- Multiplicities clipped at `r`. -/
def clip (r : ℕ) (M : Multiset (Finset F)) : Finset F → ℕ := fun T => min (M.count T) r

/-- `α` is a congruence for `op`: agreement of `α` before `op` gives agreement after it. -/
def Congr {β : Type*} (α : Multiset (Finset F) → β)
    (op : Multiset (Finset F) → Multiset (Finset F)) : Prop :=
  ∀ M N, α M = α N → α (op M) = α (op N)

theorem Congr.comp {β : Type*} {α : Multiset (Finset F) → β}
    {f g : Multiset (Finset F) → Multiset (Finset F)} (hf : Congr α f) (hg : Congr α g) :
    Congr α (f ∘ g) := fun M N h => hf _ _ (hg _ _ h)

lemma mem_coDown {M : Multiset (Finset F)} {S : Finset F} :
    S ∈ coDown M ↔ ∃ U ∈ M, S ⊆ U := by
  simp [coDown, down]

/-! ## Positive co-occurrence -/

lemma mem_coDown_add {M : Multiset (Finset F)} {S T : Finset F} :
    S ∈ coDown (add T M) ↔ S ⊆ T ∨ S ∈ coDown M := by
  rw [mem_coDown, mem_coDown]
  constructor
  · rintro ⟨U, hU, hSU⟩
    rcases Multiset.mem_cons.1 hU with rfl | hU
    · exact Or.inl hSU
    · exact Or.inr ⟨U, hU, hSU⟩
  · rintro (h | ⟨U, hU, hSU⟩)
    · exact ⟨T, Multiset.mem_cons.2 (Or.inl rfl), h⟩
    · exact ⟨U, Multiset.mem_cons.2 (Or.inr hU), hSU⟩

theorem coDown_congr_add (T : Finset F) : Congr coDown (add T) := by
  intro M N h
  ext S
  rw [mem_coDown_add, mem_coDown_add, h]

lemma mem_coDown_forget {M : Multiset (Finset F)} {S G : Finset F} :
    S ∈ coDown (forget G M) ↔ S ⊆ G ∧ S ∈ coDown M := by
  rw [mem_coDown, mem_coDown]
  simp only [forget, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, hS⟩
    exact ⟨fun x hx => (Finset.mem_inter.1 (hS hx)).2, U, hU,
      fun x hx => (Finset.mem_inter.1 (hS hx)).1⟩
  · rintro ⟨hG, U, hU, hS⟩
    exact ⟨U ∩ G, ⟨U, hU, rfl⟩, fun x hx => Finset.mem_inter.2 ⟨hS hx, hG hx⟩⟩

theorem coDown_congr_forget (G : Finset F) : Congr coDown (forget G) := by
  intro M N h
  ext S
  rw [mem_coDown_forget, mem_coDown_forget, h]

namespace Examples.Summaries
/-- `{P,Q}` (P = 0, Q = 1). -/
def M1 : Multiset (Finset (Fin 2)) := {{0, 1}}
/-- `{P,Q}, {P}`. -/
def N1 : Multiset (Finset (Fin 2)) := {{0, 1}, {0}}
/-- The negative condition "lacks Q". -/
def lacksQ : Finset (Fin 2) → Prop := fun U => (1 : Fin 2) ∉ U
instance : DecidablePred lacksQ := fun U => by unfold lacksQ; infer_instance
end Examples.Summaries

open Examples.Summaries in
theorem coDown_M1_N1 : coDown M1 = coDown N1 := by decide

open Examples.Summaries in
theorem marginal_sel_lacksQ :
    ¬ (∃ U ∈ sel lacksQ M1, (0 : Fin 2) ∈ U) ∧ (∃ U ∈ sel lacksQ N1, (0 : Fin 2) ∈ U) := by
  decide

theorem coDown_not_congr_del (P : Finset F) : ¬ Congr coDown (del P) := fun h => by
  have := Finset.ext_iff.1 (h {P} {P, P} (by ext S; simp [mem_coDown])) ∅
  simp [del, mem_coDown] at this

/-! ## Support -/

theorem supp_congr_add (T : Finset F) : Congr (fun M : Multiset (Finset F) => M.toFinset) (add T) := by
  intro M N h
  simp only [add, Multiset.toFinset_cons] at *
  rw [h]

theorem supp_congr_sel (φ : Finset F → Prop) [DecidablePred φ] :
    Congr (fun M : Multiset (Finset F) => M.toFinset) (sel φ) := by
  intro M N h
  simp only [sel, Multiset.toFinset_filter] at *
  rw [h]

theorem supp_congr_forget (G : Finset F) :
    Congr (fun M : Multiset (Finset F) => M.toFinset) (forget G) := by
  intro M N h
  simp only [forget, Multiset.toFinset_map] at *
  rw [h]

theorem supp_not_congr_del (P : Finset F) : ¬ Congr (fun M : Multiset (Finset F) => M.toFinset) (del P) :=
  fun h => by simpa [del] using h {P} {P, P} (by simp)

/-! ## Clipped multiplicity -/

/- `min (a + b) r` is determined by `min a r` and `min b r`: Mathlib's `min_add_distrib'`. -/

theorem clip_congr_add (r : ℕ) (T : Finset F) : Congr (clip r) (add T) := by
  intro M N h
  funext U
  have hU := congrFun h U
  simp only [clip, add] at hU ⊢
  by_cases hUT : U = T
  · subst hUT
    simp only [Multiset.count_cons_self]
    omega
  · simp only [Multiset.count_cons_of_ne hUT]
    exact hU

theorem clip_congr_sel (r : ℕ) (φ : Finset F → Prop) [DecidablePred φ] :
    Congr (clip r) (sel φ) := by
  intro M N h
  funext U
  have hU := congrFun h U
  simp only [clip, sel, Multiset.count_filter] at hU ⊢
  split_ifs
  · exact hU
  · rfl

lemma card_filter_eq_sum (ψ : Finset F → Prop) [DecidablePred ψ] (M : Multiset (Finset F)) :
    Multiset.card (M.filter ψ) = ∑ V ∈ univ.filter ψ, M.count V := by
  have := Multiset.sum_count_eq_card (s := univ.filter ψ) (m := M.filter ψ)
    (fun a ha => by simp [(Multiset.mem_filter.1 ha).2])
  rw [← this]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Multiset.count_filter, if_pos (Finset.mem_filter.1 hV).2]

theorem clip_union_determined (r : ℕ) (ψ : Finset F → Prop) [DecidablePred ψ]
    {M N : Multiset (Finset F)} (h : clip r M = clip r N) :
    min (Multiset.card (M.filter ψ)) r = min (Multiset.card (N.filter ψ)) r := by
  rw [card_filter_eq_sum, card_filter_eq_sum, min_sum_clip,
    min_sum_clip (a := fun V => N.count V)]
  congr 1
  exact Finset.sum_congr rfl fun V _ => congrFun h V

theorem clip_congr_forget (r : ℕ) (G : Finset F) : Congr (clip r) (forget G) := by
  intro M N h
  funext U
  simp only [clip, forget, Multiset.count_map]
  exact clip_union_determined r _ h

theorem clip_succ_del {r : ℕ} {M N : Multiset (Finset F)} (S : Finset F)
    (h : clip (r + 1) M = clip (r + 1) N) : clip r (del S M) = clip r (del S N) := by
  funext U
  have hU := congrFun h U
  simp only [clip, del] at hU ⊢
  by_cases hUS : U = S
  · subst hUS
    rw [Multiset.count_erase_self, Multiset.count_erase_self]
    omega
  · rw [Multiset.count_erase_of_ne hUS, Multiset.count_erase_of_ne hUS]
    omega

/-- A word of deletions, applied left to right.  Agreement of `α` after every word is the relation
`Withdrawal.Ledgers.EntryLedger.Fut` for the operations `del T`. -/
def delWord (w : List (Finset F)) (M : Multiset (Finset F)) : Multiset (Finset F) :=
  w.foldl (fun M T => M.erase T) M

theorem clip_delWord (w : List (Finset F)) :
    ∀ (r : ℕ) (M N : Multiset (Finset F)), clip (r + w.length) M = clip (r + w.length) N →
      clip r (delWord w M) = clip r (delWord w N) := by
  induction w with
  | nil => intro r M N h; simpa [delWord] using h
  | cons T w ih =>
    intro r M N h
    have hlen : r + (T :: w).length = (r + w.length) + 1 := by simp; omega
    rw [hlen] at h
    exact ih r (M.erase T) (N.erase T) (clip_succ_del T h)

theorem clip_del_counterexample (r : ℕ) (hr : 0 < r) (P : Finset F) :
    clip r (Multiset.replicate r P) = clip r (Multiset.replicate (r + 1) P) ∧
      clip r (del P (Multiset.replicate r P)) ≠ clip r (del P (Multiset.replicate (r + 1) P)) := by
  constructor
  · funext U
    simp only [clip]
    by_cases hU : U = P
    · subst hU; rw [Multiset.count_replicate_self, Multiset.count_replicate_self]; omega
    · have h0 : ∀ n, (Multiset.replicate n P).count U = 0 := fun n =>
        Multiset.count_eq_zero.2 (fun h => hU (Multiset.eq_of_mem_replicate h))
      rw [h0, h0]
  · intro h
    have := congrFun h P
    simp only [clip, del] at this
    rw [Multiset.count_erase_self, Multiset.count_erase_self, Multiset.count_replicate_self,
      Multiset.count_replicate_self] at this
    omega

theorem clip_not_congr_del (r : ℕ) (hr : 0 < r) (P : Finset F) : ¬ Congr (clip r) (del P) :=
  fun h => (clip_del_counterexample r hr P).2 (h _ _ (clip_del_counterexample r hr P).1)

/-! ## Words of deletions -/

theorem delWord_eq_sub (w : List (Finset F)) (M : Multiset (Finset F)) :
    delWord w M = M - (w : Multiset (Finset F)) := by
  induction w generalizing M with
  | nil => simp [delWord]
  | cons T w ih =>
    show delWord w (M.erase T) = _
    rw [ih, ← Multiset.cons_coe, Multiset.sub_cons]

theorem isolating_word {M N : Multiset (Finset F)} {T : Finset F} (hlt : M.count T < N.count T) :
    ∃ w, delWord w M = 0 ∧ delWord w N = {T} := by
  refine ⟨(M ∪ N.erase T).toList, ?_, ?_⟩
  · rw [delWord_eq_sub, Multiset.coe_toList]
    exact tsub_eq_zero_of_le Multiset.le_union_left
  · rw [delWord_eq_sub, Multiset.coe_toList]
    ext U
    rw [Multiset.count_sub, Multiset.count_union, Multiset.count_singleton]
    split_ifs with h
    · subst h; rw [Multiset.count_erase_self]; omega
    · rw [Multiset.count_erase_of_ne h]; omega

/-! ## Coarsening -/

/-- The fine description underlying a portioned description. -/
def fine (P : Multiset (Multiset (Finset F))) : Multiset (Finset F) := P.join
/-- Existential aggregation: each portion becomes the union of its patterns. -/
def coarse (P : Multiset (Multiset (Finset F))) : Multiset (Finset F) := P.map Multiset.sup

lemma mem_sup_iff (p : Multiset (Finset F)) (a : F) : a ∈ p.sup ↔ ∃ U ∈ p, a ∈ U := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons U p ih =>
    rw [Multiset.sup_cons, Finset.sup_eq_union, Finset.mem_union, ih]
    constructor
    · rintro (h | ⟨V, hV, h⟩)
      · exact ⟨U, Multiset.mem_cons.2 (Or.inl rfl), h⟩
      · exact ⟨V, Multiset.mem_cons.2 (Or.inr hV), h⟩
    · rintro ⟨V, hV, h⟩
      rcases Multiset.mem_cons.1 hV with rfl | hV
      · exact Or.inl h
      · exact Or.inr ⟨V, hV, h⟩

theorem coDown_fine_subset_coarse (P : Multiset (Multiset (Finset F))) :
    coDown (fine P) ⊆ coDown (coarse P) := by
  intro S hS
  rw [mem_coDown] at hS ⊢
  obtain ⟨U, hU, hSU⟩ := hS
  obtain ⟨p, hp, hUp⟩ := Multiset.mem_join.1 hU
  exact ⟨p.sup, Multiset.mem_map_of_mem _ hp, hSU.trans (Multiset.le_sup hUp)⟩

theorem coDown_coarse_eq_fine_iff (P : Multiset (Multiset (Finset F))) :
    coDown (coarse P) = coDown (fine P) ↔ ∀ p ∈ P, ∃ U ∈ fine P, p.sup ⊆ U := by
  constructor
  · intro h p hp
    have : p.sup ∈ coDown (coarse P) :=
      mem_coDown.2 ⟨p.sup, Multiset.mem_map_of_mem _ hp, fun _ h => h⟩
    rw [h, mem_coDown] at this
    exact this
  · intro h
    refine subset_antisymm ?_ (coDown_fine_subset_coarse P)
    intro S hS
    rw [mem_coDown] at hS ⊢
    obtain ⟨C, hC, hSC⟩ := hS
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hC
    obtain ⟨U, hU, hpU⟩ := h p hp
    exact ⟨U, hU, hSC.trans hpU⟩

end Cascade.Language.PatternSummaries.Congruence
