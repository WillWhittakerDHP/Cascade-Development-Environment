import Mathlib
import Research.PatternLadder

/-!
# Which pattern summaries can be reused after operations (congruences)

Builds on `Research.PatternLadder` (`supp`, `mult`, `down`, `min_sum_clip`).

We work at the level of a *description up to bijection*: a multiset `M : Multiset (Finset F)` of
patterns. The bridge from a description `t : X → Finset F` is `desc t = univ.val.map t`, with
`mult t T = (desc t).count T` and `supp t = (desc t).toFinset` (section 0), and
`desc t = desc u ↔ ∃ e : X ≃ Y, ∀ x, u (e x) = t x`.

A summary `α` is a *congruence* for an operation `op` when `α M = α N → α (op M) = α (op N)`.
Congruences compose (`Congr.comp`), so a summary that is a congruence for every operation in a set
and refines a question `q` gives `α M = α N → q (w M) = q (w N)` for every word `w`.

Operations: `add T` (`T ::ₘ M`), `del T` (`M.erase T`), `sel φ` (`M.filter φ`),
`forget G` (`M.map (· ∩ G)`), and coarsening of a portioned description
`P : Multiset (Multiset (Finset F))` (`coarse P = P.map Multiset.sup`, fine = `P.join`).

Summaries: `coDown M = down M.toFinset` (positive co-occurrence), `M.toFinset` (support),
`clip r M = fun T => min (M.count T) r` (clipped multiplicity), `M` itself (multiplicity).
-/

set_option linter.unusedSectionVars false

namespace Research.PatternLadder.Congruence

open Finset

variable {F : Type} [Fintype F] [DecidableEq F]

/-! ## 0. Bridge from `(X, t)` to multisets -/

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

/-- Equal multisets of patterns = isomorphic descriptions (via `PatternLadder.iso_iff_mult`). -/
theorem desc_eq_iff_iso {X Y : Type} [Fintype X] [Fintype Y] (t : X → Finset F)
    (u : Y → Finset F) : desc t = desc u ↔ ∃ e : X ≃ Y, ∀ x, u (e x) = t x := by
  rw [desc_eq_iff_mult, iso_iff_mult]

/-! ## Operations, summaries, congruence -/

/-- Add one constituent of pattern `T`. -/
def add (T : Finset F) (M : Multiset (Finset F)) : Multiset (Finset F) := T ::ₘ M
/-- Withdraw one constituent of pattern `T` (no effect if none). -/
def del (T : Finset F) (M : Multiset (Finset F)) : Multiset (Finset F) := M.erase T
/-- Restrict to constituents whose pattern satisfies `φ`. -/
def sel (φ : Finset F → Prop) [DecidablePred φ] (M : Multiset (Finset F)) :
    Multiset (Finset F) := M.filter φ
/-- Restrict the vocabulary to `G`. -/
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

/-! ## 1. Positive co-occurrence `down (supp)` -/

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

lemma mem_coDown_selPos {M : Multiset (Finset F)} {S A : Finset F} :
    S ∈ coDown (sel (A ⊆ ·) M) ↔ S ∪ A ∈ coDown M := by
  rw [mem_coDown, mem_coDown]
  simp only [sel, Multiset.mem_filter]
  constructor
  · rintro ⟨U, ⟨hU, hA⟩, hS⟩
    exact ⟨U, hU, Finset.union_subset hS hA⟩
  · rintro ⟨U, hU, hSA⟩
    exact ⟨U, ⟨hU, fun x hx => hSA (Finset.mem_union_right _ hx)⟩,
      fun x hx => hSA (Finset.mem_union_left _ hx)⟩

/-- Extra: `coDown` IS a congruence for selection by a *positive* conjunctive condition
"has all of `A`". -/
theorem coDown_congr_selPos (A : Finset F) : Congr coDown (sel (A ⊆ ·)) := by
  intro M N h
  ext S
  rw [mem_coDown_selPos, mem_coDown_selPos, h]

namespace Ex
/-- `{P,Q}` (P = 0, Q = 1). -/
def M1 : Multiset (Finset (Fin 2)) := {{0, 1}}
/-- `{P,Q}, {P}`. -/
def N1 : Multiset (Finset (Fin 2)) := {{0, 1}, {0}}
/-- The negative condition "lacks Q". -/
def lacksQ : Finset (Fin 2) → Prop := fun U => (1 : Fin 2) ∉ U
instance : DecidablePred lacksQ := fun U => by unfold lacksQ; infer_instance
end Ex

open Ex in
theorem coDown_M1_N1 : coDown M1 = coDown N1 := by decide

open Ex in
/-- After selecting "lacks Q" the co-occurrence summaries differ (`∅` versus `{{P}, ∅}`). -/
theorem coDown_sel_lacksQ_ne : coDown (sel lacksQ M1) ≠ coDown (sel lacksQ N1) := by decide

open Ex in
/-- ... and they differ even on the marginal "is there a constituent with P". -/
theorem marginal_sel_lacksQ :
    ¬ (∃ U ∈ sel lacksQ M1, (0 : Fin 2) ∈ U) ∧ (∃ U ∈ sel lacksQ N1, (0 : Fin 2) ∈ U) := by
  decide

open Ex in
theorem coDown_not_congr_sel_lacksQ : ¬ Congr coDown (sel lacksQ) :=
  fun h => coDown_sel_lacksQ_ne (h _ _ coDown_M1_N1)

open Ex in
/-- Delete `{P,Q}`: `∅` versus `{{P}}`. -/
theorem coDown_del_ne : coDown (del {0, 1} M1) ≠ coDown (del {0, 1} N1) := by decide

open Ex in
theorem coDown_not_congr_del : ¬ Congr coDown (del ({0, 1} : Finset (Fin 2))) :=
  fun h => coDown_del_ne (h _ _ coDown_M1_N1)

/-! ## 2. Support -/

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

namespace Ex
/-- `{P}`. -/
def M2 : Multiset (Finset (Fin 2)) := {{0}}
/-- `{P}, {P}`. -/
def N2 : Multiset (Finset (Fin 2)) := {{0}, {0}}
end Ex

open Ex in
theorem supp_M2_N2 : M2.toFinset = N2.toFinset := by decide

open Ex in
theorem supp_del_ne : (del {0} M2).toFinset ≠ (del {0} N2).toFinset := by decide

open Ex in
theorem supp_not_congr_del :
    ¬ Congr (fun M : Multiset (Finset (Fin 2)) => M.toFinset) (del {0}) :=
  fun h => supp_del_ne (h _ _ supp_M2_N2)

/-! ## 3. Clipped multiplicity -/

/-- `min (a + b) r` is determined by `min a r` and `min b r`. -/
lemma min_add_clip (a b r : ℕ) : min (a + b) r = min (min a r + min b r) r := by omega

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

/-- The size of a union of pattern classes, as a sum of multiplicities. -/
lemma card_filter_eq_sum (ψ : Finset F → Prop) [DecidablePred ψ] (M : Multiset (Finset F)) :
    Multiset.card (M.filter ψ) = ∑ V ∈ univ.filter ψ, M.count V := by
  have := Multiset.sum_count_eq_card (s := univ.filter ψ) (m := M.filter ψ)
    (fun a ha => by simp [(Multiset.mem_filter.1 ha).2])
  rw [← this]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Multiset.count_filter, if_pos (Finset.mem_filter.1 hV).2]

/-- The clipped count of any union of pattern classes is determined by the clipped
multiplicities. -/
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

/-- Deleting one constituent costs one level of clipping. -/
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

/-- A word of deletions, applied left to right. -/
def delWord (w : List (Finset F)) (M : Multiset (Finset F)) : Multiset (Finset F) :=
  w.foldl (fun M T => M.erase T) M

/-- Agreement at clip `r + k` survives any `k` deletions, yielding agreement at clip `r`. -/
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

/-- Clipped multiplicity is not a congruence for deletion: `{P}^r` versus `{P}^(r+1)`. -/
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

/-! ## 4. Under deletions, the least reusable summary is (essentially) full multiplicity -/

theorem delWord_eq_sub (w : List (Finset F)) (M : Multiset (Finset F)) :
    delWord w M = M - (w : Multiset (Finset F)) := by
  induction w generalizing M with
  | nil => simp [delWord]
  | cons T w ih =>
    show delWord w (M.erase T) = _
    rw [ih, ← Multiset.cons_coe, Multiset.sub_cons]

/-- The marginal question "does some constituent have `f`?". -/
def marg (M : Multiset (Finset F)) (f : F) : Prop := ∃ U ∈ M, f ∈ U

/-- If `T` is more frequent in `N` than in `M`, some deletion word empties `M` and leaves a
`T`-constituent in `N`. -/
lemma separating_word {M N : Multiset (Finset F)} {T : Finset F}
    (hlt : M.count T < N.count T) :
    ∃ w : List (Finset F), delWord w M = 0 ∧ T ∈ delWord w N := by
  refine ⟨(M + N.filter (· ≠ T)).toList, ?_, ?_⟩
  · rw [delWord_eq_sub, Multiset.coe_toList]
    exact tsub_eq_zero_of_le (Multiset.le_add_right _ _)
  · rw [delWord_eq_sub, Multiset.coe_toList, ← Multiset.count_pos, Multiset.count_sub,
      Multiset.count_add, Multiset.count_filter, if_neg (fun h => h rfl)]
    omega

/-- **Least reusable summary for marginals under deletions.** Two descriptions agree on every
marginal after every word of deletions iff they have the same multiplicity of every *nonempty*
pattern. (Constituents with the empty pattern are invisible to marginals.) -/
theorem marg_delWord_iff (M N : Multiset (Finset F)) :
    (∀ (w : List (Finset F)) (f : F), marg (delWord w M) f ↔ marg (delWord w N) f) ↔
      ∀ T : Finset F, T.Nonempty → M.count T = N.count T := by
  constructor
  · intro h T hT
    obtain ⟨f, hf⟩ := hT
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨w, hM, hN⟩ := separating_word hlt
      have := (h w f).2 ⟨T, hN, hf⟩
      rw [hM] at this
      obtain ⟨U, hU, _⟩ := this
      simp at hU
    · obtain ⟨w, hN, hM⟩ := separating_word hlt
      have := (h w f).1 ⟨T, hM, hf⟩
      rw [hN] at this
      obtain ⟨U, hU, _⟩ := this
      simp at hU
  · intro h w f
    rw [delWord_eq_sub, delWord_eq_sub]
    constructor
    · rintro ⟨U, hU, hf⟩
      refine ⟨U, ?_, hf⟩
      rw [← Multiset.count_pos, Multiset.count_sub] at hU ⊢
      rw [← h U ⟨f, hf⟩]
      exact hU
    · rintro ⟨U, hU, hf⟩
      refine ⟨U, ?_, hf⟩
      rw [← Multiset.count_pos, Multiset.count_sub] at hU ⊢
      rw [h U ⟨f, hf⟩]
      exact hU

/-- The statement "↔ `M = N`" fails for marginals: `{∅}` and the empty description agree on
every marginal after every deletion word. -/
theorem marg_delWord_empty_pattern :
    (∀ (w : List (Finset F)) (f : F),
        marg (delWord w {∅}) f ↔ marg (delWord w (0 : Multiset (Finset F))) f) ∧
      ({∅} : Multiset (Finset F)) ≠ 0 := by
  refine ⟨(marg_delWord_iff _ _).2 fun T hT => ?_, Multiset.singleton_ne_zero _⟩
  rw [Multiset.count_singleton, if_neg hT.ne_empty, Multiset.count_zero]

/-- **Least reusable summary for existential (support) questions under deletions:** full
multiplicity. Two descriptions have the same support after every deletion word iff they are
equal as multisets (iff they are isomorphic, by `desc_eq_iff_iso`). -/
theorem supp_delWord_iff (M N : Multiset (Finset F)) :
    (∀ w : List (Finset F), (delWord w M).toFinset = (delWord w N).toFinset) ↔ M = N := by
  constructor
  · intro h
    ext T
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨w, hM, hN⟩ := separating_word hlt
      have := h w
      rw [hM] at this
      have hT : T ∈ (delWord w N).toFinset := Multiset.mem_toFinset.2 hN
      rw [← this] at hT
      simp at hT
    · obtain ⟨w, hN, hM⟩ := separating_word hlt
      have := h w
      rw [hN] at this
      have hT : T ∈ (delWord w M).toFinset := Multiset.mem_toFinset.2 hM
      rw [this] at hT
      simp at hT
  · rintro rfl w; rfl

/-! ## 5. Coarsening (grain change) -/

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

/-- **(a)** Coarsening can only add positive co-occurrences. -/
theorem coDown_fine_subset_coarse (P : Multiset (Multiset (Finset F))) :
    coDown (fine P) ⊆ coDown (coarse P) := by
  intro S hS
  rw [mem_coDown] at hS ⊢
  obtain ⟨U, hU, hSU⟩ := hS
  obtain ⟨p, hp, hUp⟩ := Multiset.mem_join.1 hU
  exact ⟨p.sup, Multiset.mem_map_of_mem _ hp, hSU.trans (Multiset.le_sup hUp)⟩

/-- **(b)** Coarse and fine co-occurrence agree iff every portion's union pattern is contained in
a single fine constituent's pattern. -/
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

/-- **(c)** Homogeneity (Frobenius-type): if property `q` is constant on every portion, the coarse
answer to "is there a constituent with `a` and `q`" equals the fine answer, for every `a`. -/
theorem coarse_conj_iff_of_homogeneous (P : Multiset (Multiset (Finset F))) (a q : F)
    (hq : ∀ p ∈ P, ∀ U ∈ p, ∀ V ∈ p, (q ∈ U ↔ q ∈ V)) :
    (∃ C ∈ coarse P, a ∈ C ∧ q ∈ C) ↔ (∃ U ∈ fine P, a ∈ U ∧ q ∈ U) := by
  constructor
  · rintro ⟨C, hC, ha, hqC⟩
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hC
    obtain ⟨U, hU, haU⟩ := (mem_sup_iff p a).1 ha
    obtain ⟨V, hV, hqV⟩ := (mem_sup_iff p q).1 hqC
    exact ⟨U, Multiset.mem_join.2 ⟨p, hp, hU⟩, haU, (hq p hp U hU V hV).2 hqV⟩
  · rintro ⟨U, hU, ha, hqU⟩
    obtain ⟨p, hp, hUp⟩ := Multiset.mem_join.1 hU
    have hsub : U ⊆ p.sup := Multiset.le_sup hUp
    exact ⟨p.sup, Multiset.mem_map_of_mem _ hp, hsub ha, hsub hqU⟩

namespace Ex
/-- One portion containing `{P}` and `{Q}`. -/
def P5 : Multiset (Multiset (Finset (Fin 2))) := {{{0}, {1}}}
end Ex

open Ex in
/-- **(d)** The coarse description has a P-and-Q witness; the fine one has none. -/
theorem coarse_P5_witness :
    (∃ C ∈ coarse P5, (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C) ∧
      ¬ (∃ U ∈ fine P5, (0 : Fin 2) ∈ U ∧ (1 : Fin 2) ∈ U) := by
  decide

end Research.PatternLadder.Congruence
