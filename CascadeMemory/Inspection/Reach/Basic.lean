import Mathlib

/-!
# Inspection reach: what all-clear readings exclude

Positions `α`; a pattern is a set `P : Set α` of affected positions; `Adm : Set (Set α)` is the admitted class of
patterns; an inspection has a set `L : Set (Set α)` of possible examined sets (one per possible placement of the
reference).  Detection is exact and every reading is clear, so a pattern is compatible with the readings iff it is
admitted and disjoint from at least one possible examined set.

* A property is excluded iff every possible examined set hits every admitted pattern that has it
  (`excluded_iff_hits`).  If `W` consists of admitted patterns with the property, and every pattern with the property
  contains a member of `W`, it is enough that every possible examined set meets every member of `W`
  (`excluded_iff_meets_witnesses`).
* If the empty pattern is admitted, clear readings rule out no placement (`consistentPlacements_eq_univ`).
* If every admitted pattern is disjoint from some set that may be examined when it is the actual one, as when affected
  positions cannot be examined, clear readings are compatible with every admitted pattern (`depCompat_eq_self`).
* For patterns within a finite set `U` with at most `c` affected, the totals still possible after clear readings are
  those up to `c` that fit in the unexamined part of `U` under some placement (`clear_totals`).
* For any property some restriction of the admitted class excludes it (`trivialRestriction_excludes`).  An exclusion
  obtained under a restriction holds without it iff the restriction's load is empty (`excluded_iff_load_empty`).
* With a response threshold, quiet watches exclude a class of events iff some watch detects each of them
  (`quiet_excludes_iff`).  For a positive threshold every event must then meet the union of the watches
  (`meets_union_of_quiet_excludes`); at threshold 1 that is sufficient (`quiet_excludes_iff_meets_union_of_one`), and
  above it is not (`Limits.threshold_ge_two_union_fails`).
* On a floor of 26 joists examined in two passes, clear readings exclude a run of four when the passes share a mark and
  not when their marks are separate (`shared_vs_sep`).  Under the shared mark every joist can still be affected and the
  possible totals are `0` to `20` (`shared_joists`, `shared_totals`).  With at most `c` affected joists admitted, the
  possible totals are unchanged by the readings iff `c ≤ 20` (`floor_totals_unchanged_iff`); at 20 so are the possible
  joists (`unchanged_marginals_and_totals`).  All six readings positive
  leave open whether there is a run of four (`positives_do_not_settle`).
-/

namespace Cascade.Inspection.Reach

open Set

variable {α : Type*}

/-! ## Compatibility and exclusion -/

/-- Patterns compatible with all-clear readings: admitted, and disjoint from some possible examined set.  A position may
be a portion of a thing, such as one face of a joist; examining it does not examine the whole thing. -/
def clearCompat (L Adm : Set (Set α)) : Set (Set α) :=
  {P | P ∈ Adm ∧ ∃ S ∈ L, Disjoint P S}

/-- `Q` is excluded by all-clear readings when no compatible pattern satisfies `Q`. -/
def Excluded (L Adm : Set (Set α)) (Q : Set α → Prop) : Prop :=
  ∀ P ∈ clearCompat L Adm, ¬ Q P

theorem excluded_iff_hits {L Adm : Set (Set α)} {Q : Set α → Prop} :
    Excluded L Adm Q ↔ ∀ S ∈ L, ∀ P ∈ Adm, Q P → (P ∩ S).Nonempty := by
  constructor
  · intro h S hS P hP hQ
    by_contra hne
    exact h P ⟨hP, S, hS, by rwa [← Set.not_disjoint_iff_nonempty_inter, not_not] at hne⟩ hQ
  · rintro h P ⟨hP, S, hS, hd⟩ hQ
    exact Set.not_disjoint_iff_nonempty_inter.mpr (h S hS P hP hQ) hd

theorem excluded_iff_meets_witnesses {L Adm W : Set (Set α)} {Q : Set α → Prop}
    (hWAdm : W ⊆ Adm) (hWQ : ∀ w ∈ W, Q w) (hQW : ∀ P, Q P → ∃ w ∈ W, w ⊆ P) :
    Excluded L Adm Q ↔ ∀ S ∈ L, ∀ w ∈ W, (w ∩ S).Nonempty := by
  rw [excluded_iff_hits]
  constructor
  · intro h S hS w hw
    exact h S hS w (hWAdm hw) (hWQ w hw)
  · intro h S hS P _ hQ
    obtain ⟨w, hw, hwP⟩ := hQW P hQ
    exact (h S hS w hw).mono (Set.inter_subset_inter_left S hwP)

/-! ## Monotonicity; shared versus separate reference -/

theorem excluded_mono {L L' Adm Adm' : Set (Set α)} {Q : Set α → Prop}
    (hLL : L ⊆ L') (hAdm : Adm ⊆ Adm') (h : Excluded L' Adm' Q) : Excluded L Adm Q :=
  fun P ⟨hP, S, hS, hd⟩ => h P ⟨hAdm hP, S, hLL hS, hd⟩

section Passes
variable {M : Type*}

/-- Two passes sharing one reference placement `m`. -/
def sharedL (F G : M → Set α) : Set (Set α) := Set.range fun m => F m ∪ G m

/-- Two passes with separately placed references `m`, `m'`. -/
def sepL (F G : M → Set α) : Set (Set α) := Set.range fun p : M × M => F p.1 ∪ G p.2

theorem sharedL_subset_sepL (F G : M → Set α) : sharedL F G ⊆ sepL F G := by
  rintro _ ⟨m, rfl⟩
  exact ⟨(m, m), rfl⟩

end Passes

/-! ## The possible totals -/

theorem clear_totals {U : Set α} (hU : U.Finite) (L : Set (Set α)) (c : ℕ) :
    {n | ∃ P ∈ clearCompat L {P | P ⊆ U ∧ P.ncard ≤ c}, P.ncard = n} =
      {n | n ≤ c ∧ ∃ S ∈ L, n ≤ (U \ S).ncard} := by
  ext n
  constructor
  · rintro ⟨P, ⟨⟨hPU, hc⟩, S, hS, hd⟩, rfl⟩
    exact ⟨hc, S, hS, Set.ncard_le_ncard (Set.subset_sdiff.2 ⟨hPU, hd⟩) hU.sdiff⟩
  · rintro ⟨hc, S, hS, hn⟩
    obtain ⟨P, hP, rfl⟩ := Set.exists_subset_card_eq hn
    exact ⟨P, ⟨⟨hP.trans Set.sdiff_subset, hc⟩, S, hS, (Set.subset_sdiff.1 hP).2⟩, rfl⟩

/-! ## If the empty pattern is admitted, clear readings do not locate the reference -/

/-- Placements (indexed by `ι`, examined set `e i`) consistent with all-clear readings for
some admitted pattern. -/
def consistentPlacements {ι : Type*} (Adm : Set (Set α)) (e : ι → Set α) : Set ι :=
  {i | ∃ P ∈ Adm, Disjoint P (e i)}

theorem consistentPlacements_eq_univ {ι : Type*} {Adm : Set (Set α)} (h0 : (∅ : Set α) ∈ Adm)
    (e : ι → Set α) : consistentPlacements Adm e = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨∅, h0, Set.empty_disjoint _⟩

/-! ## Pattern-dependent access -/

/-- Compatibility when the possible examined sets depend on the pattern; if they do not, this is `clearCompat`. -/
def depCompat (Adm : Set (Set α)) (S : Set α → Set (Set α)) : Set (Set α) :=
  {P | P ∈ Adm ∧ ∃ s ∈ S P, Disjoint P s}

theorem depCompat_eq_self {Adm : Set (Set α)} {S : Set α → Set (Set α)}
    (h : ∀ P ∈ Adm, ∃ s ∈ S P, Disjoint P s) : depCompat Adm S = Adm := by
  ext P
  exact ⟨fun hP => hP.1, fun hP => ⟨hP, h P hP⟩⟩

/-! ## The load of a restriction -/

/-- Patterns removed by restricting `Adm₀` to `Adm` that would otherwise be compatible `Q`-patterns. -/
def loadSet (L Adm₀ Adm : Set (Set α)) (Q : Set α → Prop) : Set (Set α) :=
  {P | P ∈ Adm₀ \ Adm ∧ ∃ S ∈ L, Disjoint P S ∧ Q P}

theorem excluded_iff_load_empty {L Adm₀ Adm : Set (Set α)} {Q : Set α → Prop}
    (h : Excluded L Adm Q) : Excluded L Adm₀ Q ↔ loadSet L Adm₀ Adm Q = ∅ := by
  constructor
  · intro h0
    rw [Set.eq_empty_iff_forall_notMem]
    rintro P ⟨⟨hP0, _⟩, S, hS, hd, hQ⟩
    exact h0 P ⟨hP0, S, hS, hd⟩ hQ
  · intro hD P hPc hQ
    obtain ⟨hP0, S, hS, hd⟩ := hPc
    by_cases hP : P ∈ Adm
    · exact h P ⟨hP, S, hS, hd⟩ hQ
    · have : P ∈ loadSet L Adm₀ Adm Q := ⟨⟨hP0, hP⟩, S, hS, hd, hQ⟩
      rw [hD] at this
      exact this

/-- The restriction that removes exactly the compatible `Q`-patterns: they are its load
(`Limits.loadSet_eq_of_excluded`). -/
def trivialRestriction (L Adm₀ : Set (Set α)) (Q : Set α → Prop) : Set (Set α) :=
  Adm₀ \ {P | (∃ S ∈ L, Disjoint P S) ∧ Q P}

theorem trivialRestriction_excludes (L Adm₀ : Set (Set α)) (Q : Set α → Prop) :
    Excluded L (trivialRestriction L Adm₀ Q) Q := by
  intro P hPc hQ
  obtain ⟨⟨_, hn⟩, S, hS, hd⟩ := hPc
  exact hn ⟨⟨S, hS, hd⟩, hQ⟩

theorem trivialRestriction_subset (L Adm₀ : Set (Set α)) (Q : Set α → Prop) :
    trivialRestriction L Adm₀ Q ⊆ Adm₀ := Set.sdiff_subset

/-! ## Response threshold over finite time -/

section Threshold
variable {β : Type*} [DecidableEq β]

/-- A watch `W` detects event set `E` at threshold `τ`: at least `τ` instants of contact, added up within this one
watch. -/
def Detects (τ : ℕ) (W E : Finset β) : Prop := τ ≤ (E ∩ W).card

/-- Events of the admitted class `Ev` compatible with every watch in `Ws` staying quiet.  Every watch listed is
performed, and contact in different watches is never added together. -/
def quietCompat (τ : ℕ) (Ws : Finset (Finset β)) (Ev : Set (Finset β)) : Set (Finset β) :=
  {E | E ∈ Ev ∧ ∀ W ∈ Ws, ¬ Detects τ W E}

theorem quiet_excludes_iff (τ : ℕ) (Ws : Finset (Finset β)) (Ev : Set (Finset β)) :
    quietCompat τ Ws Ev = ∅ ↔ ∀ E ∈ Ev, ∃ W ∈ Ws, Detects τ W E := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h E hE
    by_contra hc
    push Not at hc
    exact h E ⟨hE, hc⟩
  · rintro h E ⟨hE, hq⟩
    obtain ⟨W, hW, hd⟩ := h E hE
    exact hq W hW hd

theorem detects_one_iff (W E : Finset β) : Detects 1 W E ↔ (E ∩ W).Nonempty := by
  unfold Detects
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]

theorem quiet_excludes_iff_meets_union_of_one (Ws : Finset (Finset β)) (Ev : Set (Finset β)) :
    quietCompat 1 Ws Ev = ∅ ↔ ∀ E ∈ Ev, (E ∩ Ws.biUnion id).Nonempty := by
  rw [quiet_excludes_iff]
  refine forall₂_congr fun E _ => ?_
  simp only [detects_one_iff, Finset.Nonempty, Finset.mem_inter, Finset.mem_biUnion, id]
  constructor
  · rintro ⟨W, hW, x, hxE, hxW⟩
    exact ⟨x, hxE, W, hW, hxW⟩
  · rintro ⟨x, hxE, W, hW, hxW⟩
    exact ⟨W, hW, x, hxE, hxW⟩

theorem meets_union_of_quiet_excludes {τ : ℕ} (hτ : 1 ≤ τ) {Ws : Finset (Finset β)}
    {Ev : Set (Finset β)} (h : quietCompat τ Ws Ev = ∅) :
    ∀ E ∈ Ev, (E ∩ Ws.biUnion id).Nonempty := by
  have h1 : quietCompat 1 Ws Ev = ∅ := by
    rw [quiet_excludes_iff] at h ⊢
    intro E hE
    obtain ⟨W, hW, hd⟩ := h E hE
    exact ⟨W, hW, le_trans hτ hd⟩
  exact (quiet_excludes_iff_meets_union_of_one Ws Ev).mp h1

end Threshold

/-! ## The floor: joists 1..26 -/

inductive Mark | A | B
  deriving DecidableEq

open Mark

/-- First pass, examined joists by placement. -/
def F : Mark → Set ℕ
  | A => {3, 11, 19}
  | B => {4, 12, 20}

/-- Second pass, examined joists by placement. -/
def G : Mark → Set ℕ
  | A => {7, 15, 23}
  | B => {8, 16, 24}

def floor : Set ℕ := Set.Icc 1 26

/-- All patterns of joists 1..26. -/
def floorPatterns : Set (Set ℕ) := {P | P ⊆ floor}

def window (k : ℕ) : Set ℕ := {k, k + 1, k + 2, k + 3}

/-- Four consecutive affected joists, starting in `[1,23]`. -/
def Q4 (P : Set ℕ) : Prop := ∃ k, 1 ≤ k ∧ k ≤ 23 ∧ window k ⊆ P

def SAf : Finset ℕ := {3, 7, 11, 15, 19, 23}
def SBf : Finset ℕ := {4, 8, 12, 16, 20, 24}

theorem FG_A : F A ∪ Reach.G A = (SAf : Set ℕ) := by
  ext x; simp [F, Reach.G, SAf]; omega

theorem FG_B : F B ∪ Reach.G B = (SBf : Set ℕ) := by
  ext x; simp [F, Reach.G, SBf]; omega

theorem mem_sharedL {S : Set ℕ} :
    S ∈ sharedL F Reach.G ↔ S = (SAf : Set ℕ) ∨ S = (SBf : Set ℕ) := by
  constructor
  · rintro ⟨m, rfl⟩
    cases m
    · exact Or.inl FG_A
    · exact Or.inr FG_B
  · rintro (rfl | rfl)
    · exact ⟨A, FG_A⟩
    · exact ⟨B, FG_B⟩

theorem window_meets_SA {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 23) :
    ∃ x ∈ window k, x ∈ (SAf : Set ℕ) := by
  simp only [window, SAf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  omega

theorem window_meets_SB {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 23) :
    ∃ x ∈ window k, x ∈ (SBf : Set ℕ) := by
  simp only [window, SBf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  omega

theorem shared_excludes_Q4 : Excluded (sharedL F Reach.G) floorPatterns Q4 := by
  rw [excluded_iff_hits]
  rintro S hS P - ⟨k, h1, h2, hw⟩
  rcases mem_sharedL.mp hS with rfl | rfl
  · obtain ⟨x, hx, hxS⟩ := window_meets_SA h1 h2
    exact ⟨x, hw hx, hxS⟩
  · obtain ⟨x, hx, hxS⟩ := window_meets_SB h1 h2
    exact ⟨x, hw hx, hxS⟩

theorem sep_witness :
    ({4, 5, 6, 7} : Set ℕ) ∈ clearCompat (sepL F Reach.G) floorPatterns ∧ Q4 {4, 5, 6, 7} := by
  refine ⟨⟨?_, F A ∪ Reach.G B, ⟨(A, B), rfl⟩, ?_⟩, ⟨4, by norm_num, by norm_num, ?_⟩⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [floor, Set.mem_Icc]
    omega
  · rw [Set.disjoint_left]
    intro x hx
    simp only [F, Reach.G, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hx ⊢
    omega
  · intro x hx
    simp only [window, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    omega

theorem sep_not_excludes_Q4 : ¬ Excluded (sepL F Reach.G) floorPatterns Q4 :=
  fun h => h _ sep_witness.1 sep_witness.2

theorem shared_vs_sep :
    Excluded (sharedL F Reach.G) floorPatterns Q4 ∧ ¬ Excluded (sepL F Reach.G) floorPatterns Q4 :=
  ⟨shared_excludes_Q4, sep_not_excludes_Q4⟩

theorem shared_every_joist_possible {j : ℕ} (hj : j ∈ floor) :
    ∃ P ∈ clearCompat (sharedL F Reach.G) floorPatterns, j ∈ P := by
  refine ⟨{j}, ⟨Set.singleton_subset_iff.mpr hj, ?_⟩, rfl⟩
  by_cases hA : j ∈ (SAf : Set ℕ)
  · refine ⟨SBf, mem_sharedL.mpr (Or.inr rfl), Set.disjoint_singleton_left.mpr ?_⟩
    simp only [SAf, SBf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA ⊢
    omega
  · exact ⟨SAf, mem_sharedL.mpr (Or.inl rfl), Set.disjoint_singleton_left.mpr hA⟩

theorem card_floor_sdiff_SA : (Finset.Icc 1 26 \ SAf).card = 20 := by decide
theorem card_floor_sdiff_SB : (Finset.Icc 1 26 \ SBf).card = 20 := by decide

theorem floor_eq : floor = ((Finset.Icc 1 26 : Finset ℕ) : Set ℕ) := by
  ext x; simp [floor]

theorem card_floor : floor.ncard = 26 := by rw [floor_eq, Set.ncard_coe_finset]; rfl

theorem floor_totals (c : ℕ) :
    {n | ∃ P ∈ clearCompat (sharedL F Reach.G) {P | P ⊆ floor ∧ P.ncard ≤ c}, P.ncard = n} =
      {n | n ≤ c ∧ n ≤ 20} := by
  have hA : (floor \ (SAf : Set ℕ)).ncard = 20 := by
    rw [floor_eq, ← Finset.coe_sdiff, Set.ncard_coe_finset, card_floor_sdiff_SA]
  have hB : (floor \ (SBf : Set ℕ)).ncard = 20 := by
    rw [floor_eq, ← Finset.coe_sdiff, Set.ncard_coe_finset, card_floor_sdiff_SB]
  rw [clear_totals (U := floor) (Set.finite_Icc 1 26)]
  ext n
  refine and_congr_right fun _ => ⟨?_, fun hn => ⟨SAf, mem_sharedL.2 (.inl rfl), by rwa [hA]⟩⟩
  rintro ⟨S, hS, hn⟩
  rcases mem_sharedL.1 hS with rfl | rfl
  · rwa [hA] at hn
  · rwa [hB] at hn

theorem floor_totals_unchanged_iff (c : ℕ) :
    {n | ∃ P ∈ clearCompat (sharedL F Reach.G) {P | P ⊆ floor ∧ P.ncard ≤ c}, P.ncard = n} =
      {n | ∃ P ∈ {P | P ⊆ floor ∧ P.ncard ≤ c}, P.ncard = n} ↔ c ≤ 20 := by
  have hprior := clear_totals (U := floor) (Set.finite_Icc 1 26) {∅} c
  simp only [clearCompat, Set.mem_singleton_iff, exists_eq_left, Set.disjoint_empty, and_true, Set.sdiff_empty,
    card_floor, Set.setOf_mem_eq] at hprior
  rw [hprior, floor_totals]
  simp only [Set.ext_iff, Set.mem_setOf_eq]
  refine ⟨fun h => ?_, fun h n => by omega⟩
  by_contra hc
  have := h 21
  omega

theorem shared_totals :
    {n | ∃ P ∈ clearCompat (sharedL F Reach.G) floorPatterns, P.ncard = n} = Set.Iic 20 := by
  have h : floorPatterns = {P | P ⊆ floor ∧ P.ncard ≤ 26} := Set.ext fun P =>
    ⟨fun h => ⟨h, card_floor ▸ Set.ncard_le_ncard h (Set.finite_Icc 1 26)⟩, fun h => h.1⟩
  rw [h, floor_totals]
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_Iic]
  omega

theorem shared_joists :
    {j | ∃ P ∈ clearCompat (sharedL F Reach.G) floorPatterns, j ∈ P} = floor := by
  ext j
  constructor
  · rintro ⟨P, hP, hj⟩
    exact hP.1 hj
  · intro hj
    exact shared_every_joist_possible hj

/-! ### Unchanged single joists and totals -/

/-- Patterns of joists 1..26 with at most 20 affected. -/
def P20 : Set (Set ℕ) := {P | P ⊆ floor ∧ P.ncard ≤ 20}

theorem P20_subset : P20 ⊆ floorPatterns := fun _ hP => hP.1

theorem clearCompat_P20 :
    clearCompat (sharedL F Reach.G) P20 = clearCompat (sharedL F Reach.G) floorPatterns := by
  ext P
  constructor
  · rintro ⟨hP, hS⟩
    exact ⟨hP.1, hS⟩
  · intro h
    exact ⟨⟨h.1, shared_totals.subset ⟨P, h, rfl⟩⟩, h.2⟩

theorem P20_same_joists :
    {j | ∃ P ∈ clearCompat (sharedL F Reach.G) P20, j ∈ P} = {j | ∃ P ∈ P20, j ∈ P} := by
  rw [clearCompat_P20, shared_joists]
  ext j
  constructor
  · intro hj
    refine ⟨{j}, ⟨Set.singleton_subset_iff.mpr hj, ?_⟩, rfl⟩
    rw [Set.ncard_singleton]; norm_num
  · rintro ⟨P, hP, hj⟩
    exact hP.1 hj

theorem P20_excluded_but_admitted :
    Excluded (sharedL F Reach.G) P20 Q4 ∧ ∃ P ∈ P20, Q4 P := by
  refine ⟨excluded_mono subset_rfl P20_subset shared_excludes_Q4, ?_⟩
  refine ⟨((({1, 2, 3, 4} : Finset ℕ)) : Set ℕ), ⟨?_, ?_⟩, 1, le_rfl, by norm_num, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    simp only [floor, Set.mem_Icc]
    omega
  · rw [Set.ncard_coe_finset]; decide
  · intro x hx
    simp only [window, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega

theorem unchanged_marginals_and_totals :
    {j | ∃ P ∈ clearCompat (sharedL F Reach.G) P20, j ∈ P} = {j | ∃ P ∈ P20, j ∈ P} ∧
    {n | ∃ P ∈ clearCompat (sharedL F Reach.G) P20, P.ncard = n} = {n | ∃ P ∈ P20, P.ncard = n} ∧
    Excluded (sharedL F Reach.G) P20 Q4 ∧ ∃ P ∈ P20, Q4 P :=
  ⟨P20_same_joists, (floor_totals_unchanged_iff 20).2 le_rfl, P20_excluded_but_admitted⟩

/-! ## Positive readings do not settle a run -/

theorem SA_no_run : ¬ Q4 (SAf : Set ℕ) := by
  rintro ⟨k, -, -, hw⟩
  have h0 := hw (show k ∈ window k by simp [window])
  have h1 := hw (show k + 1 ∈ window k by simp [window])
  simp only [SAf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h0 h1
  omega

theorem positives_do_not_settle :
    ((SAf : Set ℕ) ∪ {4, 5, 6}) ∈ floorPatterns ∧ (SAf : Set ℕ) ∈ floorPatterns ∧
      ((SAf : Set ℕ) ∪ {4, 5, 6}) ∩ (F A ∪ Reach.G A) = F A ∪ Reach.G A ∧
      (SAf : Set ℕ) ∩ (F A ∪ Reach.G A) = F A ∪ Reach.G A ∧
      Q4 ((SAf : Set ℕ) ∪ {4, 5, 6}) ∧ ¬ Q4 (SAf : Set ℕ) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨3, by norm_num, by norm_num, ?_⟩, SA_no_run⟩
  · intro x hx
    simp only [SAf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_union] at hx
    simp only [floor, Set.mem_Icc]
    omega
  · intro x hx
    simp only [SAf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    simp only [floor, Set.mem_Icc]
    omega
  · rw [FG_A]; exact Set.inter_eq_right.mpr Set.subset_union_left
  · rw [FG_A]; exact Set.inter_self _
  · intro x hx
    simp only [window, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [SAf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_union]
    omega

end Cascade.Inspection.Reach
