import Mathlib

/-!
# Inspection reach: what all-clear readings exclude

Self-contained (Mathlib only). Positions `α`; a pattern is a set `P : Set α` of affected
positions; `Adm : Set (Set α)` is the admitted class of patterns; an inspection has a set
`L : Set (Set α)` of possible examined sets (one per possible placement of the reference).
Detection is exact and every reading is clear, so a pattern is compatible with the readings
iff it is admitted and disjoint from at least one possible examined set.
-/

namespace Inspection.Reach

open Set

variable {α : Type*}

/-! ## 1. Compatibility and exclusion -/

/-- Patterns compatible with all-clear readings: admitted, and disjoint from some possible
examined set. -/
def clearCompat (L Adm : Set (Set α)) : Set (Set α) :=
  {P | P ∈ Adm ∧ ∃ S ∈ L, Disjoint P S}

/-- `Q` is excluded by all-clear readings when no compatible pattern satisfies `Q`. -/
def Excluded (L Adm : Set (Set α)) (Q : Set α → Prop) : Prop :=
  ∀ P ∈ clearCompat L Adm, ¬ Q P

/-- Exclusion holds iff every possible examined set hits every admitted `Q`-pattern. -/
theorem excluded_iff_hits {L Adm : Set (Set α)} {Q : Set α → Prop} :
    Excluded L Adm Q ↔ ∀ S ∈ L, ∀ P ∈ Adm, Q P → (P ∩ S).Nonempty := by
  constructor
  · intro h S hS P hP hQ
    by_contra hne
    exact h P ⟨hP, S, hS, by rwa [← Set.not_disjoint_iff_nonempty_inter, not_not] at hne⟩ hQ
  · rintro h P ⟨hP, S, hS, hd⟩ hQ
    exact Set.not_disjoint_iff_nonempty_inter.mpr (h S hS P hP hQ) hd

/-- Witness form. If every member of `W` is an admitted `Q`-pattern and every `Q`-pattern
contains a member of `W` (e.g. `W` = minimal witnesses, such as windows), then exclusion holds
iff every possible examined set meets every member of `W`. (With `Adm = univ` this is the
upward-closed case: the two hypotheses make `Q` upward closed, see `upward_of_witnesses`.) -/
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

/-- The upward-closed corollary with all patterns admitted. -/
theorem excluded_univ_iff_meets_witnesses {L W : Set (Set α)} {Q : Set α → Prop}
    (hWQ : ∀ w ∈ W, Q w) (hQW : ∀ P, Q P → ∃ w ∈ W, w ⊆ P) :
    Excluded L Set.univ Q ↔ ∀ S ∈ L, ∀ w ∈ W, (w ∩ S).Nonempty :=
  excluded_iff_meets_witnesses (Set.subset_univ W) hWQ hQW

/-- A property "contains some member of `W`" is upward closed. -/
theorem upward_of_witnesses {W : Set (Set α)} {P P' : Set α}
    (hP : ∃ w ∈ W, w ⊆ P) (h : P ⊆ P') : ∃ w ∈ W, w ⊆ P' := by
  obtain ⟨w, hw, hwP⟩ := hP
  exact ⟨w, hw, hwP.trans h⟩

/-! ## 2. Monotonicity; shared versus separate reference -/

/-- Fewer possible placements can only exclude more. -/
theorem excluded_mono_L {L L' Adm : Set (Set α)} {Q : Set α → Prop}
    (hLL : L ⊆ L') (h : Excluded L' Adm Q) : Excluded L Adm Q :=
  fun P ⟨hP, S, hS, hd⟩ => h P ⟨hP, S, hLL hS, hd⟩

/-- A narrower admitted class can only exclude more. -/
theorem excluded_mono_Adm {L Adm Adm' : Set (Set α)} {Q : Set α → Prop}
    (hAdm : Adm ⊆ Adm') (h : Excluded L Adm' Q) : Excluded L Adm Q :=
  fun P ⟨hP, S, hS, hd⟩ => h P ⟨hAdm hP, S, hS, hd⟩

section Passes
variable {M : Type*}

/-- Two passes sharing one reference placement `m`. -/
def sharedL (F G : M → Set α) : Set (Set α) := Set.range fun m => F m ∪ G m

/-- Two passes with separately placed references `m`, `m'`. -/
def sepL (F G : M → Set α) : Set (Set α) := Set.range fun p : M × M => F p.1 ∪ G p.2

theorem sharedL_subset_sepL (F G : M → Set α) : sharedL F G ⊆ sepL F G := by
  rintro _ ⟨m, rfl⟩
  exact ⟨(m, m), rfl⟩

theorem excluded_shared_of_sep {F G : M → Set α} {Adm : Set (Set α)} {Q : Set α → Prop}
    (h : Excluded (sepL F G) Adm Q) : Excluded (sharedL F G) Adm Q :=
  excluded_mono_L (sharedL_subset_sepL F G) h

end Passes

/-! ## 4. Clear readings never locate the reference -/

/-- Placements (indexed by `ι`, examined set `e i`) consistent with all-clear readings for
some admitted pattern. -/
def consistentPlacements {ι : Type*} (Adm : Set (Set α)) (e : ι → Set α) : Set ι :=
  {i | ∃ P ∈ Adm, Disjoint P (e i)}

/-- If the empty pattern is admitted, all-clear readings rule out no placement. -/
theorem consistentPlacements_eq_univ {ι : Type*} {Adm : Set (Set α)} (h0 : (∅ : Set α) ∈ Adm)
    (e : ι → Set α) : consistentPlacements Adm e = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨∅, h0, Set.empty_disjoint _⟩

/-- Same, phrased on `L`: every possible examined set is cleared by some compatible pattern. -/
theorem clear_rules_out_no_set {L Adm : Set (Set α)} (h0 : (∅ : Set α) ∈ Adm) :
    ∀ S ∈ L, ∃ P ∈ clearCompat L Adm, Disjoint P S :=
  fun S hS => ⟨∅, ⟨h0, S, hS, Set.empty_disjoint S⟩, Set.empty_disjoint S⟩

theorem shared_placements_all_consistent {M : Type*} {Adm : Set (Set α)}
    (h0 : (∅ : Set α) ∈ Adm) (F G : M → Set α) :
    consistentPlacements Adm (fun m => F m ∪ G m) = Set.univ :=
  consistentPlacements_eq_univ h0 _

theorem sep_placements_all_consistent {M : Type*} {Adm : Set (Set α)}
    (h0 : (∅ : Set α) ∈ Adm) (F G : M → Set α) :
    consistentPlacements Adm (fun p : M × M => F p.1 ∪ G p.2) = Set.univ :=
  consistentPlacements_eq_univ h0 _

/-! ## 6. Pattern-dependent access -/

/-- Compatibility when the possible examined sets depend on the pattern. -/
def depCompat (Adm : Set (Set α)) (S : Set α → Set (Set α)) : Set (Set α) :=
  {P | P ∈ Adm ∧ ∃ s ∈ S P, Disjoint P s}

/-- With pattern-independent access, `depCompat` is `clearCompat`. -/
theorem depCompat_const (L Adm : Set (Set α)) :
    depCompat Adm (fun _ => L) = clearCompat L Adm :=
  rfl

/-- If for every admitted pattern some possible examination avoids it, every admitted pattern
is compatible with all-clear. -/
theorem depCompat_eq_self {Adm : Set (Set α)} {S : Set α → Set (Set α)}
    (h : ∀ P ∈ Adm, ∃ s ∈ S P, Disjoint P s) : depCompat Adm S = Adm := by
  ext P
  exact ⟨fun hP => hP.1, fun hP => ⟨hP, h P hP⟩⟩

/-- Affected places cannot be reached (`S P ∩ P = ∅` for all `P`): all-clear is compatible
with every admitted pattern. -/
theorem depCompat_unreachable (Adm : Set (Set α)) (S : Set α → Set α)
    (h : ∀ P, S P ∩ P = ∅) : depCompat Adm (fun P => {S P}) = Adm :=
  depCompat_eq_self fun P _ =>
    ⟨S P, rfl, Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.inter_comm]; exact h P)⟩

/-- ... so `Q` is excluded only if `Adm` already excludes it. -/
theorem dep_excluded_iff_unreachable (Adm : Set (Set α)) (S : Set α → Set α)
    (h : ∀ P, S P ∩ P = ∅) (Q : Set α → Prop) :
    (∀ P ∈ depCompat Adm (fun P => {S P}), ¬ Q P) ↔ ∀ P ∈ Adm, ¬ Q P := by
  rw [depCompat_unreachable Adm S h]

/-! ## 8. The load of a restriction -/

/-- Patterns removed by restricting `Adm₀` to `Adm` that would otherwise be compatible
`Q`-patterns. -/
def loadSet (L Adm₀ Adm : Set (Set α)) (Q : Set α → Prop) : Set (Set α) :=
  {P | P ∈ Adm₀ \ Adm ∧ ∃ S ∈ L, Disjoint P S ∧ Q P}

/-- If `Q` is excluded under the restriction `Adm`, it is excluded under `Adm₀` iff the load
is empty. (The inclusion `Adm ⊆ Adm₀` is not needed.) -/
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

/-- The restriction that removes exactly the compatible `Q`-patterns. -/
def trivialRestriction (L Adm₀ : Set (Set α)) (Q : Set α → Prop) : Set (Set α) :=
  Adm₀ \ {P | (∃ S ∈ L, Disjoint P S) ∧ Q P}

/-- Trivial warrant: for any `L`, `Adm₀`, `Q`, some restriction of `Adm₀` excludes `Q`. -/
theorem trivialRestriction_excludes (L Adm₀ : Set (Set α)) (Q : Set α → Prop) :
    Excluded L (trivialRestriction L Adm₀ Q) Q := by
  intro P hPc hQ
  obtain ⟨⟨_, hn⟩, S, hS, hd⟩ := hPc
  exact hn ⟨⟨S, hS, hd⟩, hQ⟩

theorem trivialRestriction_subset (L Adm₀ : Set (Set α)) (Q : Set α → Prop) :
    trivialRestriction L Adm₀ Q ⊆ Adm₀ := Set.sdiff_subset

/-- Its load is exactly the set of compatible `Q`-patterns of `Adm₀`. -/
theorem loadSet_trivialRestriction (L Adm₀ : Set (Set α)) (Q : Set α → Prop) :
    loadSet L Adm₀ (trivialRestriction L Adm₀ Q) Q = {P | P ∈ clearCompat L Adm₀ ∧ Q P} := by
  ext P
  constructor
  · rintro ⟨⟨hP0, _⟩, S, hS, hd, hQ⟩
    exact ⟨⟨hP0, S, hS, hd⟩, hQ⟩
  · rintro ⟨⟨hP0, S, hS, hd⟩, hQ⟩
    exact ⟨⟨hP0, fun hP => hP.2 ⟨⟨S, hS, hd⟩, hQ⟩⟩, S, hS, hd, hQ⟩

/-! ## 7. Response threshold over finite time -/

section Threshold
variable {β : Type*} [DecidableEq β]

/-- A watch `W` detects event set `E` at threshold `τ`. -/
def Detects (τ : ℕ) (W E : Finset β) : Prop := τ ≤ (E ∩ W).card

/-- Events of the admitted class `Ev` compatible with every watch in `Ws` staying quiet. -/
def quietCompat (τ : ℕ) (Ws : Finset (Finset β)) (Ev : Set (Finset β)) : Set (Finset β) :=
  {E | E ∈ Ev ∧ ∀ W ∈ Ws, ¬ Detects τ W E}

/-- The right criterion: all-quiet excludes `Ev` iff every admitted event is detected by some
watch. -/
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

/-- At threshold 1 the criterion is: every admitted event meets the union of the watches. -/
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

/-- For any positive threshold, exclusion implies that every admitted event meets the union
(the converse fails, `threshold_union_counterexample`). -/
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

/-- Two watches covering an interval that contains the event, neither of which detects it at
threshold 2. -/
theorem threshold_two_watches :
    (({0, 1} : Finset ℕ) ∪ {2, 3} = Finset.range 4) ∧ ({1, 2} : Finset ℕ) ⊆ Finset.range 4 ∧
      ¬ Detects 2 ({0, 1} : Finset ℕ) {1, 2} ∧ ¬ Detects 2 ({2, 3} : Finset ℕ) {1, 2} := by
  unfold Detects
  decide

/-- Meeting (even being contained in) the union of the watches does not suffice for exclusion
at threshold 2. -/
theorem threshold_union_counterexample :
    (∀ E ∈ ({({1, 2} : Finset ℕ)} : Set (Finset ℕ)),
        E ⊆ (({{0, 1}, {2, 3}} : Finset (Finset ℕ)).biUnion id) ∧
        (E ∩ (({{0, 1}, {2, 3}} : Finset (Finset ℕ)).biUnion id)).Nonempty) ∧
      quietCompat 2 ({{0, 1}, {2, 3}} : Finset (Finset ℕ)) {({1, 2} : Finset ℕ)} ≠ ∅ := by
  refine ⟨?_, ?_⟩
  · intro E hE
    rw [Set.mem_singleton_iff] at hE
    subst hE
    decide
  · rw [Ne, quiet_excludes_iff]
    intro h
    obtain ⟨W, hW, hd⟩ := h {1, 2} rfl
    unfold Detects at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl <;> revert hd <;> decide

/-! ## 3, 5. The floor: joists 1..26 -/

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

theorem FG_A : F A ∪ G A = (SAf : Set ℕ) := by
  ext x; simp [F, G, SAf]; omega

theorem FG_B : F B ∪ G B = (SBf : Set ℕ) := by
  ext x; simp [F, G, SBf]; omega

theorem mem_sharedL {S : Set ℕ} :
    S ∈ sharedL F G ↔ S = (SAf : Set ℕ) ∨ S = (SBf : Set ℕ) := by
  constructor
  · rintro ⟨m, rfl⟩
    cases m
    · exact Or.inl FG_A
    · exact Or.inr FG_B
  · rintro (rfl | rfl)
    · exact ⟨A, FG_A⟩
    · exact ⟨B, FG_B⟩

/-- Every window in range meets the shared examined set of placement `A` (by residue). -/
theorem window_meets_SA {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 23) :
    ∃ x ∈ window k, x ∈ (SAf : Set ℕ) := by
  simp only [window, SAf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  omega

/-- Every window in range meets the shared examined set of placement `B` (by residue). -/
theorem window_meets_SB {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 23) :
    ∃ x ∈ window k, x ∈ (SBf : Set ℕ) := by
  simp only [window, SBf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  omega

/-- (3a) Shared mark: all-clear excludes a run of four. -/
theorem shared_excludes_Q4 : Excluded (sharedL F G) floorPatterns Q4 := by
  rw [excluded_iff_hits]
  rintro S hS P - ⟨k, h1, h2, hw⟩
  rcases mem_sharedL.mp hS with rfl | rfl
  · obtain ⟨x, hx, hxS⟩ := window_meets_SA h1 h2
    exact ⟨x, hw hx, hxS⟩
  · obtain ⟨x, hx, hxS⟩ := window_meets_SB h1 h2
    exact ⟨x, hw hx, hxS⟩

/-- (3b) Separate marks: the run `{4,5,6,7}` is compatible (cleared by `F A ∪ G B`). -/
theorem sep_witness :
    ({4, 5, 6, 7} : Set ℕ) ∈ clearCompat (sepL F G) floorPatterns ∧ Q4 {4, 5, 6, 7} := by
  refine ⟨⟨?_, F A ∪ G B, ⟨(A, B), rfl⟩, ?_⟩, ⟨4, by norm_num, by norm_num, ?_⟩⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [floor, Set.mem_Icc]
    omega
  · rw [Set.disjoint_left]
    intro x hx
    simp only [F, G, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hx ⊢
    omega
  · intro x hx
    simp only [window, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    omega

theorem sep_not_excludes_Q4 : ¬ Excluded (sepL F G) floorPatterns Q4 :=
  fun h => h _ sep_witness.1 sep_witness.2

/-- Shared versus separate reference on the floor: the same two passes, the same readings;
the shared mark excludes a run of four, separate marks do not. -/
theorem shared_vs_sep :
    Excluded (sharedL F G) floorPatterns Q4 ∧ ¬ Excluded (sepL F G) floorPatterns Q4 :=
  ⟨shared_excludes_Q4, sep_not_excludes_Q4⟩

/-- (3c) Under the shared mark every joist lies in some compatible pattern. -/
theorem shared_every_joist_possible {j : ℕ} (hj : j ∈ floor) :
    ∃ P ∈ clearCompat (sharedL F G) floorPatterns, j ∈ P := by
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

/-- (3c) Every total from 0 to 20 is possible under the shared mark. -/
theorem shared_every_total_possible {k : ℕ} (hk : k ≤ 20) :
    ∃ P ∈ clearCompat (sharedL F G) floorPatterns, P.ncard = k := by
  obtain ⟨t, ht, htk⟩ :=
    Finset.exists_subset_card_eq (s := Finset.Icc 1 26 \ SAf) (n := k)
      (by rw [card_floor_sdiff_SA]; exact hk)
  refine ⟨(t : Set ℕ), ⟨?_, SAf, mem_sharedL.mpr (Or.inl rfl), ?_⟩, ?_⟩
  · intro x hx
    have := ht hx
    rw [floor_eq]
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp this).1
  · rw [Finset.disjoint_coe]
    exact Finset.disjoint_of_subset_left ht Finset.sdiff_disjoint
  · rw [Set.ncard_coe_finset, htk]

/-- (3c) No compatible pattern has more than 20 joists (so none of size 21..26). -/
theorem shared_total_le_twenty {P : Set ℕ}
    (hP : P ∈ clearCompat (sharedL F G) floorPatterns) : P.ncard ≤ 20 := by
  obtain ⟨hPf, S, hS, hd⟩ := hP
  have key : ∀ T : Finset ℕ, (Finset.Icc 1 26 \ T).card = 20 → Disjoint P (T : Set ℕ) →
      P.ncard ≤ 20 := by
    intro T hT hdT
    have hsub : P ⊆ ((Finset.Icc 1 26 \ T : Finset ℕ) : Set ℕ) := by
      intro x hx
      rw [Finset.coe_sdiff]
      refine ⟨?_, fun hxT => Set.disjoint_left.mp hdT hx hxT⟩
      have := hPf hx
      rw [floor_eq] at this
      exact this
    calc P.ncard ≤ ((Finset.Icc 1 26 \ T : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = 20 := by rw [Set.ncard_coe_finset, hT]
  rcases mem_sharedL.mp hS with rfl | rfl
  · exact key SAf card_floor_sdiff_SA hd
  · exact key SBf card_floor_sdiff_SB hd

/-- (3c) The set of possible totals under the shared mark is exactly `[0,20]`. -/
theorem shared_totals :
    {n | ∃ P ∈ clearCompat (sharedL F G) floorPatterns, P.ncard = n} = Set.Iic 20 := by
  ext n
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact shared_total_le_twenty hP
  · intro hn
    exact shared_every_total_possible hn

/-- (3c) The set of possible single joists under the shared mark is exactly `[1,26]`. -/
theorem shared_joists :
    {j | ∃ P ∈ clearCompat (sharedL F G) floorPatterns, j ∈ P} = floor := by
  ext j
  constructor
  · rintro ⟨P, hP, hj⟩
    exact hP.1 hj
  · intro hj
    exact shared_every_joist_possible hj

/-! ### (3d) Unchanged marginals and totals -/

/-- Prior: patterns of joists 1..26 with at most 20 affected. -/
def P20 : Set (Set ℕ) := {P | P ⊆ floor ∧ P.ncard ≤ 20}

theorem P20_subset : P20 ⊆ floorPatterns := fun _ hP => hP.1

theorem clearCompat_P20 :
    clearCompat (sharedL F G) P20 = clearCompat (sharedL F G) floorPatterns := by
  ext P
  constructor
  · rintro ⟨hP, hS⟩
    exact ⟨hP.1, hS⟩
  · intro h
    exact ⟨⟨h.1, shared_total_le_twenty h⟩, h.2⟩

/-- (3d) Possible single joists: the same before and after the shared-mark all-clear. -/
theorem P20_same_joists :
    {j | ∃ P ∈ clearCompat (sharedL F G) P20, j ∈ P} = {j | ∃ P ∈ P20, j ∈ P} := by
  rw [clearCompat_P20, shared_joists]
  ext j
  constructor
  · intro hj
    refine ⟨{j}, ⟨Set.singleton_subset_iff.mpr hj, ?_⟩, rfl⟩
    rw [Set.ncard_singleton]; norm_num
  · rintro ⟨P, hP, hj⟩
    exact hP.1 hj

/-- (3d) Possible totals: the same before and after the shared-mark all-clear. -/
theorem P20_same_totals :
    {n | ∃ P ∈ clearCompat (sharedL F G) P20, P.ncard = n} = {n | ∃ P ∈ P20, P.ncard = n} := by
  rw [clearCompat_P20, shared_totals]
  ext n
  constructor
  · intro hn
    obtain ⟨P, hP, hPn⟩ := shared_every_total_possible hn
    exact ⟨P, ⟨hP.1, hPn ▸ hn⟩, hPn⟩
  · rintro ⟨P, hP, rfl⟩
    exact hP.2

/-- (3d) Yet the shared-mark all-clear excludes a run of four, which the prior admits. -/
theorem P20_excluded_but_admitted :
    Excluded (sharedL F G) P20 Q4 ∧ ∃ P ∈ P20, Q4 P := by
  refine ⟨excluded_mono_Adm P20_subset shared_excludes_Q4, ?_⟩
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

/-- The full (3d) package. -/
theorem unchanged_marginals_and_totals :
    {j | ∃ P ∈ clearCompat (sharedL F G) P20, j ∈ P} = {j | ∃ P ∈ P20, j ∈ P} ∧
    {n | ∃ P ∈ clearCompat (sharedL F G) P20, P.ncard = n} = {n | ∃ P ∈ P20, P.ncard = n} ∧
    Excluded (sharedL F G) P20 Q4 ∧ ∃ P ∈ P20, Q4 P :=
  ⟨P20_same_joists, P20_same_totals, P20_excluded_but_admitted⟩

/-! ## 5. Positive readings do not settle a run -/

theorem SA_no_run : ¬ Q4 (SAf : Set ℕ) := by
  rintro ⟨k, -, -, hw⟩
  have h0 := hw (show k ∈ window k by simp [window])
  have h1 := hw (show k + 1 ∈ window k by simp [window])
  simp only [SAf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h0 h1
  omega

/-- Under shared placement `A`, "all six positive" (identical readings: `P ∩ SA = SA`) is
produced by a pattern with a run of four and by one without. -/
theorem positives_do_not_settle :
    ((SAf : Set ℕ) ∪ {4, 5, 6}) ∈ floorPatterns ∧ (SAf : Set ℕ) ∈ floorPatterns ∧
      ((SAf : Set ℕ) ∪ {4, 5, 6}) ∩ (F A ∪ G A) = F A ∪ G A ∧
      (SAf : Set ℕ) ∩ (F A ∪ G A) = F A ∪ G A ∧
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

end Inspection.Reach
