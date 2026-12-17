import Inquiry.Resolution
import Organization.Incidence
import Mathlib.Data.Set.Card
import Cascade.Observation

/-!
# B004 — mention-some issues, the incidence polarity, obstructions and witness size

Research Lean (not adopted), commission B004, participant formalizer-1, against Cascade 1.0.1.

A response relation `R : M → A → Prop` says which responses are acceptable in which situations.
Everything is stated with the adopted `Inquiry.Resolution.mentionSome`, `partIssue`, `IsIssue`,
`Pms`, and `Organization.Incidence.up`, `exImg`, `fib`, `wholesOf`.

New notions introduced here (the release lacks them):
* `IsObstruction I S` : `S ∉ I` and every proper subset of `S` is in `I` (a minimal non-resolving
  state);
* `PairwiseWitnessed I` : every state all of whose pairs resolve, resolves.
-/

namespace B004.OverlapResolution

open Inquiry.Resolution Organization.Incidence

/-! ## A. Bridge and polarity -/

section Bridge

variable {M A : Type} (R : M → A → Prop)

/-- **A1.** A state resolves the mention-some issue iff some response is acceptable throughout it. -/
theorem mem_mentionSome_iff_up_nonempty (Γ : Set M) :
    Γ ∈ mentionSome R ↔ (up R Γ).Nonempty :=
  ⟨fun ⟨b, hb⟩ => ⟨b, fun m hm => hb m hm⟩, fun ⟨b, hb⟩ => ⟨b, fun _ hm => hb hm⟩⟩

/-- `up` is the intersection of the response sets of the members. -/
theorem up_eq_iInter (Γ : Set M) : up R Γ = ⋂ m ∈ Γ, wholesOf R m := by
  ext a
  simp only [up, fib, wholesOf, Set.mem_iInter, Set.mem_setOf_eq, Set.subset_def]

/-- **A2.** `up R` is antitone. -/
theorem up_antitone {Γ Δ : Set M} (h : Γ ⊆ Δ) : up R Δ ⊆ up R Γ :=
  fun _ ha => h.trans ha

/-- **A2.** `exImg R` is monotone. -/
theorem exImg_mono {Γ Δ : Set M} (h : Γ ⊆ Δ) : exImg R Γ ⊆ exImg R Δ :=
  fun _ ⟨m, hm, hr⟩ => ⟨m, h hm, hr⟩

/-- **A2.** On a nonempty state, every response acceptable throughout is acceptable somewhere. -/
theorem up_subset_exImg {Γ : Set M} (hΓ : Γ.Nonempty) : up R Γ ⊆ exImg R Γ :=
  fun _ ha => let ⟨m, hm⟩ := hΓ; ⟨m, hm, ha hm⟩

/-- Non-emptiness is needed in A2: at the empty state `up` is everything, `exImg` is empty. -/
theorem up_empty_not_subset_exImg [Nonempty A] : ¬ up R (∅ : Set M) ⊆ exImg R ∅ := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨m, hm, -⟩ := h (show a ∈ up R ∅ from Set.empty_subset _)
  exact hm

/-- **A3.** The empty state resolves iff there is a response at all. -/
theorem empty_mem_mentionSome_iff : (∅ : Set M) ∈ mentionSome R ↔ Nonempty A :=
  ⟨fun ⟨b, _⟩ => ⟨b⟩, fun ⟨b⟩ => ⟨b, fun _ h => h.elim⟩⟩

/-- **A3.** A singleton resolves iff the situation has an acceptable response. -/
theorem singleton_mem_mentionSome_iff (w : M) :
    ({w} : Set M) ∈ mentionSome R ↔ ∃ a, R w a :=
  ⟨fun ⟨b, hb⟩ => ⟨b, hb w rfl⟩,
   fun ⟨b, hb⟩ => ⟨b, fun v hv => by rw [Set.mem_singleton_iff.1 hv]; exact hb⟩⟩

/-- A pair resolves iff the two situations share an acceptable response. -/
theorem pair_mem_mentionSome_iff (x y : M) :
    ({x, y} : Set M) ∈ mentionSome R ↔ ∃ b, R x b ∧ R y b :=
  ⟨fun ⟨b, hb⟩ => ⟨b, hb x (by simp), hb y (by simp)⟩,
   fun ⟨b, hx, hy⟩ => ⟨b, fun w hw => by rcases hw with rfl | rfl; exacts [hx, hy]⟩⟩

/-- **A3.** Mention-some issues are always downward closed. -/
theorem mentionSome_down : ∀ s t : Set M, t ⊆ s → s ∈ mentionSome R → t ∈ mentionSome R :=
  fun _ _ h ⟨b, hb⟩ => ⟨b, fun w hw => hb w (h hw)⟩

/-- **A3.** `mentionSome R` is an issue iff there is a response and every situation has one. -/
theorem isIssue_mentionSome_iff :
    IsIssue (mentionSome R) ↔ Nonempty A ∧ ∀ w, ∃ a, R w a :=
  ⟨fun h => ⟨(empty_mem_mentionSome_iff R).1 h.empty_mem,
      fun w => (singleton_mem_mentionSome_iff R w).1 (h.cover w)⟩,
   fun ⟨hA, hw⟩ => ⟨(empty_mem_mentionSome_iff R).2 hA, mentionSome_down R,
      fun w => (singleton_mem_mentionSome_iff R w).2 (hw w)⟩⟩

/-- **A4.** The mention-some issue of the graph of `q` is the partition issue of `q`. -/
theorem mentionSome_graph (q : M → A) : mentionSome (fun m a => q m = a) = partIssue q := rfl

/-- The existential image of the graph is the image. -/
theorem exImg_graph (q : M → A) (Γ : Set M) : exImg (fun m a => q m = a) Γ = q '' Γ := by
  ext a; simp [exImg]

/-- **A4.** On a nonempty state, the graph's `up` is nonempty iff its existential image is a
subsingleton (the state leaves at most one answer). -/
theorem graph_up_nonempty_iff_subsingleton (q : M → A) {Γ : Set M} (hΓ : Γ.Nonempty) :
    (up (fun m a => q m = a) Γ).Nonempty ↔ (exImg (fun m a => q m = a) Γ).Subsingleton := by
  constructor
  · rintro ⟨a, ha⟩ _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩
    exact (ha hm).trans (ha hm').symm
  · intro h
    obtain ⟨m, hm⟩ := hΓ
    exact ⟨q m, fun m' hm' => h ⟨m', hm', rfl⟩ ⟨m, hm, rfl⟩⟩

/-- **A4, singleton-field form.** On a nonempty state, the graph's `up` is nonempty iff the
existential image is a singleton; and then `up` equals that image. -/
theorem graph_up_nonempty_iff_singleton (q : M → A) {Γ : Set M} (hΓ : Γ.Nonempty) :
    (up (fun m a => q m = a) Γ).Nonempty ↔ ∃ a, exImg (fun m a => q m = a) Γ = {a} := by
  rw [graph_up_nonempty_iff_subsingleton q hΓ]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := hΓ
    exact ⟨q m, h.eq_singleton_of_mem ⟨m, hm, rfl⟩⟩
  · rintro ⟨a, ha⟩; rw [ha]; exact Set.subsingleton_singleton

theorem graph_up_eq_exImg (q : M → A) {Γ : Set M} (hΓ : Γ.Nonempty)
    (h : (up (fun m a => q m = a) Γ).Nonempty) :
    up (fun m a => q m = a) Γ = exImg (fun m a => q m = a) Γ := by
  apply Set.Subset.antisymm (up_subset_exImg _ hΓ)
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨a, ha⟩ := h
  intro m' hm'
  exact (ha hm').trans (ha hm).symm

end Bridge

/-! ## B. Universality: what the issue forgets -/

section Universality

variable {W : Type}

/-- **B.** Every downward-closed issue is the mention-some issue of membership, with the resolving
states themselves as responses.  (Neither `∅ ∈ I` nor covering is needed: if `I` is empty the
response type `↥I` is empty and so is the mention-some issue.) -/
theorem eq_mentionSome_mem (I : Issue W) (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) :
    I = mentionSome (fun (w : W) (s : I) => w ∈ s.1) := by
  ext s
  constructor
  · intro hs; exact ⟨⟨s, hs⟩, fun w hw => hw⟩
  · rintro ⟨⟨b, hb⟩, h⟩; exact hdown b s (fun w hw => h w hw) hb

/-- **B.** An issue is a mention-some issue (for some response type) iff it is downward closed. -/
theorem exists_mentionSome_iff_down (I : Issue W) :
    (∃ (B : Type) (R : W → B → Prop), I = mentionSome R) ↔
      ∀ s t, t ⊆ s → s ∈ I → t ∈ I := by
  constructor
  · rintro ⟨B, R, rfl⟩; exact mentionSome_down R
  · intro h; exact ⟨I, _, eq_mentionSome_mem I h⟩

/-- **B.** Every `IsIssue` is a mention-some issue. -/
theorem IsIssue.eq_mentionSome {I : Issue W} (hI : IsIssue I) :
    I = mentionSome (fun (w : W) (s : I) => w ∈ s.1) :=
  eq_mentionSome_mem I hI.down

/-- **B.** `mentionSome R` is the downward closure of the fibres `fib R a`. -/
theorem mentionSome_eq_downClosure_fib {A : Type} (R : W → A → Prop) :
    mentionSome R = {s | ∃ t ∈ Set.range (fib R), s ⊆ t} := by
  ext s
  exact ⟨fun ⟨b, hb⟩ => ⟨fib R b, ⟨b, rfl⟩, fun m hm => hb m hm⟩,
    fun ⟨_, ⟨b, hb⟩, h⟩ => ⟨b, fun m hm => by rw [← hb] at h; exact h hm⟩⟩

/-- Two response relations on one situation and two responses: every response works, or only `0`. -/
def Rall : Fin 1 → Fin 2 → Prop := fun _ _ => True
def Rzero : Fin 1 → Fin 2 → Prop := fun _ b => b = 0

/-- **B.** The issue forgets which and how many responses work: different relations, the same
mention-some issue, different up-sets at the whole family. -/
theorem issue_forgets_responses :
    Rall ≠ Rzero ∧ mentionSome Rall = mentionSome Rzero ∧
      up Rall Set.univ = Set.univ ∧ up Rzero Set.univ = {0} := by
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · have := congrFun (congrFun h 0) 1
    simp [Rall, Rzero] at this
  · ext s
    exact ⟨fun _ => ⟨0, fun _ _ => rfl⟩, fun _ => ⟨0, fun _ _ => trivial⟩⟩
  · ext a; exact ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  · ext a
    simp only [up, fib, Rzero, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h; exact h (Set.mem_univ 0)
    · intro h _ _; exact h

end Universality

/-! ## C. Obstructions -/

section Obstruction

variable {W : Type}

/-- `S` is an **obstruction** of `I`: it does not resolve, but every proper subset does. -/
def IsObstruction (I : Issue W) (S : Set W) : Prop := S ∉ I ∧ ∀ T, T ⊂ S → T ∈ I

/-- A finite non-resolving state contains an obstruction.  The finiteness is on the state, not on
the situation type, and no downward closure is needed: take a non-member of least size. -/
theorem exists_obstruction_of_not_mem {I : Issue W} {Γ : Set W} (hfin : Γ.Finite) (hΓ : Γ ∉ I) :
    ∃ S ⊆ Γ, IsObstruction I S := by
  have key : ∀ n, ∀ T ⊆ Γ, T.ncard = n → T ∉ I → ∃ S ⊆ T, IsObstruction I S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hTΓ hn hTI
      by_cases h : ∀ U, U ⊂ T → U ∈ I
      · exact ⟨T, subset_rfl, hTI, h⟩
      · push_neg at h
        obtain ⟨U, hUT, hUI⟩ := h
        have hTf : T.Finite := hfin.subset hTΓ
        have hlt : U.ncard < n := hn ▸ Set.ncard_lt_ncard hUT hTf
        obtain ⟨S, hSU, hS⟩ := ih _ hlt U (hUT.subset.trans hTΓ) rfl hUI
        exact ⟨S, hSU.trans hUT.subset, hS⟩
  exact key _ Γ subset_rfl rfl hΓ

/-- **C1.** A downward-closed issue fails at a finite state `Γ` iff `Γ` contains an obstruction. -/
theorem not_mem_iff_exists_obstruction {I : Issue W}
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ : Set W} (hfin : Γ.Finite) :
    Γ ∉ I ↔ ∃ S ⊆ Γ, IsObstruction I S :=
  ⟨exists_obstruction_of_not_mem hfin, fun ⟨S, hSΓ, hSI, _⟩ hΓ => hSI (hdown Γ S hSΓ hΓ)⟩

/-- Finiteness is needed in C1: the finite subsets of `ℕ` form a downward-closed issue that fails at
`univ` yet has no obstruction at all. -/
theorem finiteSets_no_obstruction :
    (∀ s t : Set ℕ, t ⊆ s → s ∈ {s : Set ℕ | s.Finite} → t ∈ {s : Set ℕ | s.Finite}) ∧
    (Set.univ : Set ℕ) ∉ {s : Set ℕ | s.Finite} ∧
    ¬ ∃ S, IsObstruction {s : Set ℕ | s.Finite} S := by
  refine ⟨fun s t h hs => Set.Finite.subset hs h, Set.infinite_univ, ?_⟩
  rintro ⟨S, hS, hsub⟩
  have hSi : S.Infinite := hS
  obtain ⟨x, hx⟩ := hSi.nonempty
  have : (S \ {x}).Finite := hsub _ (Set.sdiff_singleton_ssubset.2 hx)
  exact hSi.sdiff (Set.finite_singleton x) this

/-- **C2.** For any family of cells (no covering needed), every cell of `Γ` resolves iff no
obstruction inside `Γ` lies within a single cell. -/
theorem cells_resolve_iff [Finite W] {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {ι : Type} (C : ι → Set W) (Γ : Set W) :
    (∀ i, Γ ∩ C i ∈ I) ↔ ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ∃ i, S ⊆ C i := by
  constructor
  · rintro h ⟨S, hSΓ, hS, i, hSi⟩
    exact hS.1 (hdown _ S (Set.subset_inter hSΓ hSi) (h i))
  · intro h i
    by_contra hi
    obtain ⟨S, hS, hob⟩ := exists_obstruction_of_not_mem (Set.toFinite _) hi
    exact h ⟨S, hS.trans Set.inter_subset_left, hob, i, hS.trans Set.inter_subset_right⟩

/-- **C2, outcome-map form.** The cells are the fibres of `o : W → O` restricted to `Γ`. -/
theorem outcome_cells_resolve_iff [Finite W] {O : Type} {I : Issue W}
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (o : W → O) (Γ : Set W) :
    (∀ c, Γ ∩ o ⁻¹' {c} ∈ I) ↔
      ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ∃ c, ∀ w ∈ S, o w = c :=
  cells_resolve_iff hdown (fun c => o ⁻¹' {c}) Γ

/-- **C3, one direction (no hypothesis).** A pair with different answers is an obstruction of the
partition issue. -/
theorem partIssue_pair_obstruction {A : Type} (q : W → A) {x y : W} (hxy : q x ≠ q y) :
    IsObstruction (partIssue q) {x, y} := by
  refine ⟨fun ⟨a, ha⟩ => hxy ((ha x (by simp)).trans (ha y (by simp)).symm), fun T hT => ?_⟩
  by_cases hxT : x ∈ T
  · by_cases hyT : y ∈ T
    · exact absurd (Set.insert_subset hxT (Set.singleton_subset_iff.2 hyT)) hT.2
    · refine ⟨q x, fun w hw => ?_⟩
      rcases hT.1 hw with rfl | rfl
      · rfl
      · exact absurd hw hyT
  · refine ⟨q y, fun w hw => ?_⟩
    rcases hT.1 hw with rfl | rfl
    · exact absurd hw hxT
    · rfl

/-- **C3.** The obstructions of a partition issue are exactly the pairs with different answers.
(`Nonempty A` is needed only for the case `W = A = ∅`; see `partIssue_empty_obstruction`.) -/
theorem partIssue_obstruction_iff {A : Type} [Nonempty A] (q : W → A) (S : Set W) :
    IsObstruction (partIssue q) S ↔ ∃ x y, q x ≠ q y ∧ S = {x, y} := by
  constructor
  · rintro ⟨hS, hsub⟩
    have : ∃ x ∈ S, ∃ y ∈ S, q x ≠ q y := by
      by_contra hc
      push_neg at hc
      apply hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, fun _ h => h.elim⟩
      · exact ⟨q x, fun y hy => (hc x hx y hy).symm⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := this
    refine ⟨x, y, hxy, ?_⟩
    have hpair : ({x, y} : Set W) ⊆ S := Set.insert_subset hx (Set.singleton_subset_iff.2 hy)
    by_contra hne
    obtain ⟨a, ha⟩ := hsub _ (hpair.ssubset_of_ne (Ne.symm hne))
    exact hxy ((ha x (by simp)).trans (ha y (by simp)).symm)
  · rintro ⟨x, y, hxy, rfl⟩
    exact partIssue_pair_obstruction q hxy

/-- Boundary case of C3: with no situations and no answers, `∅` is an obstruction of the
partition issue (it is not a pair). -/
theorem partIssue_empty_obstruction :
    IsObstruction (partIssue (fun e : Empty => e)) ∅ :=
  ⟨fun ⟨a, _⟩ => a.elim, fun T hT => absurd (Set.empty_subset T) hT.2⟩

/-- **C2 + C3.** An outcome map `o` resolves the partition issue of `q` on every cell of `Γ` iff no
pair in `Γ` with different answers has the same outcome. -/
theorem outcome_cells_partIssue_iff [Finite W] {A O : Type} [Nonempty A] (q : W → A) (o : W → O)
    (Γ : Set W) :
    (∀ c, Γ ∩ o ⁻¹' {c} ∈ partIssue q) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, o x = o y → q x = q y := by
  rw [outcome_cells_resolve_iff (I := partIssue q) (mentionSome_down (fun m a => q m = a)) o Γ]
  constructor
  · intro h x hx y hy hxy
    by_contra hq
    refine h ⟨{x, y}, Set.insert_subset hx (Set.singleton_subset_iff.2 hy),
      (partIssue_obstruction_iff q _).2 ⟨x, y, hq, rfl⟩, o x, fun w hw => ?_⟩
    rcases hw with rfl | rfl
    · rfl
    · exact hxy.symm
  · rintro h ⟨S, hSΓ, hS, c, hc⟩
    obtain ⟨x, y, hq, rfl⟩ := (partIssue_obstruction_iff q _).1 hS
    exact hq (h x (hSΓ (by simp)) y (hSΓ (by simp)) ((hc x (by simp)).trans (hc y (by simp)).symm))

/-- Bridge to the adopted `Cascade.Observation.Resolves`: an observation resolves `q` on `Γ` iff each
of its cells in `Γ` resolves the partition issue of `q` (no finiteness needed; `Nonempty A` is needed
only when `W` is empty, where `∅ ∉ partIssue q`). -/
theorem resolves_iff_cells_partIssue {A O : Type} [Nonempty A] (q : W → A) (o : W → O)
    (Γ : Set W) :
    Cascade.Observation.Resolves Γ o q ↔ ∀ c, Γ ∩ o ⁻¹' {c} ∈ partIssue q := by
  constructor
  · intro h c
    rcases (Γ ∩ o ⁻¹' {c}).eq_empty_or_nonempty with he | ⟨m, hm, hmc⟩
    · rw [he]; obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, fun _ h => h.elim⟩
    · refine ⟨q m, fun m' hm' => h m' hm'.1 m hm ?_⟩
      exact (show o m' = c from hm'.2).trans (show o m = c from hmc).symm
  · intro h m hm m' hm' he
    obtain ⟨a, ha⟩ := h (o m)
    exact (ha m ⟨hm, rfl⟩).trans (ha m' ⟨hm', he.symm⟩).symm

/-- **C4.** Obstructions of a mention-some issue: the members have no common response, while every
proper subfamily has one. -/
theorem mentionSome_obstruction_iff {M A : Type} (R : M → A → Prop) (S : Set M) :
    IsObstruction (mentionSome R) S ↔
      (⋂ m ∈ S, wholesOf R m) = ∅ ∧ ∀ T, T ⊂ S → (⋂ m ∈ T, wholesOf R m).Nonempty := by
  simp only [IsObstruction, mem_mentionSome_iff_up_nonempty, up_eq_iInter,
    Set.not_nonempty_iff_eq_empty]

end Obstruction

/-! ## D. Witness size -/

section Witness

variable {W : Type}

/-- Every state all of whose pairs resolve, resolves. -/
def PairwiseWitnessed (I : Issue W) : Prop :=
  ∀ Γ : Set W, (∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set W) ∈ I) → Γ ∈ I

/-- **D1.** Partition issues are pairwise witnessed (given an answer exists). -/
theorem partIssue_pairwiseWitnessed {A : Type} [Nonempty A] (q : W → A) :
    PairwiseWitnessed (partIssue q) := by
  intro Γ h
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, fun _ h => h.elim⟩
  · refine ⟨q x, fun y hy => ?_⟩
    obtain ⟨a, ha⟩ := h x hx y hy
    exact (ha y (by simp)).trans (ha x (by simp)).symm

/-- Boundary case of D1: with no situations and no answers, the partition issue is not pairwise
witnessed (`∅` has no pairs and does not resolve). -/
theorem partIssue_empty_not_pairwiseWitnessed :
    ¬ PairwiseWitnessed (partIssue (fun e : Empty => e)) :=
  fun h => partIssue_empty_obstruction.1 (h ∅ fun _ hx => hx.elim)

instance : DecidableRel Pms := fun w b => by unfold Pms; infer_instance

/-- **D, general.** Over finitely many situations, an issue is pairwise witnessed iff
the empty state resolves and every obstruction has at most two elements (no downward closure is
needed).  The witness size of an issue is the size of its largest obstruction. -/
theorem pairwiseWitnessed_iff [Finite W] {I : Issue W} :
    PairwiseWitnessed I ↔ (∅ : Set W) ∈ I ∧ ∀ S, IsObstruction I S → S.ncard ≤ 2 := by
  constructor
  · intro h
    refine ⟨h ∅ fun _ hx => hx.elim, fun S hS => ?_⟩
    by_contra hlt
    apply hS.1
    refine h S fun x hx y hy => hS.2 _ ?_
    have hpair : ({x, y} : Set W).ncard ≤ 2 :=
      (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])
    refine (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)).ssubset_of_ne fun e => ?_
    rw [e] at hpair
    exact hlt hpair
  · rintro ⟨h0, hS⟩ Γ hpair
    by_contra hΓ
    obtain ⟨S, hSΓ, hob⟩ := exists_obstruction_of_not_mem (Set.toFinite Γ) hΓ
    have hle := hS S hob
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact hob.1 h0
    by_cases hsub : S ⊆ {x}
    · have hSx : S = {x, x} := by
        rw [Set.pair_eq_singleton]
        exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hx)
      exact hob.1 (by rw [hSx]; exact hpair x (hSΓ hx) x (hSΓ hx))
    obtain ⟨y, hy, hyx⟩ := Set.not_subset.1 hsub
    have hxy : x ≠ y := fun e => hyx (e ▸ rfl)
    have hcov : S ⊆ {x, y} := by
      intro z hz
      by_contra hz'
      have hxz : x ≠ z := fun e => hz' (e ▸ Or.inl rfl)
      have hyz : y ≠ z := fun e => hz' (e ▸ Or.inr rfl)
      have h3 : ({x, y, z} : Set W).ncard = 3 := Set.ncard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      have hsub3 : ({x, y, z} : Set W) ⊆ S :=
        Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.2 hz))
      have := Set.ncard_le_ncard hsub3
      omega
    have hSxy : S = {x, y} :=
      Set.Subset.antisymm hcov (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))
    exact hob.1 (by rw [hSxy]; exact hpair x (hSΓ hx) y (hSΓ hy))

/-- **D2.** The adopted mention-some example `Pms` is an issue. -/
theorem isIssue_Pms : IsIssue (mentionSome Pms) :=
  (isIssue_mentionSome_iff Pms).2 ⟨⟨0⟩, by decide⟩

/-- **D2.** `mentionSome Pms` is pairwise witnessed. -/
theorem Pms_pairwiseWitnessed : PairwiseWitnessed (mentionSome Pms) := by
  intro Γ h
  by_cases h0 : (0 : Fin 3) ∈ Γ
  · by_cases h2 : (2 : Fin 3) ∈ Γ
    · exfalso
      obtain ⟨b, hb0, hb2⟩ := (pair_mem_mentionSome_iff Pms 0 2).1 (h 0 h0 2 h2)
      revert b; decide
    · refine ⟨0, fun w hw => ?_⟩
      have hw2 : w ≠ 2 := fun e => h2 (e ▸ hw)
      have key : ∀ w : Fin 3, w ≠ 2 → Pms w 0 := by decide
      exact key w hw2
  · refine ⟨1, fun w hw => ?_⟩
    have hw0 : w ≠ 0 := fun e => h0 (e ▸ hw)
    have key : ∀ w : Fin 3, w ≠ 0 → Pms w 1 := by decide
    exact key w hw0

/-- **D2.** Partition issues are strictly inside the pairwise-witnessed issues: `mentionSome Pms`
is a pairwise-witnessed issue that is no partition issue. -/
theorem pairwiseWitnessed_not_partition :
    ∃ I : Issue (Fin 3), IsIssue I ∧ PairwiseWitnessed I ∧
      ¬ ∃ (A : Type) (f : Fin 3 → A), I = partIssue f :=
  ⟨_, isIssue_Pms, Pms_pairwiseWitnessed, mentionSome_not_partition⟩

/-- The triangle: `Tri m = {m, m+1}`, i.e. `R(0) = {0,1}`, `R(1) = {1,2}`, `R(2) = {2,0}`. -/
def Tri (m a : Fin 3) : Prop := a = m ∨ a = m + 1

instance : DecidableRel Tri := fun m a => by unfold Tri; infer_instance

/-- **D3.** Every two-element (indeed every at-most-two-element) subfamily resolves. -/
theorem Tri_pairs (x y : Fin 3) : ({x, y} : Set (Fin 3)) ∈ mentionSome Tri := by
  rw [pair_mem_mentionSome_iff]; revert x y; decide

/-- **D3.** The whole triangle does not resolve. -/
theorem Tri_univ_not_mem : (Set.univ : Set (Fin 3)) ∉ mentionSome Tri := by
  rintro ⟨b, hb⟩
  have key : ∀ b : Fin 3, ∃ w, ¬ Tri w b := by decide
  obtain ⟨w, hw⟩ := key b
  exact hw (hb w trivial)

/-- **D3.** `univ` is an obstruction of size 3. -/
theorem Tri_univ_obstruction :
    IsObstruction (mentionSome Tri) Set.univ ∧ (Set.univ : Set (Fin 3)).ncard = 3 := by
  refine ⟨⟨Tri_univ_not_mem, fun T hT => ?_⟩, by simp [Set.ncard_univ]⟩
  obtain ⟨z, -, hz⟩ := Set.exists_of_ssubset hT
  have key : ∀ z w : Fin 3, w ≠ z → Tri w (z + 2) := by decide
  exact ⟨z + 2, fun w hw => key z w (fun e => hz (e ▸ hw))⟩

/-- **D3.** `mentionSome Tri` is an issue. -/
theorem isIssue_Tri : IsIssue (mentionSome Tri) :=
  (isIssue_mentionSome_iff Tri).2 ⟨⟨0⟩, fun w => ⟨w, Or.inl rfl⟩⟩

/-- **D3.** `mentionSome Tri` is not pairwise witnessed. -/
theorem Tri_not_pairwiseWitnessed : ¬ PairwiseWitnessed (mentionSome Tri) :=
  fun h => Tri_univ_not_mem (h _ fun x _ y _ => Tri_pairs x y)

/-- **D3, via the general characterization.** The same conclusion from the size-3 obstruction. -/
example : ¬ PairwiseWitnessed (mentionSome Tri) := by
  rw [pairwiseWitnessed_iff]
  rintro ⟨-, h⟩
  have := h _ Tri_univ_obstruction.1
  rw [Tri_univ_obstruction.2] at this
  omega

/-- **D1, via the general characterization** (finite case): every obstruction of a partition issue
is a pair of distinct points. -/
example [Finite W] {A : Type} [Nonempty A] (q : W → A) :
    PairwiseWitnessed (partIssue q) := by
  rw [pairwiseWitnessed_iff (I := partIssue q)]
  refine ⟨⟨Classical.arbitrary A, fun _ h => h.elim⟩, fun S hS => ?_⟩
  obtain ⟨x, y, -, rfl⟩ := (partIssue_obstruction_iff q S).1 hS
  exact (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])

/-- **D4.** Restricting the triangle to `{0,1}` acquires resolution (`up` goes from `∅` to `{1}`)
while the existential image stays `univ`. -/
theorem Tri_progress :
    up Tri Set.univ = ∅ ∧ up Tri {0, 1} = {1} ∧
      exImg Tri {0, 1} = Set.univ ∧ exImg Tri Set.univ = Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Set.eq_empty_iff_forall_notMem.2 fun a ha =>
      Tri_univ_not_mem ⟨a, fun w _ => ha (Set.mem_univ w)⟩
  · ext a
    simp only [up, fib, Set.mem_setOf_eq, Set.insert_subset_iff, Set.singleton_subset_iff,
      Set.mem_singleton_iff]
    revert a; decide
  · ext a
    simp only [exImg, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    revert a; decide
  · ext a
    simp only [exImg, Set.mem_setOf_eq, Set.mem_univ, true_and, iff_true]
    revert a; decide

/-- The identity graph on three situations. -/
def Idg (m a : Fin 3) : Prop := m = a

instance : DecidableRel Idg := fun m a => by unfold Idg; infer_instance

/-- **D4, converse.** Restricting `univ` to `{0,1}` under the identity graph strictly shrinks the
existential image but acquires no resolution (`up` is empty before and after). -/
theorem Idg_shrink_without_progress :
    up Idg Set.univ = ∅ ∧ up Idg {0, 1} = ∅ ∧
      exImg Idg {0, 1} ⊂ exImg Idg Set.univ := by
  refine ⟨?_, ?_, exImg_mono Idg (Set.subset_univ _), ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_
    have key : ∀ a : Fin 3, ¬ ∀ w, Idg w a := by decide
    exact key a fun w => ha (Set.mem_univ w)
  · ext a
    simp only [up, fib, Set.mem_setOf_eq, Set.insert_subset_iff, Set.singleton_subset_iff,
      Set.mem_empty_iff_false, iff_false]
    revert a; decide
  · intro h
    have h2 : (2 : Fin 3) ∈ exImg Idg {0, 1} := h ⟨2, Set.mem_univ _, rfl⟩
    obtain ⟨m, hm, hm2⟩ := h2
    rcases hm with rfl | rfl <;> exact absurd hm2 (by decide)

end Witness

/-! ## The finite subsets of `ℕ`

The example issue used where a finiteness hypothesis is shown to be needed
(`B004.PartitionDecomposition.overlapUnionClosed_not_partition`,
`B005.RestrictionFutures.finIssue_Obs_eq_not_rfut`, `B005.MeetFutures.finIssue_compl`). -/

/-- The finite subsets of `ℕ`. -/
def finIssue : Issue ℕ := {s | s.Finite}

theorem isIssue_finIssue : IsIssue finIssue :=
  ⟨Set.finite_empty, fun _ _ h hs => Set.Finite.subset hs h, fun w => Set.finite_singleton w⟩

end B004.OverlapResolution
