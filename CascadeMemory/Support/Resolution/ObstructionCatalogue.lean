import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Support.Transversals.ViolationFamily
import CascadeMemory.Support.Relevance.QuestionRelevance
import CascadeMemory.Withdrawal.Resolution

/-!
# The obstruction catalogue of a mention-some demand

A demand `R : M → A → Prop` is resolved by a family of situations when some response is acceptable throughout it
(`Inquiry.Resolution.mentionSome R`), and an obstruction is a minimal family that does not resolve it
(`Cascade.Inquiry.Issues.MentionSome.IsObstruction`).  `Obs (mentionSome R) base` are the obstructions inside `base`,
and the premise `obsPrem prem p` holds of an obstruction when `p` holds at every member of it.

* **Resolving is hitting.**  If what `S` admits resolves the demand, then in every obstruction some member violates some
  premise of `S` (`hits_of_resolves`).  The converse holds when `base` is obstruction-complete
  (`resolves_iff_hits`), as every finite `base` is; without completeness it can fail (`UnboundedObstructions`).  So
  under completeness resolving is exclusion in the obstruction catalogue (`obsExcludes_iff`), and its supports are the
  minimal resolving premise sets (`obs_isSupport_iff`).
* **Response by response** (`warrants_iff_hits`): `S` warrants `a` when it violates every counterexample to `a`.
  Hitting all counterexamples to some response and hitting every obstruction are the same under completeness
  (`perResponse_eq_obstruction`).
* **One answer in each situation.**  The obstructions of the question `q` are the pairs with different answers, every
  base is obstruction-complete, and the catalogue has the supports of the pair catalogue
  `Cascade.Inquiry.RestrictionFutures.Delta q base` with premises that hold at both members
  (`graph_obs_isSupport_iff_pair`).  The pair catalogue of `Support/Relevance/QuestionRelevance.lean` has the same
  situations, `Delta f D`, with *agreement* at a coordinate as its premise instead; it corresponds to the obstruction
  catalogues for all reference readings together (`Examples.PairObstructions.pExcludes_iff_forall_obs`).
* **The catalogue does not say which responses are warranted.**  It depends only on which subfamilies of `base` resolve
  (`obsBase_congr`); two demands can share it, with its supports, and warrant different responses from the same premises
  (`Examples.TriangleObstructions.divergence`).
-/

namespace Cascade.Support.Resolution.ObstructionCatalogue

open _root_.Inquiry.Resolution Cascade.Support Inquiry.Issues.MentionSome Inquiry.RestrictionFutures
open Withdrawal (Warrants warrants_iff_excludes)

section General

variable {M A P : Type}

/-- The obstruction catalogue's premises: `p` holds at every member of the obstruction. -/
def obsPrem (prem : P → M → Prop) (p : P) (O : Set M) : Prop := ∀ m ∈ O, prem p m

variable (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)

/-! ## Resolving is hitting every obstruction -/

theorem hits_of_resolves {S : Set P} (h : fam base prem S ∈ mentionSome R) :
    ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m := by
  intro O hOb hO
  by_contra hn
  push_neg at hn
  exact hO.1 (mentionSome_down R _ O
    (show O ⊆ fam base prem S from fun m hm => ⟨hOb hm, fun p hp => hn m hm p hp⟩) h)

theorem resolves_of_hits (hc : ObsComplete (mentionSome R) base) {S : Set P}
    (h : ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m) :
    fam base prem S ∈ mentionSome R := by
  by_contra hn
  obtain ⟨O, hO, hob⟩ := hc _ (show fam base prem S ⊆ base from fun m hm => hm.1) hn
  obtain ⟨m, hm, p, hp, hpm⟩ := h O (fun x hx => (hO hx).1) hob
  exact hpm ((hO hm).2 p hp)

theorem resolves_iff_hits (hc : ObsComplete (mentionSome R) base) (S : Set P) :
    fam base prem S ∈ mentionSome R ↔
      ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m :=
  ⟨hits_of_resolves R base prem, resolves_of_hits R base prem hc⟩

theorem resolves_iff_hits_union (hc : ObsComplete (mentionSome R) base) {C S : Set P}
    (hS : S ⊆ C) :
    fam base prem S ∈ mentionSome R ↔
      ∀ O ∈ Obs (mentionSome R) base, (S ∩ ⋃ m ∈ O, Transversals.viol prem C m).Nonempty := by
  rw [resolves_iff_hits R base prem hc]
  constructor
  · intro h O ⟨hOb, hO⟩
    obtain ⟨m, hm, p, hp, hpm⟩ := h O hOb hO
    exact ⟨p, hp, Set.mem_biUnion hm ⟨hS hp, hpm⟩⟩
  · intro h O hOb hO
    obtain ⟨p, hp, hpU⟩ := h O ⟨hOb, hO⟩
    obtain ⟨m, hm, -, hpm⟩ := Set.mem_iUnion₂.1 hpU
    exact ⟨m, hm, p, hp, hpm⟩

theorem resolves_iff_hits_of_finite (hb : base.Finite) (S : Set P) :
    fam base prem S ∈ mentionSome R ↔
      ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m :=
  resolves_iff_hits R base prem (obsComplete_of_finite _ hb) S

/-! ## Resolving as an exclusion -/

theorem obsExcludes_iff_hits (S : Set P) :
    Excludes (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m := by
  rw [excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h O hOb hO
    by_contra hn
    push_neg at hn
    exact h O ⟨⟨hOb, hO⟩, fun p hp m hm => hn m hm p hp⟩
  · rintro h O ⟨⟨hOb, hO⟩, hall⟩
    obtain ⟨m, hm, p, hp, hpm⟩ := h O hOb hO
    exact hpm (hall p hp m hm)

theorem obsExcludes_of_resolves {S : Set P} (h : fam base prem S ∈ mentionSome R) :
    Excludes (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ S :=
  (obsExcludes_iff_hits R base prem S).2 (hits_of_resolves R base prem h)

theorem obsExcludes_iff (hc : ObsComplete (mentionSome R) base) (S : Set P) :
    Excludes (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome R :=
  (obsExcludes_iff_hits R base prem S).trans (resolves_iff_hits R base prem hc S).symm

theorem obs_isSupport_iff (hc : ObsComplete (mentionSome R) base) (C S : Set P) :
    IsSupport (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ C S ↔
      S ⊆ C ∧ fam base prem S ∈ mentionSome R ∧
        ∀ T, T ⊂ S → fam base prem T ∉ mentionSome R := by
  unfold IsSupport
  simp only [obsExcludes_iff R base prem hc]

theorem viol_obsPrem (C : Set P) (O : Set M) :
    Transversals.viol (obsPrem prem) C O = ⋃ m ∈ O, Transversals.viol prem C m := by
  ext p
  simp only [Transversals.viol, obsPrem, Set.mem_setOf_eq, Set.mem_iUnion, not_forall, exists_prop]
  constructor
  · rintro ⟨hpC, m, hm, hpm⟩; exact ⟨m, hm, hpC, hpm⟩
  · rintro ⟨m, hm, hpC, hpm⟩; exact ⟨hpC, m, hm, hpm⟩

theorem obsExcludes_iff_meets_viol {C S : Set P} (hS : S ⊆ C) :
    Excludes (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ O ∈ Obs (mentionSome R) base, (S ∩ ⋃ m ∈ O, Transversals.viol prem C m).Nonempty := by
  rw [Transversals.excludes_iff_meets_viol _ _ _ _ hS]
  simp only [Set.mem_univ, forall_const, viol_obsPrem]

/-! ### Response by response -/

theorem warrants_iff_hits {C S : Set P} (hS : S ⊆ C) (a : A) :
    Warrants R base prem a S ↔
      ∀ m ∈ base, ¬ R m a → (S ∩ Transversals.viol prem C m).Nonempty := by
  rw [warrants_iff_excludes, Transversals.excludes_iff_meets_viol _ _ _ _ hS]
  simp only [Set.mem_singleton_iff, eq_iff_iff, iff_false]

theorem perResponse_eq_obstruction (hc : ObsComplete (mentionSome R) base) (C : Set P) :
    {S | S ⊆ C ∧ ∃ a, ∀ m ∈ base, ¬ R m a → (S ∩ Transversals.viol prem C m).Nonempty} =
      {S | S ⊆ C ∧ ∀ O ∈ Obs (mentionSome R) base, (S ∩ ⋃ m ∈ O, Transversals.viol prem C m).Nonempty} := by
  ext S
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hS, a, ha⟩
    exact ⟨hS, (resolves_iff_hits_union R base prem hc hS).1
      ⟨a, (warrants_iff_hits R base prem hS a).2 ha⟩⟩
  · rintro ⟨hS, h⟩
    obtain ⟨a, ha⟩ := (resolves_iff_hits_union R base prem hc hS).2 h
    exact ⟨hS, a, (warrants_iff_hits R base prem hS a).1 ha⟩

theorem obstruction_has_counterexample {O : Set M} (hO : IsObstruction (mentionSome R) O)
    (a : A) : ∃ m ∈ O, ¬ R m a := by
  by_contra hn
  push_neg at hn
  exact hO.1 ⟨a, hn⟩

end General

end Cascade.Support.Resolution.ObstructionCatalogue

/-! ## Completeness cannot be dropped -/

namespace Cascade.Support.Resolution.Examples.UnboundedObstructions
open _root_.Inquiry.Resolution Cascade.Support Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures

/-- Responses are upper bounds: `m` accepts `a` iff `m ≤ a`. -/
def R : ℕ → ℕ → Prop := fun m a => m ≤ a

theorem no_obstruction (O : Set ℕ) : ¬ IsObstruction (mentionSome R) O := by
  rintro ⟨hO, hsub⟩
  rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact hO ⟨0, fun _ h => h.elim⟩
  · obtain ⟨b, hb⟩ := hsub _ (Set.sdiff_singleton_ssubset.2 hx)
    apply hO
    refine ⟨max b x, fun m hm => ?_⟩
    by_cases hmx : m = x
    · subst hmx; exact le_max_right _ _
    · exact (hb m ⟨hm, hmx⟩).trans (le_max_left _ _)

theorem univ_not_resolves : (Set.univ : Set ℕ) ∉ mentionSome R := by
  rintro ⟨b, hb⟩
  have := hb (b + 1) trivial
  simp [R] at this

theorem converse_fails {P : Type} (prem : P → ℕ → Prop) :
    (∀ O, O ⊆ Set.univ → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ (∅ : Set P), ¬ prem p m) ∧
      fam Set.univ prem ∅ ∉ mentionSome R ∧ ¬ ObsComplete (mentionSome R) Set.univ := by
  refine ⟨fun O _ hO => absurd hO (no_obstruction O), ?_, ?_⟩
  · rw [fam_empty_premises]; exact univ_not_resolves
  · intro hc
    obtain ⟨O, -, hO⟩ := hc Set.univ subset_rfl univ_not_resolves
    exact no_obstruction O hO

end Cascade.Support.Resolution.Examples.UnboundedObstructions

namespace Cascade.Support.Resolution.ObstructionCatalogue
open _root_.Inquiry.Resolution Cascade.Support Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures

/-! ## Questions with one answer in each situation: the pair catalogue -/

section Graph

variable {M B P : Type}

theorem graph_obsBase_iff [Nonempty B] (q : M → B) (base : Set M) (O : Set M) :
    O ∈ Obs (mentionSome (fun m b => q m = b)) base ↔
      ∃ x y, x ∈ base ∧ y ∈ base ∧ q x ≠ q y ∧ O = {x, y} := by
  simp only [Obs, Set.mem_setOf_eq]
  rw [show mentionSome (fun m b => q m = b) = partIssue q from mentionSome_graph q,
    partIssue_obstruction_iff]
  constructor
  · rintro ⟨hOb, x, y, hxy, rfl⟩
    exact ⟨x, y, hOb (by simp), hOb (by simp), hxy, rfl⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨Set.insert_subset hx (Set.singleton_subset_iff.2 hy), x, y, hxy, rfl⟩

theorem graph_singleton_resolves (q : M → B) (m : M) :
    ({m} : Set M) ∈ mentionSome (fun m b => q m = b) :=
  ⟨q m, fun w hw => by rw [Set.mem_singleton_iff.1 hw]⟩

theorem graph_obsComplete [Nonempty B] (q : M → B) (base : Set M) :
    ObsComplete (mentionSome (fun m b => q m = b)) base :=
  obsComplete_of_finitary (partIssue_finitary q) base

/-- The premise `p` of the pair catalogue `Delta q base` at a pair: `p` holds at both members. -/
def pairPrem (prem : P → M → Prop) (p : P) (xy : M × M) : Prop := prem p xy.1 ∧ prem p xy.2

theorem graph_obsExcludes_iff [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop)
    (S : Set P) :
    Excludes (Obs (mentionSome (fun m b => q m = b)) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ x ∈ fam base prem S, ∀ y ∈ fam base prem S, q x = q y := by
  rw [excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx y hy
    by_contra hxy
    refine h {x, y} ⟨(graph_obsBase_iff q base _).2 ⟨x, y, hx.1, hy.1, hxy, rfl⟩, ?_⟩
    intro p hp m hm
    rcases hm with rfl | rfl
    · exact hx.2 p hp
    · exact hy.2 p hp
  · rintro h O ⟨hO, hall⟩
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (graph_obsBase_iff q base O).1 hO
    exact hxy (h x ⟨hx, fun p hp => hall p hp x (by simp)⟩ y
      ⟨hy, fun p hp => hall p hp y (by simp)⟩)

theorem pairExcludes_iff (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ x ∈ fam base prem S, ∀ y ∈ fam base prem S, q x = q y := by
  rw [excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx y hy
    by_contra hxy
    exact h (x, y) ⟨⟨hx.1, hy.1, hxy⟩, fun p hp => ⟨hx.2 p hp, hy.2 p hp⟩⟩
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hxy⟩, hall⟩
    exact hxy (h x ⟨hx, fun p hp => (hall p hp).1⟩ y ⟨hy, fun p hp => (hall p hp).2⟩)

theorem graph_obs_eq_pair [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop)
    (S : Set P) :
    (Excludes (Obs (mentionSome (fun m b => q m = b)) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S) ∧
    (Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome (fun m b => q m = b)) :=
  ⟨(graph_obsExcludes_iff q base prem S).trans (pairExcludes_iff q base prem S).symm,
   (pairExcludes_iff q base prem S).trans
    ((graph_obsExcludes_iff q base prem S).symm.trans
      (obsExcludes_iff _ base prem (graph_obsComplete q base) S))⟩

theorem graph_obs_isSupport_iff_pair [Nonempty B] (q : M → B) (base : Set M)
    (prem : P → M → Prop) (C S : Set P) :
    IsSupport (Obs (mentionSome (fun m b => q m = b)) base) (obsPrem prem) (fun _ => ()) Set.univ C S ↔
      IsSupport (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ C S := by
  unfold IsSupport
  simp only [(graph_obs_eq_pair q base prem _).1]

end Graph

end Cascade.Support.Resolution.ObstructionCatalogue

/-! ## The coordinate pair catalogue

With the premises `Cascade.Support.Relevance.pairPrem` on the same pairs `Delta f D`, the premise `i` at `(x, y)` is
agreement `x i = y i`.  It corresponds to the obstruction catalogues with the premises `x i = c i`, for all reference
readings `c` in `D` together (`pExcludes_iff_forall_obs`). -/

namespace Cascade.Support.Resolution.Examples.PairObstructions
open _root_.Inquiry.Resolution Cascade.Support Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures

variable {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ}

theorem pExcludes_iff_forall_obs (J : Set ι) :
    Excludes (Delta f D) Support.Relevance.pairPrem (fun _ => ()) Set.univ J ↔
      ∀ c ∈ D, Excludes (Obs (mentionSome (fun x b => f x = b)) D)
        (ObstructionCatalogue.obsPrem (fun i x => x i = c i)) (fun _ => ()) Set.univ J := by
  rw [Support.Relevance.pExcludes_iff]
  constructor
  · intro h c hc
    have : Nonempty γ := ⟨f c⟩
    rw [ObstructionCatalogue.graph_obsExcludes_iff]
    intro x hx y hy
    exact h x hx.1 y hy.1 fun i hi => (hx.2 i hi).trans (hy.2 i hi).symm
  · intro h x hx y hy hJ
    have : Nonempty γ := ⟨f x⟩
    have := (ObstructionCatalogue.graph_obsExcludes_iff f D (fun i x' => x' i = x i) J).1 (h x hx)
    exact this x ⟨hx, fun _ _ => rfl⟩ y ⟨hy, fun i hi => (hJ i hi).symm⟩

end Cascade.Support.Resolution.Examples.PairObstructions

namespace Cascade.Support.Resolution.ObstructionCatalogue
open _root_.Inquiry.Resolution Cascade.Support Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures

/-! ## The catalogue does not say which responses are warranted -/

section Congr

variable {M A A' P : Type}

theorem obsBase_congr {R : M → A → Prop} {R' : M → A' → Prop} {base : Set M}
    (h : ∀ T ⊆ base, T ∈ mentionSome R ↔ T ∈ mentionSome R') :
    Obs (mentionSome R) base = Obs (mentionSome R') base := by
  ext O
  simp only [Obs, IsObstruction, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hOb, hO, hsub⟩
    exact ⟨hOb, fun h' => hO ((h O hOb).2 h'),
      fun T hT => (h T (hT.1.trans hOb)).1 (hsub T hT)⟩
  · rintro ⟨hOb, hO, hsub⟩
    exact ⟨hOb, fun h' => hO ((h O hOb).1 h'),
      fun T hT => (h T (hT.1.trans hOb)).2 (hsub T hT)⟩

theorem obs_isSupport_congr {R : M → A → Prop} {R' : M → A' → Prop} {base : Set M}
    (prem : P → M → Prop) (h : ∀ T ⊆ base, T ∈ mentionSome R ↔ T ∈ mentionSome R')
    (C S : Set P) :
    IsSupport (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ C S ↔
      IsSupport (Obs (mentionSome R') base) (obsPrem prem) (fun _ => ()) Set.univ C S := by
  rw [obsBase_congr h]

end Congr

end Cascade.Support.Resolution.ObstructionCatalogue

namespace Cascade.Support.Resolution.Examples.TriangleObstructions
open _root_.Inquiry.Resolution Cascade.Support Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures

/-- Premise `p` rules out situation `p`; so `Γ_S = univ \ S` and `viol m = {m}`. -/
def prem (p m : Fin 3) : Prop := p ≠ m

/-- The triangle `Tri` with its responses relabelled. -/
def R2 (m a : Fin 3) : Prop := Tri m (a + 1)

instance : DecidableRel R2 := fun m a => by unfold R2; infer_instance

theorem mentionSome_R2 : mentionSome R2 = mentionSome Tri := by
  ext T
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b + 1, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b - 1, fun w hw => by simpa [R2] using hb w hw⟩

theorem obsBase_Tri : Obs (mentionSome Tri) Set.univ = {Set.univ} := by
  ext O
  simp only [Obs, Set.subset_univ, true_and, Set.mem_singleton_iff]
  constructor
  · intro hO
    by_contra hne
    obtain ⟨z, -, hz⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.2 hne)
    have hres := Tri_univ_obstruction.1.2 (Set.univ \ {z})
      (Set.sdiff_singleton_ssubset.2 (Set.mem_univ z))
    exact hO.1 (mentionSome_down Tri _ O
      (show O ⊆ Set.univ \ {z} from fun w hw => ⟨trivial, fun e => hz (e ▸ hw)⟩) hres)
  · rintro rfl; exact Tri_univ_obstruction.1

theorem fam_singleton (z : Fin 3) : fam Set.univ prem {z} = Set.univ \ {z} := by
  ext m
  simp [fam, prem, eq_comm]

theorem warrants_Tri_iff (z a : Fin 3) : Withdrawal.Warrants Tri Set.univ prem a {z} ↔ a = z + 2 := by
  simp only [Withdrawal.Warrants, fam_singleton, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  revert z a; decide

theorem warrants_R2_iff (z a : Fin 3) : Withdrawal.Warrants R2 Set.univ prem a {z} ↔ a = z + 1 := by
  simp only [Withdrawal.Warrants, fam_singleton, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  revert z a; decide

theorem divergence :
    mentionSome R2 = mentionSome Tri ∧
    Obs (mentionSome Tri) Set.univ = {Set.univ} ∧ Obs (mentionSome R2) Set.univ = {Set.univ} ∧
    (∀ C S : Set (Fin 3),
      IsSupport (Obs (mentionSome Tri) Set.univ) (ObstructionCatalogue.obsPrem prem) (fun _ => ())
          Set.univ C S ↔
        IsSupport (Obs (mentionSome R2) Set.univ) (ObstructionCatalogue.obsPrem prem) (fun _ => ())
          Set.univ C S) ∧
    (∀ z : Fin 3, ∀ O ∈ Obs (mentionSome Tri) Set.univ,
        z ∈ ({z} : Set (Fin 3)) ∩ ⋃ m ∈ O, Transversals.viol prem Set.univ m) ∧
    (∀ a, Withdrawal.Warrants Tri Set.univ prem a {0} ↔ a = 2) ∧
    (∀ a, Withdrawal.Warrants Tri Set.univ prem a {1} ↔ a = 0) ∧
    (∀ a, Withdrawal.Warrants R2 Set.univ prem a {0} ↔ a = 1) := by
  have hc : ∀ T ⊆ (Set.univ : Set (Fin 3)), T ∈ mentionSome Tri ↔ T ∈ mentionSome R2 :=
    fun T _ => by rw [mentionSome_R2]
  have hR2 : Obs (mentionSome R2) Set.univ = {Set.univ} :=
    (ObstructionCatalogue.obsBase_congr hc).symm.trans obsBase_Tri
  refine ⟨mentionSome_R2, obsBase_Tri, hR2, ObstructionCatalogue.obs_isSupport_congr prem hc, ?_, ?_, ?_, ?_⟩
  · intro z O hO
    rw [obsBase_Tri, Set.mem_singleton_iff] at hO
    subst hO
    exact ⟨rfl, Set.mem_biUnion (Set.mem_univ z) ⟨trivial, fun h => h rfl⟩⟩
  · intro a; rw [warrants_Tri_iff]; decide +revert
  · intro a; rw [warrants_Tri_iff]; decide +revert
  · intro a; rw [warrants_R2_iff]; decide +revert

theorem resolves_iff_nonempty (S : Set (Fin 3)) :
    fam Set.univ prem S ∈ mentionSome Tri ↔ S.Nonempty := by
  rw [ObstructionCatalogue.resolves_iff_hits_of_finite Tri Set.univ prem Set.finite_univ]
  constructor
  · intro h
    obtain ⟨m, -, p, hp, -⟩ := h Set.univ subset_rfl Tri_univ_obstruction.1
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩ O _ hO
    have : O = Set.univ := by
      have := (show O ∈ Obs (mentionSome Tri) Set.univ from ⟨Set.subset_univ _, hO⟩)
      rwa [obsBase_Tri, Set.mem_singleton_iff] at this
    subst this
    exact ⟨p, trivial, p, hp, fun h => h rfl⟩

end Cascade.Support.Resolution.Examples.TriangleObstructions
