import Research.B005.RestrictionFutures
import Research.B1B90.Transversal

/-!
# B006 — the obstruction catalogue of a mention-some demand

Research Lean (not adopted), commission B006, participant formalizer-2, against Cascade 1.0.1
(build 1.0.1+lean4.36.0).

Setting: `R : M → A → Prop`, `base : Set M`, `prem : P → M → Prop`; `Γ_S` is the adopted
`Cascade.Support.fam base prem S`; obstructions are `B004.OverlapResolution.IsObstruction`
of the adopted `Inquiry.Resolution.mentionSome R`; completeness is
`B005.RestrictionFutures.ObsComplete`; violation sets are `B1B90.viol` (copied verbatim from
exp:92470669, `Research/B1B90/Transversal.lean`, same sha256).

New notions (the release lacks them):
* `obsBase R base` : the obstructions of `mentionSome R` lying inside `base`;
* `obsPrem prem p O` : premise `p` holds at every member of `O`;
* `Warrants R base prem S a` : `a` is acceptable throughout `Γ_S`;
* `pairBase q base`, `pairPrem prem` : an ordered pair catalogue over an abstract premise
  relation, premise = "holds at both members" (O3).
* `B1B90Pair.*` : verbatim restatements of B1B90's coordinate pair catalogue (exp:c995f8e5).
-/

namespace B006.ObstructionCatalogue

open Inquiry.Resolution Cascade.Support B004.OverlapResolution B005.RestrictionFutures

section General

variable {M A P : Type}

/-- The obstruction catalogue's situations: obstructions of `mentionSome R` inside `base`. -/
def obsBase (R : M → A → Prop) (base : Set M) : Set (Set M) :=
  {O | O ⊆ base ∧ IsObstruction (mentionSome R) O}

/-- The obstruction catalogue's premises: `p` holds at every member of the obstruction. -/
def obsPrem (prem : P → M → Prop) (p : P) (O : Set M) : Prop := ∀ m ∈ O, prem p m

/-- `a` is warranted by `S`: acceptable at every situation `S` admits. -/
def Warrants (R : M → A → Prop) (base : Set M) (prem : P → M → Prop) (S : Set P) (a : A) : Prop :=
  ∀ m ∈ fam base prem S, R m a

variable (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)

/-! ## O1. Hitting form of mention-some resolution -/

/-- **O1 (⇒), no hypothesis.** If `Γ_S` resolves, `S` hits (violates at some member) every
obstruction inside `base`. -/
theorem hits_of_resolves {S : Set P} (h : fam base prem S ∈ mentionSome R) :
    ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m := by
  intro O hOb hO
  by_contra hn
  push_neg at hn
  exact hO.1 (mentionSome_down R _ O
    (show O ⊆ fam base prem S from fun m hm => ⟨hOb hm, fun p hp => hn m hm p hp⟩) h)

/-- **O1 (⇐)** under obstruction-completeness of `base`. -/
theorem resolves_of_hits (hc : ObsComplete (mentionSome R) base) {S : Set P}
    (h : ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m) :
    fam base prem S ∈ mentionSome R := by
  by_contra hn
  obtain ⟨O, hO, hob⟩ := hc _ (show fam base prem S ⊆ base from fun m hm => hm.1) hn
  obtain ⟨m, hm, p, hp, hpm⟩ := h O (fun x hx => (hO hx).1) hob
  exact hpm ((hO hm).2 p hp)

/-- **O1.** Under obstruction-completeness, `Γ_S` resolves iff `S` hits every obstruction. -/
theorem resolves_iff_hits (hc : ObsComplete (mentionSome R) base) (S : Set P) :
    fam base prem S ∈ mentionSome R ↔
      ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m :=
  ⟨hits_of_resolves R base prem, resolves_of_hits R base prem hc⟩

/-- **O1, union form.** For `S ⊆ C`: `S` meets `⋃_{m∈O} viol m` for every obstruction `O`. -/
theorem resolves_iff_hits_union (hc : ObsComplete (mentionSome R) base) {C S : Set P}
    (hS : S ⊆ C) :
    fam base prem S ∈ mentionSome R ↔
      ∀ O ∈ obsBase R base, (S ∩ ⋃ m ∈ O, B1B90.viol prem C m).Nonempty := by
  rw [resolves_iff_hits R base prem hc]
  constructor
  · intro h O ⟨hOb, hO⟩
    obtain ⟨m, hm, p, hp, hpm⟩ := h O hOb hO
    exact ⟨p, hp, Set.mem_biUnion hm ⟨hS hp, hpm⟩⟩
  · intro h O hOb hO
    obtain ⟨p, hp, hpU⟩ := h O ⟨hOb, hO⟩
    obtain ⟨m, hm, -, hpm⟩ := Set.mem_iUnion₂.1 hpU
    exact ⟨m, hm, p, hp, hpm⟩

/-- **O1, finite base.** Completeness is automatic for a finite `base`. -/
theorem resolves_iff_hits_of_finite (hb : base.Finite) (S : Set P) :
    fam base prem S ∈ mentionSome R ↔
      ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m :=
  resolves_iff_hits R base prem (obsComplete_of_finite _ hb) S

/-! ## O2. The obstruction catalogue as a release exclusion model -/

/-- **O2, no hypothesis.** Exclusion in the obstruction catalogue is the hitting condition. -/
theorem obsExcludes_iff_hits (S : Set P) :
    Excludes (obsBase R base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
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

/-- **O2, forward with no hypothesis.** A resolving `Γ_S` excludes in the obstruction catalogue. -/
theorem obsExcludes_of_resolves {S : Set P} (h : fam base prem S ∈ mentionSome R) :
    Excludes (obsBase R base) (obsPrem prem) (fun _ => ()) Set.univ S :=
  (obsExcludes_iff_hits R base prem S).2 (hits_of_resolves R base prem h)

/-- **O2.** Under completeness, exclusion in the obstruction catalogue is mention-some
resolution of `Γ_S`. -/
theorem obsExcludes_iff (hc : ObsComplete (mentionSome R) base) (S : Set P) :
    Excludes (obsBase R base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome R :=
  (obsExcludes_iff_hits R base prem S).trans (resolves_iff_hits R base prem hc S).symm

/-- **O2, supports.** Under completeness, the supports of the obstruction catalogue within `C` are
the inclusion-minimal `S ⊆ C` whose `Γ_S` resolves: the minimal grounds of the demand. -/
theorem obs_isSupport_iff (hc : ObsComplete (mentionSome R) base) (C S : Set P) :
    IsSupport (obsBase R base) (obsPrem prem) (fun _ => ()) Set.univ C S ↔
      S ⊆ C ∧ fam base prem S ∈ mentionSome R ∧
        ∀ T, T ⊂ S → fam base prem T ∉ mentionSome R := by
  unfold IsSupport
  simp only [obsExcludes_iff R base prem hc]

/-- The violation set of an obstruction in the catalogue is the union of its members'. -/
theorem viol_obsPrem (C : Set P) (O : Set M) :
    B1B90.viol (obsPrem prem) C O = ⋃ m ∈ O, B1B90.viol prem C m := by
  ext p
  simp only [B1B90.viol, obsPrem, Set.mem_setOf_eq, Set.mem_iUnion, not_forall, exists_prop]
  constructor
  · rintro ⟨hpC, m, hm, hpm⟩; exact ⟨m, hm, hpC, hpm⟩
  · rintro ⟨m, hm, hpC, hpm⟩; exact ⟨hpC, m, hm, hpm⟩

/-- **O2 via B1B90.** The same exclusion read through `B1B90.excludes_iff_hits`: `S ⊆ C` hits the
catalogue's violation family, i.e. `⋃_{m∈O} viol m`, for every obstruction `O`. -/
theorem obsExcludes_iff_B1B90_hits {C S : Set P} (hS : S ⊆ C) :
    Excludes (obsBase R base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ O ∈ obsBase R base, (S ∩ ⋃ m ∈ O, B1B90.viol prem C m).Nonempty := by
  rw [B1B90.excludes_iff_hits _ _ _ _ hS]
  simp only [B1B90.Hits, Set.mem_univ, forall_const, viol_obsPrem]

/-! ### Per-response description -/

/-- `Γ_S` resolves iff some response is warranted by `S` (definitional). -/
theorem resolves_iff_exists_warrants (S : Set P) :
    fam base prem S ∈ mentionSome R ↔ ∃ a, Warrants R base prem S a := Iff.rfl

/-- Warranting `a` is a release exclusion: the question `m ↦ R m a`, excluding `False`. -/
theorem warrants_iff_excludes (S : Set P) (a : A) :
    Warrants R base prem S a ↔ Excludes base prem (fun m => R m a) {False} S := by
  unfold Warrants Excludes
  simp only [Set.mem_singleton_iff, eq_iff_iff, iff_false, not_not]

/-- **Per response.** For `S ⊆ C`: `S` warrants `a` iff `S` hits `viol m` for every counterexample
`m ∈ base` to `a`. (From `B1B90.excludes_iff_hits`.) -/
theorem warrants_iff_hits {C S : Set P} (hS : S ⊆ C) (a : A) :
    Warrants R base prem S a ↔
      ∀ m ∈ base, ¬ R m a → (S ∩ B1B90.viol prem C m).Nonempty := by
  rw [warrants_iff_excludes, B1B90.excludes_iff_hits _ _ _ _ hS]
  simp only [B1B90.Hits, Set.mem_singleton_iff, eq_iff_iff, iff_false]

/-- **O2, comparison.** Under completeness, "some response has all its counterexamples hit" and
"every obstruction's `⋃ viol` is hit" pick out the same `S ⊆ C`. -/
theorem perResponse_eq_obstruction (hc : ObsComplete (mentionSome R) base) (C : Set P) :
    {S | S ⊆ C ∧ ∃ a, ∀ m ∈ base, ¬ R m a → (S ∩ B1B90.viol prem C m).Nonempty} =
      {S | S ⊆ C ∧ ∀ O ∈ obsBase R base, (S ∩ ⋃ m ∈ O, B1B90.viol prem C m).Nonempty} := by
  ext S
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hS, a, ha⟩
    exact ⟨hS, (resolves_iff_hits_union R base prem hc hS).1
      ⟨a, (warrants_iff_hits R base prem hS a).2 ha⟩⟩
  · rintro ⟨hS, h⟩
    obtain ⟨a, ha⟩ := (resolves_iff_hits_union R base prem hc hS).2 h
    exact ⟨hS, a, (warrants_iff_hits R base prem hS a).1 ha⟩

/-- Every obstruction contains a counterexample to every response. -/
theorem obstruction_has_counterexample {O : Set M} (hO : IsObstruction (mentionSome R) O)
    (a : A) : ∃ m ∈ O, ¬ R m a := by
  by_contra hn
  push_neg at hn
  exact hO.1 ⟨a, hn⟩

/-- Hence `V(O) = ⋃_{m∈O} viol m` contains the violation set of some counterexample to each `a`. -/
theorem viol_counterexample_subset {O : Set M} (hO : IsObstruction (mentionSome R) O) (a : A)
    (C : Set P) :
    ∃ m ∈ O, ¬ R m a ∧ B1B90.viol prem C m ⊆ ⋃ m ∈ O, B1B90.viol prem C m := by
  obtain ⟨m, hm, hma⟩ := obstruction_has_counterexample R hO a
  exact ⟨m, hm, hma, Set.subset_biUnion_of_mem hm⟩

end General

/-! ## O1 boundary: completeness cannot be dropped -/

namespace Unbounded

/-- Responses are upper bounds: `m` accepts `a` iff `m ≤ a`. -/
def R : ℕ → ℕ → Prop := fun m a => m ≤ a

/-- No obstruction at all: an unbounded set minus a point is still unbounded. -/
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

/-- `univ` does not resolve. -/
theorem univ_not_resolves : (Set.univ : Set ℕ) ∉ mentionSome R := by
  rintro ⟨b, hb⟩
  have := hb (b + 1) trivial
  simp [R] at this

/-- **The converse of O1 fails without completeness.** With `base = univ`, any premises and
`S = ∅`, the hitting condition holds vacuously but `Γ_∅ = univ` does not resolve; `univ` is not
obstruction-complete. -/
theorem converse_fails {P : Type} (prem : P → ℕ → Prop) :
    (∀ O, O ⊆ Set.univ → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ (∅ : Set P), ¬ prem p m) ∧
      fam Set.univ prem ∅ ∉ mentionSome R ∧ ¬ ObsComplete (mentionSome R) Set.univ := by
  refine ⟨fun O _ hO => absurd hO (no_obstruction O), ?_, ?_⟩
  · rw [fam_empty_premises]; exact univ_not_resolves
  · intro hc
    obtain ⟨O, -, hO⟩ := hc Set.univ subset_rfl univ_not_resolves
    exact no_obstruction O hO

end Unbounded

/-! ## O3. Single-valued questions: the pair catalogue -/

section Graph

variable {M B P : Type}

/-- **O3.** For the graph of `q`, the obstructions inside `base` are exactly the pairs in `base`
with different answers. -/
theorem graph_obsBase_iff [Nonempty B] (q : M → B) (base : Set M) (O : Set M) :
    O ∈ obsBase (fun m b => q m = b) base ↔
      ∃ x y, x ∈ base ∧ y ∈ base ∧ q x ≠ q y ∧ O = {x, y} := by
  simp only [obsBase, Set.mem_setOf_eq]
  rw [show mentionSome (fun m b => q m = b) = partIssue q from mentionSome_graph q,
    partIssue_obstruction_iff]
  constructor
  · rintro ⟨hOb, x, y, hxy, rfl⟩
    exact ⟨x, y, hOb (by simp), hOb (by simp), hxy, rfl⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨Set.insert_subset hx (Set.singleton_subset_iff.2 hy), x, y, hxy, rfl⟩

/-- A single point always resolves the graph's mention-some issue. -/
theorem graph_singleton_resolves (q : M → B) (m : M) :
    ({m} : Set M) ∈ mentionSome (fun m b => q m = b) :=
  ⟨q m, fun w hw => by rw [Set.mem_singleton_iff.1 hw]⟩

/-- **O3.** Every unresolved family contains a disagreeing pair; so every family is
obstruction-complete for a single-valued question. -/
theorem graph_obsComplete [Nonempty B] (q : M → B) (base : Set M) :
    ObsComplete (mentionSome (fun m b => q m = b)) base := by
  intro T _ hT
  have : ∃ x ∈ T, ∃ y ∈ T, q x ≠ q y := by
    by_contra hc
    push_neg at hc
    apply hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨b⟩ := ‹Nonempty B›; exact ⟨b, fun _ h => h.elim⟩
    · exact ⟨q x, fun y hy => (hc x hx y hy).symm⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := this
  exact ⟨{x, y}, Set.insert_subset hx (Set.singleton_subset_iff.2 hy),
    partIssue_pair_obstruction q hxy⟩

/-- An abstract (ordered) pair catalogue: pairs in `base` with different answers. -/
def pairBase (q : M → B) (base : Set M) : Set (M × M) :=
  {xy | xy.1 ∈ base ∧ xy.2 ∈ base ∧ q xy.1 ≠ q xy.2}

/-- Its premise `p` at a pair: `p` holds at both members. -/
def pairPrem (prem : P → M → Prop) (p : P) (xy : M × M) : Prop := prem p xy.1 ∧ prem p xy.2

/-- Exclusion in the obstruction catalogue of the graph: `Γ_S` has a single answer. -/
theorem graph_obsExcludes_iff [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop)
    (S : Set P) :
    Excludes (obsBase (fun m b => q m = b) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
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

/-- Exclusion in the abstract pair catalogue: `Γ_S` has a single answer. -/
theorem pairExcludes_iff (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    Excludes (pairBase q base) (pairPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ x ∈ fam base prem S, ∀ y ∈ fam base prem S, q x = q y := by
  rw [excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx y hy
    by_contra hxy
    exact h (x, y) ⟨⟨hx.1, hy.1, hxy⟩, fun p hp => ⟨hx.2 p hp, hy.2 p hp⟩⟩
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hxy⟩, hall⟩
    exact hxy (h x ⟨hx, fun p hp => (hall p hp).1⟩ y ⟨hy, fun p hp => (hall p hp).2⟩)

/-- **O3.** For a single-valued question the obstruction catalogue and the (ordered) pair catalogue
with "holds at both" premises exclude the same premise sets, and both say `Γ_S` resolves. -/
theorem graph_obs_eq_pair [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop)
    (S : Set P) :
    (Excludes (obsBase (fun m b => q m = b) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      Excludes (pairBase q base) (pairPrem prem) (fun _ => ()) Set.univ S) ∧
    (Excludes (pairBase q base) (pairPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome (fun m b => q m = b)) :=
  ⟨(graph_obsExcludes_iff q base prem S).trans (pairExcludes_iff q base prem S).symm,
   (pairExcludes_iff q base prem S).trans
    ((graph_obsExcludes_iff q base prem S).symm.trans
      (obsExcludes_iff _ base prem (graph_obsComplete q base) S))⟩

/-- **O3, same supports.** -/
theorem graph_obs_isSupport_iff_pair [Nonempty B] (q : M → B) (base : Set M)
    (prem : P → M → Prop) (C S : Set P) :
    IsSupport (obsBase (fun m b => q m = b) base) (obsPrem prem) (fun _ => ()) Set.univ C S ↔
      IsSupport (pairBase q base) (pairPrem prem) (fun _ => ()) Set.univ C S := by
  unfold IsSupport
  simp only [(graph_obs_eq_pair q base prem _).1]

end Graph

/-! ### Relation to B1B90's coordinate pair catalogue

B1B90's `pairBase D f`, `pairPrem`, `Determines` (exp:c995f8e5, `Research/B1B90/Relevance.lean`)
are restated here verbatim under `B006.ObstructionCatalogue.B1B90Pair` (that file is not imported).
Its premise `i` at `(x, y)` is *agreement* `x i = y i`, not "holds at both"; the faithful link is a
quantification over a reference reading `c`, whose premise is `x i = c i`. -/

namespace B1B90Pair

variable {ι β γ : Type} (D : Set (ι → β)) (f : (ι → β) → γ)

/-- Verbatim restatement of `B1B90.Relevance.pairBase`. -/
def pairBase : Set ((ι → β) × (ι → β)) := {xy | xy.1 ∈ D ∧ xy.2 ∈ D ∧ f xy.1 ≠ f xy.2}

/-- Verbatim restatement of `B1B90.Relevance.pairPrem`. -/
def pairPrem (i : ι) (xy : (ι → β) × (ι → β)) : Prop := xy.1 i = xy.2 i

/-- Verbatim restatement of `B1B90.Relevance.Determines`. -/
def Determines (J : Set ι) : Prop := ∀ x ∈ D, ∀ y ∈ D, (∀ i ∈ J, x i = y i) → f x = f y

variable {D f}

/-- Same statement and proof as `B1B90.Relevance.pExcludes_iff`. -/
theorem pExcludes_iff (J : Set ι) :
    Excludes (pairBase D f) pairPrem (fun _ => ()) Set.univ J ↔ Determines D f J := by
  constructor
  · intro h x hx y hy hJ
    by_contra hne
    exact h (x, y) ⟨⟨hx, hy, hne⟩, fun i hi => hJ i hi⟩ trivial
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hne⟩, hJ⟩ -
    exact hne (h x hx y hy hJ)

/-- **O3, bridge to B1B90.** `J` excludes in B1B90's pair catalogue iff, for every reference reading
`c ∈ D`, `J` excludes in the obstruction catalogue of `f` over `D` with premises `x i = c i`
(equivalently, every agreement class of `J` in `D` resolves `f`). -/
theorem pExcludes_iff_forall_obs (J : Set ι) :
    Excludes (pairBase D f) pairPrem (fun _ => ()) Set.univ J ↔
      ∀ c ∈ D, Excludes (obsBase (fun x b => f x = b) D) (obsPrem (fun i x => x i = c i))
        (fun _ => ()) Set.univ J := by
  rw [pExcludes_iff]
  constructor
  · intro h c hc
    have : Nonempty γ := ⟨f c⟩
    rw [graph_obsExcludes_iff]
    intro x hx y hy
    exact h x hx.1 y hy.1 fun i hi => (hx.2 i hi).trans (hy.2 i hi).symm
  · intro h x hx y hy hJ
    have : Nonempty γ := ⟨f x⟩
    have := (graph_obsExcludes_iff f D (fun i x' => x' i = x i) J).1 (h x hx)
    exact this x ⟨hx, fun _ _ => rfl⟩ y ⟨hy, fun i hi => (hJ i hi).symm⟩

end B1B90Pair

/-! ## O4. Divergence of explanations -/

section Congr

variable {M A A' P : Type}

/-- The obstruction catalogue depends only on which subfamilies of `base` resolve. -/
theorem obsBase_congr {R : M → A → Prop} {R' : M → A' → Prop} {base : Set M}
    (h : ∀ T ⊆ base, T ∈ mentionSome R ↔ T ∈ mentionSome R') :
    obsBase R base = obsBase R' base := by
  ext O
  simp only [obsBase, IsObstruction, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hOb, hO, hsub⟩
    exact ⟨hOb, fun h' => hO ((h O hOb).2 h'),
      fun T hT => (h T (hT.1.trans hOb)).1 (hsub T hT)⟩
  · rintro ⟨hOb, hO, hsub⟩
    exact ⟨hOb, fun h' => hO ((h O hOb).1 h'),
      fun T hT => (h T (hT.1.trans hOb)).2 (hsub T hT)⟩

/-- Hence the same minimal grounds (supports of the obstruction catalogue). -/
theorem obs_isSupport_congr {R : M → A → Prop} {R' : M → A' → Prop} {base : Set M}
    (prem : P → M → Prop) (h : ∀ T ⊆ base, T ∈ mentionSome R ↔ T ∈ mentionSome R')
    (C S : Set P) :
    IsSupport (obsBase R base) (obsPrem prem) (fun _ => ()) Set.univ C S ↔
      IsSupport (obsBase R' base) (obsPrem prem) (fun _ => ()) Set.univ C S := by
  rw [obsBase_congr h]

end Congr

namespace Triangle

/-- Premise `p` rules out situation `p`; so `Γ_S = univ \ S` and `viol m = {m}`. -/
def prem (p m : Fin 3) : Prop := p ≠ m

/-- The B004 triangle relabelled: `R2 m a := Tri m (a + 1)`. -/
def R2 (m a : Fin 3) : Prop := Tri m (a + 1)

instance : DecidableRel R2 := fun m a => by unfold R2; infer_instance

theorem mentionSome_R2 : mentionSome R2 = mentionSome Tri := by
  ext T
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b + 1, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b - 1, fun w hw => by simpa [R2] using hb w hw⟩

/-- The triangle's only obstruction is `univ`. -/
theorem obsBase_Tri : obsBase Tri Set.univ = {Set.univ} := by
  ext O
  simp only [obsBase, Set.subset_univ, true_and, Set.mem_singleton_iff]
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

theorem warrants_Tri_iff (z a : Fin 3) : Warrants Tri Set.univ prem {z} a ↔ a = z + 2 := by
  simp only [Warrants, fam_singleton, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  revert z a; decide

theorem warrants_R2_iff (z a : Fin 3) : Warrants R2 Set.univ prem {z} a ↔ a = z + 1 := by
  simp only [Warrants, fam_singleton, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  revert z a; decide

/-- **O4.** On `Fin 3` with `prem p m := p ≠ m`:
* the triangle and its relabelling `R2` have the same mention-some family, the same obstruction
  catalogue `{univ}` and the same minimal grounds (supports within any `C`);
* the issue-side certificate of `S = {0}` is the same for both (it hits `V(univ)` at `0`), and the
  same certificate shape holds for `S = {1}` under `Tri`;
* yet the warranted answers differ: `Tri` warrants exactly `2` at `{0}` and exactly `0` at `{1}`;
  `R2` warrants exactly `1` at `{0}`. -/
theorem divergence :
    mentionSome R2 = mentionSome Tri ∧
    obsBase Tri Set.univ = {Set.univ} ∧ obsBase R2 Set.univ = {Set.univ} ∧
    (∀ C S : Set (Fin 3),
      IsSupport (obsBase Tri Set.univ) (obsPrem prem) (fun _ => ()) Set.univ C S ↔
        IsSupport (obsBase R2 Set.univ) (obsPrem prem) (fun _ => ()) Set.univ C S) ∧
    (∀ z : Fin 3, ∀ O ∈ obsBase Tri Set.univ,
        z ∈ ({z} : Set (Fin 3)) ∩ ⋃ m ∈ O, B1B90.viol prem Set.univ m) ∧
    (∀ a, Warrants Tri Set.univ prem {0} a ↔ a = 2) ∧
    (∀ a, Warrants Tri Set.univ prem {1} a ↔ a = 0) ∧
    (∀ a, Warrants R2 Set.univ prem {0} a ↔ a = 1) := by
  have hc : ∀ T ⊆ (Set.univ : Set (Fin 3)), T ∈ mentionSome Tri ↔ T ∈ mentionSome R2 :=
    fun T _ => by rw [mentionSome_R2]
  have hR2 : obsBase R2 Set.univ = {Set.univ} := (obsBase_congr hc).symm.trans obsBase_Tri
  refine ⟨mentionSome_R2, obsBase_Tri, hR2, obs_isSupport_congr prem hc, ?_, ?_, ?_, ?_⟩
  · intro z O hO
    rw [obsBase_Tri, Set.mem_singleton_iff] at hO
    subst hO
    exact ⟨rfl, Set.mem_biUnion (Set.mem_univ z) ⟨trivial, fun h => h rfl⟩⟩
  · intro a; rw [warrants_Tri_iff]; decide +revert
  · intro a; rw [warrants_Tri_iff]; decide +revert
  · intro a; rw [warrants_R2_iff]; decide +revert

/-- Sanity check of O1/O2 on the triangle: `Γ_S` resolves iff `S` is nonempty, and both
catalogue forms agree. -/
theorem resolves_iff_nonempty (S : Set (Fin 3)) :
    fam Set.univ prem S ∈ mentionSome Tri ↔ S.Nonempty := by
  rw [resolves_iff_hits_of_finite Tri Set.univ prem Set.finite_univ]
  constructor
  · intro h
    obtain ⟨m, -, p, hp, -⟩ := h Set.univ subset_rfl Tri_univ_obstruction.1
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩ O _ hO
    have : O = Set.univ := by
      have := (show O ∈ obsBase Tri Set.univ from ⟨Set.subset_univ _, hO⟩)
      rwa [obsBase_Tri, Set.mem_singleton_iff] at this
    subst this
    exact ⟨p, trivial, p, hp, fun h => h rfl⟩

end Triangle

end B006.ObstructionCatalogue
