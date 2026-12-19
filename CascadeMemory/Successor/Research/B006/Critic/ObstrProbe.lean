import Research.B006.ObstructionCatalogue

open B1B90.Relevance (Determines)


/-!
# B006 critic-1 probes of `B006.ObstructionCatalogue` (405ef0d)

Not adopted. Witnesses for the review:
* `obsComplete_of_forall_iff` : completeness is *exactly* the hypothesis of O1 when the
  premise system is arbitrary (A1 exactness).
* `common_warrant_iff` / `common_warrant_congr` : which premise sets share a warranted answer is
  determined by the mention-some issue alone (deflates A4 to answer labels).
* `support_warrant_support` / `perResponse_support_not_demand` : a minimal ground of the demand is
  a minimal ground of every answer it warrants, not conversely (A2 reading of "minimal grounds").
* `agreeExcludes_iff_determines` : a single obstruction catalogue (no reference reading) whose
  premise is *agreement across the obstruction* excludes exactly the determining sets (A3 rival).
-/

namespace B006.Critic

open Inquiry.Resolution Cascade.Support B004.OverlapResolution B005.RestrictionFutures
open B006.ObstructionCatalogue

section General
variable {M A : Type}

/-- A1 exactness: if O1's equivalence holds for every premise system on `base` (indeed for
one-premise systems), `base` is obstruction-complete. So `ObsComplete` is necessary and
sufficient for O1 to hold uniformly in the premises. -/
theorem obsComplete_of_forall_iff (R : M → A → Prop) (base : Set M)
    (h : ∀ (prem : Unit → M → Prop) (S : Set Unit),
      fam base prem S ∈ mentionSome R ↔
        ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m) :
    ObsComplete (mentionSome R) base := by
  intro T hT hTn
  have hfam : fam base (fun _ m => m ∈ T) ({()} : Set Unit) = T := by
    ext m
    exact ⟨fun h => h.2 () rfl, fun h => ⟨hT h, fun _ _ => h⟩⟩
  have hn : ¬ ∀ O, O ⊆ base → IsObstruction (mentionSome R) O →
      ∃ m ∈ O, ∃ p ∈ ({()} : Set Unit), ¬ (fun (_ : Unit) m => m ∈ T) p m := by
    rw [← h, hfam]; exact hTn
  push Not at hn
  obtain ⟨O, -, hO, hall⟩ := hn
  exact ⟨O, fun m hm => hall m hm () rfl, hO⟩

variable {P : Type}

/-- A4 deflation: a family of premise sets shares a warranted answer iff the union of their
families resolves the mention-some issue. -/
theorem common_warrant_iff (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)
    (𝒮 : Set (Set P)) :
    (∃ a, ∀ S ∈ 𝒮, Warrants R base prem S a) ↔
      (⋃ S ∈ 𝒮, fam base prem S) ∈ mentionSome R := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun m hm => ?_⟩
    obtain ⟨S, hS, hmS⟩ := Set.mem_iUnion₂.1 hm
    exact ha S hS m hmS
  · rintro ⟨a, ha⟩
    exact ⟨a, fun S hS m hm => ha m (Set.mem_biUnion hS hm)⟩

/-- Hence two relations with the same mention-some issue on `base` have the same co-warranting
pattern: they differ only in the names of the answers. -/
theorem common_warrant_congr {A' : Type} {R : M → A → Prop} {R' : M → A' → Prop}
    {base : Set M} (prem : P → M → Prop)
    (h : ∀ T ⊆ base, T ∈ mentionSome R ↔ T ∈ mentionSome R') (𝒮 : Set (Set P)) :
    (∃ a, ∀ S ∈ 𝒮, Warrants R base prem S a) ↔ (∃ a', ∀ S ∈ 𝒮, Warrants R' base prem S a') := by
  rw [common_warrant_iff, common_warrant_iff]
  exact h _ (Set.iUnion₂_subset fun S _ m hm => hm.1)

/-- A minimal resolving `S` is a support (in the release sense) of the exclusion `R(·,a) = False`
for every `a` it warrants. -/
theorem support_warrant_support (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)
    {C S : Set P} (hS : S ⊆ C) (hmin : ∀ T, T ⊂ S → fam base prem T ∉ mentionSome R)
    {a : A} (ha : Warrants R base prem S a) :
    IsSupport base prem (fun m => R m a) {False} C S := by
  refine ⟨hS, (warrants_iff_excludes R base prem S a).1 ha, fun T hT hTx => ?_⟩
  exact hmin T hT ⟨a, (warrants_iff_excludes R base prem T a).2 hTx⟩

/-! The converse fails: an answer accepted nowhere has as supports the minimal premise sets that
empty the family, which need not be minimal resolving. -/

/-- Situations `Bool`; premise `b` rules out situation `!b`... concretely `prem p m := m = p`. -/
def premB (p m : Bool) : Prop := m = p

/-- Answers `Bool`: `true` accepted at situation `false` only; `false` accepted nowhere. -/
def RB (m a : Bool) : Prop := a = true ∧ m = false

theorem perResponse_support_not_demand :
    IsSupport Set.univ premB (fun m => RB m false) {False} Set.univ Set.univ ∧
      ¬ (∀ T, T ⊂ (Set.univ : Set Bool) → fam Set.univ premB T ∉ mentionSome RB) := by
  have hfam_univ : fam Set.univ premB Set.univ = ∅ := by
    ext m
    refine ⟨fun hm => ?_, fun h => h.elim⟩
    have h1 : m = !m := hm.2 (!m) (Set.mem_univ _)
    cases m <;> simp at h1
  refine ⟨⟨subset_rfl, ?_, fun T hT hx => ?_⟩, fun h => ?_⟩
  · intro m hm; rw [hfam_univ] at hm; exact hm.elim
  · -- a proper subset of `univ : Set Bool` misses some `b`; then `!b`... situations survive
    obtain ⟨b, -, hb⟩ := Set.exists_of_ssubset hT
    -- every element of T equals !b, so situation !b is admitted
    have hmem : (!b) ∈ fam Set.univ premB T := by
      refine ⟨trivial, fun p hp => ?_⟩
      show (!b) = p
      cases b <;> cases p <;> simp_all
    have := hx (!b) hmem
    simp [RB] at this
  · apply h {false} (Set.ssubset_univ_iff.2 (by
      intro he; have : true ∈ ({false} : Set Bool) := he ▸ trivial; simp at this))
    refine ⟨true, fun m hm => ?_⟩
    have : m = false := hm.2 false rfl
    exact ⟨rfl, this⟩

end General

/-! ## A3 rival: agreement premises on the obstruction catalogue itself -/

section Agree
variable {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ}

/-- Premise `i` at an obstruction: all its members agree at `i`. -/
def agreePrem (i : ι) (O : Set (ι → β)) : Prop := ∀ x ∈ O, ∀ y ∈ O, x i = y i

/-- One catalogue, no reference reading: the obstruction catalogue of `f` over `D` with agreement
premises excludes `J` iff `J` determines `f` on `D` (B1B90's `Determines`). -/
theorem agreeExcludes_iff_determines [Nonempty γ] (J : Set ι) :
    Excludes (obsBase (fun x b => f x = b) D) agreePrem (fun _ => ()) Set.univ J ↔
      B1B90.Relevance.Determines D f J := by
  rw [excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx y hy hJ
    by_contra hne
    refine h {x, y} ⟨(graph_obsBase_iff f D _).2 ⟨x, y, hx, hy, hne, rfl⟩, ?_⟩
    intro i hi a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact hJ i hi
    · exact (hJ i hi).symm
    · rfl
  · rintro h O ⟨hO, hall⟩
    obtain ⟨x, y, hx, hy, hne, rfl⟩ := (graph_obsBase_iff f D O).1 hO
    exact hne (h x hx y hy fun i hi => hall i hi x (by simp) y (by simp))

/-- Its release supports are B1B90's minimal determining sets, directly. -/
theorem agreeSupport_iff [Nonempty γ] (C S : Set ι) :
    IsSupport (obsBase (fun x b => f x = b) D) agreePrem (fun _ => ()) Set.univ C S ↔
      S ⊆ C ∧ B1B90.Relevance.Determines D f S ∧ ∀ T, T ⊂ S → ¬ B1B90.Relevance.Determines D f T := by
  unfold IsSupport
  simp only [agreeExcludes_iff_determines]

end Agree

end B006.Critic
