import CascadeMemory.Support.Resolution.ObstructionCatalogue

/-!
# Limits of the obstruction catalogue

* Obstruction-completeness of `base` is necessary, not only sufficient, for "resolving is hitting every obstruction" to
  hold for every choice of premises, already for one premise (`obsComplete_of_forall_iff`).  For a fixed choice it is
  not necessary (`PremisePresentations.resolving_presentation_iff_not_complete`).
* Which collections of premise sets share a warranted response depends only on which families resolve the demand
  (`common_warrant_iff`, `common_warrant_congr`).
* A minimal resolving premise set is a support for every response it warrants (`support_warrant_support`).  Not
  conversely: a response accepted nowhere has as supports the minimal premise sets that empty the family, and these need
  not be minimal resolving sets (`perResponse_support_not_demand`).
* With *agreement across the obstruction* as premise, one obstruction catalogue, without reference readings, excludes
  exactly the determining sets (`agreeExcludes_iff_determines`).
-/

namespace Cascade.Support.Resolution.Limits.ObstructionCatalogue

open _root_.Inquiry.Resolution Cascade.Support Inquiry.Issues.MentionSome Inquiry.RestrictionFutures
open Resolution.ObstructionCatalogue
open Withdrawal (Warrants warrants_iff_excludes)

section General
variable {M A : Type}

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

theorem common_warrant_iff (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)
    (𝒮 : Set (Set P)) :
    (∃ a, ∀ S ∈ 𝒮, Warrants R base prem a S) ↔
      (⋃ S ∈ 𝒮, fam base prem S) ∈ mentionSome R := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun m hm => ?_⟩
    obtain ⟨S, hS, hmS⟩ := Set.mem_iUnion₂.1 hm
    exact ha S hS m hmS
  · rintro ⟨a, ha⟩
    exact ⟨a, fun S hS m hm => ha m (Set.mem_biUnion hS hm)⟩

theorem common_warrant_congr {A' : Type} {R : M → A → Prop} {R' : M → A' → Prop}
    {base : Set M} (prem : P → M → Prop)
    (h : ∀ T ⊆ base, T ∈ mentionSome R ↔ T ∈ mentionSome R') (𝒮 : Set (Set P)) :
    (∃ a, ∀ S ∈ 𝒮, Warrants R base prem a S) ↔ (∃ a', ∀ S ∈ 𝒮, Warrants R' base prem a' S) := by
  rw [common_warrant_iff, common_warrant_iff]
  exact h _ (Set.iUnion₂_subset fun S _ m hm => hm.1)

theorem support_warrant_support (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)
    {C S : Set P} (hS : S ⊆ C) (hmin : ∀ T, T ⊂ S → fam base prem T ∉ mentionSome R)
    {a : A} (ha : Warrants R base prem a S) :
    IsSupport base prem (fun m => R m a) {False} C S := by
  refine ⟨hS, (warrants_iff_excludes a S).1 ha, fun T hT hTx => ?_⟩
  exact hmin T hT ⟨a, (warrants_iff_excludes a T).2 hTx⟩

/-- On the situations `Bool` the premise `p` admits only the situation `p`. -/
def premB (p m : Bool) : Prop := m = p

/-- Responses `Bool`: `true` accepted at situation `false` only; `false` accepted nowhere. -/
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
  · -- a proper subset misses some `b`, so it admits the situation `!b`
    obtain ⟨b, -, hb⟩ := Set.exists_of_ssubset hT
    have hmem : (!b) ∈ fam Set.univ premB T := by
      refine ⟨trivial, fun p hp => ?_⟩
      show (!b) = p
      cases b <;> cases p <;> simp_all
    have := hx (!b) hmem
    simp [RB] at this
  · apply h {false} (Set.ssubset_univ_iff.2 (by
      intro he; have : true ∈ ({false} : Set Bool) := he ▸ trivial; simp at this))
    refine ⟨true, fun m hm => ?_⟩
    have : m = «false» := hm.2 false rfl
    exact ⟨rfl, this⟩

end General

/-! ## Agreement premises on the obstruction catalogue -/

section Agree
variable {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ}

/-- Premise `i` at an obstruction: all its members agree at `i`. -/
def agreePrem (i : ι) (O : Set (ι → β)) : Prop := ∀ x ∈ O, ∀ y ∈ O, x i = y i

theorem agreeExcludes_iff_determines [Nonempty γ] (J : Set ι) :
    Excludes (Obs (mentionSome (fun x b => f x = b)) D) agreePrem (fun _ => ()) Set.univ J ↔
      Support.Relevance.Determines D f J := by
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

theorem agreeSupport_iff [Nonempty γ] (C S : Set ι) :
    IsSupport (Obs (mentionSome (fun x b => f x = b)) D) agreePrem (fun _ => ()) Set.univ C S ↔
      S ⊆ C ∧ Support.Relevance.Determines D f S ∧ ∀ T, T ⊂ S → ¬ Support.Relevance.Determines D f T := by
  unfold IsSupport
  simp only [agreeExcludes_iff_determines]

end Agree

end Cascade.Support.Resolution.Limits.ObstructionCatalogue
