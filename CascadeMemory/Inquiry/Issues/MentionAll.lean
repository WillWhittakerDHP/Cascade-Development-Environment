import CascadeMemory.Histories.Edits.MissingInformation
import CascadeMemory.Inquiry.Issues.ObstructionBreaking

/-!
# Establishing every acceptable response

`mentionAll R` is the partition issue of the map `wholesOf R` from a situation to its set of acceptable responses.  It
is an issue (`isIssue_mentionAll`), and a state belongs to it iff whatever is acceptable somewhere in the state is
acceptable throughout it (`mem_mentionAll_iff`).  On a nonempty state in `mentionAll R`, some response is established
iff some response is acceptable somewhere in the state (`mem_mentionSome_iff_of_mentionAll`).  A restriction that
comes to resolve `mentionAll R` enlarges what is acceptable throughout or shrinks what is acceptable somewhere
(`upGrows_or_exShrinks_of_mentionAll`), and either can happen alone (`mentionAll_progress_independent`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.MentionAll

open _root_.Inquiry.Resolution _root_.Organization.Incidence MentionSome ObstructionBreaking

variable {M A : Type}

/-- The states in which every situation has the same set of acceptable responses. -/
def mentionAll (R : M → A → Prop) : Issue M := partIssue (wholesOf R)

theorem isIssue_mentionAll (R : M → A → Prop) : IsIssue (mentionAll R) :=
  (isIssue_mentionSome_iff fun m a => wholesOf R m = a).2 ⟨⟨∅⟩, fun _ => ⟨_, rfl⟩⟩

theorem mem_mentionAll_iff (R : M → A → Prop) (Γ : Set M) : Γ ∈ mentionAll R ↔ exImg R Γ ⊆ up R Γ := by
  constructor
  · rintro ⟨S, hS⟩ a ⟨m, hm, ha⟩ n hn
    exact ((hS n hn).trans (hS m hm).symm).ge ha
  · exact fun h => ⟨up R Γ, fun m hm => Set.Subset.antisymm (fun a ha => h ⟨m, hm, ha⟩) fun a ha => ha hm⟩

theorem mem_mentionAll_iff_eq (R : M → A → Prop) {Γ : Set M} (hΓ : Γ.Nonempty) :
    Γ ∈ mentionAll R ↔ up R Γ = exImg R Γ :=
  (mem_mentionAll_iff R Γ).trans ⟨(up_subset_exImg R hΓ).antisymm, fun h => h.ge⟩

theorem mem_mentionSome_iff_of_mentionAll {R : M → A → Prop} {Γ : Set M} (hΓ : Γ.Nonempty) (h : Γ ∈ mentionAll R) :
    Γ ∈ mentionSome R ↔ (exImg R Γ).Nonempty := by
  obtain ⟨S, hS, hiff⟩ := Histories.Edits.Examples.MissingA4.mentionSome_of_mentionAll hΓ h
  obtain ⟨m, hm⟩ := hΓ
  exact hiff.trans ⟨fun ⟨a, ha⟩ => ⟨a, m, hm, (hS m hm).ge ha⟩, fun ⟨a, n, hn, ha⟩ => ⟨a, (hS n hn).le ha⟩⟩

theorem mentionAll_subset_mentionSome [Nonempty A] {R : M → A → Prop} (hR : ∀ m, ∃ a, R m a) :
    mentionAll R ⊆ mentionSome R := by
  intro Γ h
  obtain rfl | ⟨m, hm⟩ := Γ.eq_empty_or_nonempty
  · exact (empty_mem_mentionSome_iff R).2 ‹_›
  · exact (mem_mentionSome_iff_of_mentionAll ⟨m, hm⟩ h).2 ((hR m).imp fun _ ha => ⟨m, hm, ha⟩)

theorem mentionAll_graph [Nonempty A] (q : M → A) : mentionAll (fun m a => q m = a) = partIssue q := by
  refine Set.Subset.antisymm (mentionAll_subset_mentionSome fun m => ⟨q m, rfl⟩) ?_
  exact fun Γ ⟨a, ha⟩ => ⟨{a}, fun m hm => Set.ext fun b => by simp [wholesOf, ha m hm, eq_comm]⟩

theorem upGrows_or_exShrinks_of_mentionAll {R : M → A → Prop} {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ)
    (h : Γ ∉ mentionAll R) (h' : Γ' ∈ mentionAll R) : UpGrows R Γ Γ' ∨ ExShrinks R Γ Γ' := by
  by_contra hc
  simp only [UpGrows, ExShrinks, Set.ssubset_def, up_antitone R hsub, exImg_mono R hsub, true_and, not_or,
    not_not] at hc
  exact h ((mem_mentionAll_iff R Γ).2 (hc.2.trans (((mem_mentionAll_iff R Γ').1 h').trans hc.1)))

theorem mentionAll_progress_independent :
    let R : Bool → Bool → Prop := fun m a => a = false ∨ m = true
    Set.univ ∈ mentionSome R ∧ Set.univ ∉ mentionAll R ∧
      ({true} ∈ mentionAll R ∧ UpGrows R Set.univ {true} ∧ ¬ ExShrinks R Set.univ {true}) ∧
      ({false} ∈ mentionAll R ∧ ¬ UpGrows R Set.univ {false} ∧ ExShrinks R Set.univ {false}) := by
  intro R
  refine ⟨⟨false, fun _ _ => .inl rfl⟩, fun ⟨S, hS⟩ => ?_, ⟨⟨_, fun _ h => congrArg _ h⟩, ?_, ?_⟩,
    ⟨_, fun _ h => congrArg _ h⟩, ?_, ?_⟩
  · have : wholesOf R false = wholesOf R true := (hS _ trivial).trans (hS _ trivial).symm
    simpa [wholesOf, R] using Set.ext_iff.1 this true
  all_goals first
    | rw [upGrows_iff _ (Set.subset_univ _)]
    | rw [exShrinks_iff _ (Set.subset_univ _)]
  all_goals simp [R]

end Cascade.Inquiry.Issues.MentionAll
