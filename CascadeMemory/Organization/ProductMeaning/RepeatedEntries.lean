import CascadeMemory.Organization.ProductMeaning.OptionalComponents
import CascadeMemory.Reference.Placement.BearersAndBlobs

/-!
# A well-formed organization has no value with one bearer in three positions

The disjointness clause of well-formedness compares strict descendants only, so two components may share an atomic blob
that is itself an immediate part of the whole (`Cascade.FinHigraph.Separations.sigmaPlus_degenerate`).  Three components
cannot share a bearer: no tuple in the meaning of a blob has it as an entry three times (`not_three_entries`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ProductMeaning.RepeatedEntries

open FinHigraph List

theorem exists_sublist_of_forall₂ {α β : Type} {R : α → β → Prop} {l : List α} {m m' : List β} (h : List.Forall₂ R l m)
    (hs : m' <+ m) : ∃ l', l' <+ l ∧ List.Forall₂ R l' m' := by
  induction h generalizing m' with
  | nil => exact ⟨[], .refl _, by rw [List.sublist_nil.1 hs]; exact .nil⟩
  | cons r _ ih =>
    cases hs with
    | cons _ hs => obtain ⟨l', a, b⟩ := ih hs; exact ⟨l', a.cons _, b⟩
    | cons_cons _ hs => obtain ⟨l', a, b⟩ := ih hs; exact ⟨_, a.cons_cons _, .cons r b⟩

theorem not_three_entries (O : Org) (hw : O.wellFormed = true) {x : Fin O.n} {vs : List (Value ℕ)} (b : ℕ)
    (h : OrdMeans O.H O.μ x (.tup vs)) : ¬ [.atom b, .atom b, .atom b] <+ vs := by
  intro hs
  generalize e : Value.tup vs = v at h
  induction h using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | atom => cases e
  | union _ _ _ _ ih => exact ih e
  | nil => trivial
  | cons => trivial
  | @prod x _ hp ht =>
    cases e
    have hc := O.acyclic_of_wellFormed hw
    have hd : O.H.disjointSource = true := by simp only [Org.wellFormed, Bool.and_eq_true] at hw; exact hw.1.2
    simp only [disjointSource, decide_eq_true_eq] at hd
    obtain ⟨l, hl, hR⟩ := exists_sublist_of_forall₂ ((ordMeansTup_iff _ _ _ _).1 ht) hs
    have hn : l.Nodup := hl.nodup (List.nodup_dedup _)
    rcases hR with _ | ⟨⟨y₁, h₁, m₁⟩, _ | ⟨⟨y₂, h₂, m₂⟩, _ | ⟨⟨y₃, h₃, m₃⟩, _ | _⟩⟩⟩
    rw [mem_component_iff] at h₁ h₂ h₃
    obtain ⟨a, s₁, ha, hb⟩ := constituent_of_means_atom _ _ m₁
    obtain ⟨a₂, s₂, ha₂, hb₂⟩ := constituent_of_means_atom _ _ m₂
    obtain ⟨a₃, s₃, ha₃, hb₃⟩ := constituent_of_means_atom _ _ m₃
    obtain rfl := Reference.Placement.atomic_placement_unique O hw ha ha₂ hb hb₂
    obtain rfl := Reference.Placement.atomic_placement_unique O hw ha ha₃ hb hb₃
    rw [O.H.subStar_iff_mem_desc hc, List.mem_cons] at s₁ s₂ s₃
    have key : ∀ y ∈ O.H.sub x, ∀ z ∈ O.H.sub x, O.H.comp x y ≠ O.H.comp x z → a ∈ O.H.desc y → a ∉ O.H.desc z :=
      fun y hy z hz hne => hd x y hy z hz hne a
    grind

end Cascade.Organization.ProductMeaning.RepeatedEntries
