import Cascade.Observation
import Inquiry.Resolution
import Mathlib.Tactic
import CascadeMemory.Inquiry.DisturbingTests.ExperimentPlans
import CascadeMemory.Inquiry.Schema.OutcomeCells

open Cascade.Inquiry.DisturbingTests (more_informative_iff)

/-!
# The order of observations by the issues they resolve

On a fixed family `Γ`, a deterministic observation `u` resolves every issue that `v` resolves iff `u` resolves the
issue "`v` is constant", iff `u` refines `v`'s kernel on `Γ` (`Cascade.Observation.Resolves Γ u v`).  Here an issue is
downward closed and contains `∅` (`issue_order_iff_resolves`).  The same holds for every class of such issues that
contains "`v` is constant" (`order_iff_resolves`), for instance those that contain every singleton
(`constIssue_isIssue`).  For questions in place of issues this is
`Cascade.Inquiry.DisturbingTests.more_informative_iff`, and the two orders coincide (`question_order_iff_issue_order`).

* `ResolvesIssue Γ u I` : every outcome cell `{m ∈ Γ | u m = o}` (for *every* `o`, realized or not)
  lies in `I`.
* `constIssue v` : states on which `v` is pairwise constant.  It differs from
  `Inquiry.Resolution.partIssue v` exactly when `v`'s outcome type is empty
  (`partIssue_eq_constIssue_iff`).
* `DownIssue I` : `∅ ∈ I` and `I` downward closed; `IsIssue` additionally asks every
  singleton (`cover`), which plays no role here.

Hypotheses:
* downward closure cannot be dropped (`down_needed`);
* `∅ ∈ I` is redundant given downward closure whenever `O₂` is nonempty (`mono_of_down`), in particular whenever
  `M` is (`down_order_iff_resolves`), and is needed only when `O₂` is empty and `O₁` is not (`empty_mem_needed`).
-/

namespace Cascade.Inquiry.Issues.ExperimentOrder

open Cascade.Observation _root_.Inquiry.Resolution

variable {M O₁ O₂ : Type}

/-- `u` resolves the issue `I` on `Γ`: every outcome cell, realized or not, is in `I`. -/
def ResolvesIssue (Γ : Set M) (u : M → O₁) (I : Issue M) : Prop := ∀ o, Schema.OutcomeCells.cell Γ u o ∈ I

/-- The issue "what is `v`?": the states on which `v` is pairwise constant. -/
def constIssue (v : M → O₂) : Issue M := {s | ∀ m ∈ s, ∀ n ∈ s, v m = v n}

/-- Downward closed and containing `∅` (`IsIssue` without `cover`). -/
structure DownIssue (I : Issue M) : Prop where
  empty_mem : (∅ : Set M) ∈ I
  down : ∀ s t, t ⊆ s → s ∈ I → t ∈ I

theorem DownIssue.of_isIssue {I : Issue M} (h : IsIssue I) : DownIssue I :=
  ⟨h.empty_mem, h.down⟩

theorem constIssue_isIssue (v : M → O₂) : IsIssue (constIssue v) :=
  ⟨fun _ h => absurd h (Set.notMem_empty _),
   fun _ _ hts hs m hm n hn => hs m (hts hm) n (hts hn),
   fun _ _ hm _ hn => by rw [Set.mem_singleton_iff.mp hm, Set.mem_singleton_iff.mp hn]⟩

theorem constIssue_downIssue (v : M → O₂) : DownIssue (constIssue v) :=
  .of_isIssue (constIssue_isIssue v)

theorem resolvesIssue_self (Γ : Set M) (v : M → O₂) : ResolvesIssue Γ v (constIssue v) :=
  fun _ _ hm _ hn => hm.2.trans hn.2.symm

/-! ## Resolving `constIssue v` is kernel refinement on `Γ` -/

theorem resolvesIssue_constIssue_iff_resolves (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    ResolvesIssue Γ u (constIssue v) ↔ Resolves Γ u v := by
  constructor
  · intro h m hm n hn huv
    exact h (u m) m ⟨hm, rfl⟩ n ⟨hn, huv.symm⟩
  · rintro h o m ⟨hm, hmo⟩ n ⟨hn, hno⟩
    exact h m hm n hn (hmo.trans hno.symm)

/-! ## Monotonicity -/

theorem mono (Γ : Set M) {u : M → O₁} {v : M → O₂} (huv : Resolves Γ u v)
    {I : Issue M} (hI : DownIssue I) (hv : ResolvesIssue Γ v I) : ResolvesIssue Γ u I := by
  intro o
  by_cases hne : (Schema.OutcomeCells.cell Γ u o).Nonempty
  · obtain ⟨m, hm, hmo⟩ := hne
    refine hI.down _ _ ?_ (hv (v m))
    rintro n ⟨hn, hno⟩
    exact ⟨hn, huv n hn m hm (hno.trans hmo.symm)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact hI.empty_mem

theorem mono_of_down [Nonempty O₂] (Γ : Set M) {u : M → O₁} {v : M → O₂}
    (huv : Resolves Γ u v) {I : Issue M} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (hv : ResolvesIssue Γ v I) : ResolvesIssue Γ u I :=
  mono Γ huv ⟨hdown _ _ (Set.empty_subset _) (hv (Classical.arbitrary O₂)), hdown⟩ hv

/-! ## The issue order is resolution of `constIssue v` -/

theorem order_iff_resolves (Γ : Set M) (u : M → O₁) (v : M → O₂) {𝓒 : Set (Issue M)} (hv : constIssue v ∈ 𝓒)
    (h𝓒 : ∀ I ∈ 𝓒, DownIssue I) :
    (∀ I ∈ 𝓒, ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔ Resolves Γ u v :=
  ⟨fun h => (resolvesIssue_constIssue_iff_resolves Γ u v).1 (h _ hv (resolvesIssue_self Γ v)),
    fun h _ hI => mono Γ h (h𝓒 _ hI)⟩

theorem issue_order_iff_resolves (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    (∀ I : Issue M, DownIssue I → ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔ Resolves Γ u v :=
  order_iff_resolves Γ u v (𝓒 := {I | DownIssue I}) (constIssue_downIssue v) fun _ h => h

theorem down_order_iff_resolves [Nonempty O₂] (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    (∀ I : Issue M, (∀ s t, t ⊆ s → s ∈ I → t ∈ I) →
        ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔ Resolves Γ u v := by
  constructor
  · intro h
    exact (resolvesIssue_constIssue_iff_resolves Γ u v).mp
      (h _ (constIssue_downIssue v).down (resolvesIssue_self Γ v))
  · intro h I hI hv
    exact mono_of_down Γ h hI hv

/-! ## Witnesses: which hypotheses are needed -/

theorem down_needed :
    let I : Issue Bool := {Set.univ, ∅}
    (∅ : Set Bool) ∈ I ∧ Resolves Set.univ (id : Bool → Bool) (fun _ => ()) ∧
      ResolvesIssue Set.univ (fun _ : Bool => ()) I ∧
      ¬ ResolvesIssue Set.univ (id : Bool → Bool) I := by
  intro I
  refine ⟨Or.inr rfl, fun _ _ _ _ _ => rfl, fun _ => Or.inl ?_, fun h => ?_⟩
  · ext m; simp [Schema.OutcomeCells.cell]
  · rcases h true with h1 | h1
    · have : false ∈ Schema.OutcomeCells.cell (Set.univ : Set Bool) id «true» := by rw [h1]; trivial
      simp [Schema.OutcomeCells.cell] at this
    · have : true ∈ Schema.OutcomeCells.cell (Set.univ : Set Bool) id «true» := by simp [Schema.OutcomeCells.cell]
      rw [h1] at this; exact this

theorem empty_mem_needed :
    let I : Issue Empty := ∅
    (∀ s t, t ⊆ s → s ∈ I → t ∈ I) ∧
      Resolves Set.univ (fun _ : Empty => ()) (id : Empty → Empty) ∧
      ResolvesIssue Set.univ (id : Empty → Empty) I ∧
      ¬ ResolvesIssue Set.univ (fun _ : Empty => ()) I := by
  intro I
  exact ⟨fun _ _ _ h => h, fun m => m.elim, fun o => o.elim, fun h => h ()⟩

/-- For an inhabited `M` the type `O₂` is inhabited, and downward closure is enough. -/
example [Nonempty M] (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    (∀ I : Issue M, (∀ s t, t ⊆ s → s ∈ I → t ∈ I) → ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔ Resolves Γ u v :=
  have : Nonempty O₂ := .map v ‹_›
  down_order_iff_resolves Γ u v

/-! ## `constIssue` versus `partIssue` -/

theorem partIssue_eq_constIssue_iff (v : M → O₂) :
    partIssue v = constIssue v ↔ Nonempty O₂ := by
  constructor
  · intro h
    have : (∅ : Set M) ∈ partIssue v := h ▸ (constIssue_downIssue v).empty_mem
    obtain ⟨a, -⟩ := this
    exact ⟨a⟩
  · rintro ⟨a⟩
    ext s
    constructor
    · rintro ⟨b, hb⟩ m hm n hn
      rw [hb m hm, hb n hn]
    · intro hs
      by_cases hne : s.Nonempty
      · obtain ⟨m, hm⟩ := hne
        exact ⟨v m, fun n hn => hs n hn m hm⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact ⟨a, fun _ h => absurd h (Set.notMem_empty _)⟩

theorem resolves_and_not_resolvesIssue_partIssue :
    Resolves Set.univ (fun _ : Empty => ()) (id : Empty → Empty) ∧
      ¬ ResolvesIssue Set.univ (fun _ : Empty => ()) (partIssue (id : Empty → Empty)) := by
  refine ⟨fun m => m.elim, fun h => ?_⟩
  obtain ⟨a, -⟩ := h ()
  exact a.elim

/-! ## The question order -/

theorem question_order_iff_issue_order (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    (∀ (B : Type) (q : M → B), Resolves Γ v q → Resolves Γ u q) ↔
      (∀ I : Issue M, DownIssue I → ResolvesIssue Γ v I → ResolvesIssue Γ u I) :=
  (more_informative_iff Γ u v).trans (issue_order_iff_resolves Γ u v).symm

/-! ## Small examples -/

/-- Coordinates: the first coordinate of `Bool × Bool` refines `fun m => m.1 && true` but not
the identity. -/
example : Resolves Set.univ (fun m : Bool × Bool => m.1) (fun m => m.1 && true) := by
  intro m _ n _ h; simp [h]

example : ¬ ResolvesIssue Set.univ (fun m : Bool × Bool => m.1) (constIssue id) := by
  intro h
  have := h true (true, true) ⟨trivial, rfl⟩ (true, false) ⟨trivial, rfl⟩
  simp at this

/-- The identity resolves an issue that is not of the form `constIssue q`. -/
example : ResolvesIssue Set.univ (id : Bool × Bool → Bool × Bool)
    {s | s ⊆ {m | m.1 = true} ∨ s ⊆ {m | m.2 = true} ∨ s ⊆ {m | m.1 = false ∧ m.2 = false}} := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> simp [Schema.OutcomeCells.cell, Set.subset_def]

end Cascade.Inquiry.Issues.ExperimentOrder
