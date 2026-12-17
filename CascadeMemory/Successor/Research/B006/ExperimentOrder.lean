import Cascade.Observation
import Inquiry.Resolution
import Mathlib.Tactic

/-!
# Experiment order, issue version (B006, formalizer-3)

Nothing here is adopted.  Issue version of the B3-A09 finding `2026-12-04-a09-experiment-order`
(`B3A09.Experiments.more_informative_iff`, exp:8546faa9…): on a fixed family `Γ`, a deterministic
observation `u` resolves every issue that `v` resolves iff `u` resolves the issue "v is constant",
iff `u` refines `v`'s kernel on `Γ` (Cascade's `Resolves Γ u v`).

* `ResolvesIssue Γ u I` : every outcome cell `{m ∈ Γ | u m = o}` (for *every* `o`, realized or not)
  lies in `I`.
* `constIssue v` : states on which `v` is pairwise constant.  It differs from Cascade's
  `Inquiry.Resolution.partIssue v` exactly when `v`'s outcome type is empty
  (`partIssue_eq_constIssue_iff`).
* `DownIssue I` : `∅ ∈ I` and `I` downward closed; Cascade's `IsIssue` additionally asks every
  singleton (`cover`), which plays no role here.

Hypotheses, exactly:
* downward closure is necessary (`down_needed`);
* `∅ ∈ I` is redundant given downward closure whenever `O₂` is nonempty (`mono_of_down`), and is
  needed only when `O₂` is empty and `O₁` is not (`empty_mem_needed`,
  `issue_order_iff_down_only_fails`).
-/

namespace B006.ExperimentOrder

open Cascade.Observation Inquiry.Resolution

variable {M O₁ O₂ : Type}

/-- The cell of `u` at outcome `o` on `Γ` (possibly empty, when `o` is unrealized on `Γ`). -/
def cell (Γ : Set M) (u : M → O₁) (o : O₁) : Set M := {m | m ∈ Γ ∧ u m = o}

/-- `u` resolves the issue `I` on `Γ`: every outcome cell, realized or not, is in `I`. -/
def ResolvesIssue (Γ : Set M) (u : M → O₁) (I : Issue M) : Prop := ∀ o, cell Γ u o ∈ I

/-- The issue "what is `v`?": the states on which `v` is pairwise constant. -/
def constIssue (v : M → O₂) : Issue M := {s | ∀ m ∈ s, ∀ n ∈ s, v m = v n}

/-- Downward closed and containing `∅` (Cascade's `IsIssue` without `cover`). -/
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

/-- Every observation resolves the issue of its own value. -/
theorem resolvesIssue_self (Γ : Set M) (v : M → O₂) : ResolvesIssue Γ v (constIssue v) :=
  fun _ _ hm _ hn => hm.2.trans hn.2.symm

/-! ## Item 2: resolving `constIssue v` is kernel refinement on `Γ` -/

theorem resolvesIssue_constIssue_iff (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    ResolvesIssue Γ u (constIssue v) ↔ ∀ m ∈ Γ, ∀ n ∈ Γ, u m = u n → v m = v n := by
  constructor
  · intro h m hm n hn huv
    exact h (u m) m ⟨hm, rfl⟩ n ⟨hn, huv.symm⟩
  · rintro h o m ⟨hm, hmo⟩ n ⟨hn, hno⟩
    exact h m hm n hn (hmo.trans hno.symm)

/-- Item 2 in Cascade's vocabulary: the right side is `Cascade.Observation.Resolves Γ u v`. -/
theorem resolvesIssue_constIssue_iff_resolves (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    ResolvesIssue Γ u (constIssue v) ↔ Resolves Γ u v :=
  resolvesIssue_constIssue_iff Γ u v

/-! ## Monotonicity, with exact hypotheses -/

/-- If `u` refines `v` on `Γ`, then `u` resolves every downward-closed `I` containing `∅`
that `v` resolves. -/
theorem mono (Γ : Set M) {u : M → O₁} {v : M → O₂} (huv : Resolves Γ u v)
    {I : Issue M} (hI : DownIssue I) (hv : ResolvesIssue Γ v I) : ResolvesIssue Γ u I := by
  intro o
  by_cases hne : (cell Γ u o).Nonempty
  · obtain ⟨m, hm, hmo⟩ := hne
    refine hI.down _ _ ?_ (hv (v m))
    rintro n ⟨hn, hno⟩
    exact ⟨hn, huv n hn m hm (hno.trans hmo.symm)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact hI.empty_mem

/-- With `O₂` nonempty, `∅ ∈ I` is not needed: it follows from downward closure and any cell of
`v` being in `I`. -/
theorem mono_of_down [Nonempty O₂] (Γ : Set M) {u : M → O₁} {v : M → O₂}
    (huv : Resolves Γ u v) {I : Issue M} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (hv : ResolvesIssue Γ v I) : ResolvesIssue Γ u I :=
  mono Γ huv ⟨hdown _ _ (Set.empty_subset _) (hv (Classical.arbitrary O₂)), hdown⟩ hv

/-! ## Item 1: the issue order is resolution of `constIssue v` -/

/-- **Item 1.**  `u` resolves every downward-closed issue containing `∅` that `v` resolves iff
`u` resolves `constIssue v`.  Outcome types arbitrary (possibly empty). -/
theorem issue_order_iff (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    (∀ I : Issue M, DownIssue I → ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔
      ResolvesIssue Γ u (constIssue v) := by
  constructor
  · intro h
    exact h _ (constIssue_downIssue v) (resolvesIssue_self Γ v)
  · intro h I hI hv
    exact mono Γ ((resolvesIssue_constIssue_iff_resolves Γ u v).mp h) hI hv

/-- Items 1 and 2 combined: the issue order is kernel refinement on `Γ`. -/
theorem issue_order_iff_resolves (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    (∀ I : Issue M, DownIssue I → ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔
      Resolves Γ u v :=
  (issue_order_iff Γ u v).trans (resolvesIssue_constIssue_iff_resolves Γ u v)

/-- The same order quantifying over Cascade's `IsIssue` (which adds `cover`): `cover` is
irrelevant, since `constIssue v` has it. -/
theorem isIssue_order_iff_resolves (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    (∀ I : Issue M, IsIssue I → ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔
      Resolves Γ u v := by
  constructor
  · intro h
    exact (resolvesIssue_constIssue_iff_resolves Γ u v).mp
      (h _ (constIssue_isIssue v) (resolvesIssue_self Γ v))
  · intro h I hI hv
    exact mono Γ h (.of_isIssue hI) hv

/-- With `O₂` nonempty the order over merely downward-closed issues is the same. -/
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

/-- **Downward closure is necessary.**  `M = Bool`, `u = id` refines `v = const ()`, `I = {univ, ∅}`
contains `∅`, `v` resolves `I`, but `u` does not (the cell `{true}` is missing). -/
theorem down_needed :
    let I : Issue Bool := {Set.univ, ∅}
    (∅ : Set Bool) ∈ I ∧ Resolves Set.univ (id : Bool → Bool) (fun _ => ()) ∧
      ResolvesIssue Set.univ (fun _ : Bool => ()) I ∧
      ¬ ResolvesIssue Set.univ (id : Bool → Bool) I := by
  intro I
  refine ⟨Or.inr rfl, fun _ _ _ _ _ => rfl, fun _ => Or.inl ?_, fun h => ?_⟩
  · ext m; simp [cell]
  · rcases h true with h1 | h1
    · have : false ∈ cell (Set.univ : Set Bool) id true := by rw [h1]; trivial
      simp [cell] at this
    · have : true ∈ cell (Set.univ : Set Bool) id true := by simp [cell]
      rw [h1] at this; exact this

/-- **`∅ ∈ I` is needed when `O₂` is empty and `O₁` is not.**  `M = O₂ = Empty`, `O₁ = Unit`:
`I = ∅` (no states at all) is downward closed, `v` resolves it vacuously, `u` refines `v`
vacuously, but `u`'s unrealized outcome `()` has cell `∅ ∉ I`. -/
theorem empty_mem_needed :
    let I : Issue Empty := ∅
    (∀ s t, t ⊆ s → s ∈ I → t ∈ I) ∧
      Resolves Set.univ (fun _ : Empty => ()) (id : Empty → Empty) ∧
      ResolvesIssue Set.univ (id : Empty → Empty) I ∧
      ¬ ResolvesIssue Set.univ (fun _ : Empty => ()) I := by
  intro I
  exact ⟨fun _ _ _ h => h, fun m => m.elim, fun o => o.elim, fun h => h ()⟩

/-- Hence item 1 with the class "downward closed" only (no `∅ ∈ I`) is false in general. -/
theorem issue_order_iff_down_only_fails :
    ¬ ((∀ I : Issue Empty, (∀ s t, t ⊆ s → s ∈ I → t ∈ I) →
          ResolvesIssue Set.univ (id : Empty → Empty) I →
          ResolvesIssue Set.univ (fun _ : Empty => ()) I) ↔
        ResolvesIssue Set.univ (fun _ : Empty => ()) (constIssue (id : Empty → Empty))) := by
  intro h
  obtain ⟨hd, -, hv, hu⟩ := empty_mem_needed
  exact hu (h.mpr (fun o => fun m => m.elim) _ hd hv)

/-! ## `constIssue` versus Cascade's `partIssue` -/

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

/-- With `partIssue` instead of `constIssue`, item 2 fails at empty outcome types: `u` refines `v`
but does not resolve `partIssue v` (`M = O₂ = Empty`, `O₁ = Unit`). -/
theorem partIssue_item2_fails :
    Resolves Set.univ (fun _ : Empty => ()) (id : Empty → Empty) ∧
      ¬ ResolvesIssue Set.univ (fun _ : Empty => ()) (partIssue (id : Empty → Empty)) := by
  refine ⟨fun m => m.elim, fun h => ?_⟩
  obtain ⟨a, -⟩ := h ()
  exact a.elim

/-! ## Item 3: the deterministic question version (A09) is a corollary -/

/-- A question `q` is resolved iff its issue `constIssue q` is. -/
theorem resolves_iff_resolvesIssue (Γ : Set M) (u : M → O₁) {B : Type} (q : M → B) :
    Resolves Γ u q ↔ ResolvesIssue Γ u (constIssue q) :=
  (resolvesIssue_constIssue_iff_resolves Γ u q).symm

/-- **A09's `more_informative_iff`, re-derived from the issue version** (same statement as
`B3A09.Experiments.more_informative_iff` at exp:8546faa9…, with `u, v` for `o₁, o₂`):
questions are the issues `constIssue q`, so restricting item 1 to them gives the question order,
and the issue order implies it. -/
theorem more_informative_iff (Γ : Set M) (u : M → O₁) (v : M → O₂) :
    (∀ (B : Type) (q : M → B), Resolves Γ v q → Resolves Γ u q) ↔ Resolves Γ u v := by
  constructor
  · intro h; exact h O₂ v (fun _ _ _ _ h => h)
  · intro h B q hq
    rw [resolves_iff_resolvesIssue] at hq ⊢
    exact (issue_order_iff_resolves Γ u v).mpr h _ (constIssue_downIssue q) hq

/-- The question order and the issue order coincide (both are `Resolves Γ u v`). -/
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

/-- A non-question issue (mention-some style, not of the form `constIssue q`) is transported too:
`I = {s | s ⊆ {m | m.1} ∨ s ⊆ {m | m.2}}` is resolved by the identity, hence by anything finer. -/
example : ResolvesIssue Set.univ (id : Bool × Bool → Bool × Bool)
    {s | s ⊆ {m | m.1 = true} ∨ s ⊆ {m | m.2 = true} ∨ s ⊆ {m | m.1 = false ∧ m.2 = false}} := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> simp [cell, Set.subset_def]

end B006.ExperimentOrder
