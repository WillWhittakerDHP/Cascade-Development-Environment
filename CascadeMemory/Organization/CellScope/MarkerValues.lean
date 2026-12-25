import Mathlib.Data.Fin.VecNotation
import CascadeMemory.Organization.CellGen.ReadProfile
import CascadeMemory.Organization.CellScope.Completion

/-!
# What the listing marker's values say, and the kinds of negative

* `cellScope_listed_iff`: the exact conditions for `listed`.
* `listingStable_of_unclassifiedAlong`: `unclassifiedAlong` is returned only for listing-stable questions.
* At the root `listed` asks for a class of every existing perspective (`root_placed_of_listed` states one), and one
  class of any of them already fixes the root atom (`constituent_completion_iff`), so a stable question can be marked
  (`root_overmarks`).
* `listing_turns_no_into_yes`: listing an unlisted candidate can turn *no* into *yes*.
* `negative_kinds`: a negative at a class has exactly one of four kinds, the bearer being unlisted, or listed in no
  class, or in some class but none of this perspective, or in another class of this perspective.
* `conflicting_classes`: a listed bearer in two classes gets *yes* at each, and under a constraint making the classes
  exclusive no interpretation is admissible.
* `holds_agree_iff_classPred`: when two specifications with the same perspectives and classes agree on an atom at a
  class blob and a bearer both list.

`EntryRecord.spec`, in `DecidedEntries.lean`, makes every entry other than *yes* a non-membership, so an open or
conflicting entry falls under the four kinds like a *no*; `EntryRecord.entriesRead` names these entries.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen
open Cascade.Examples.Supplied (world world_admissible)

variable (S : Spec) {I : Input} {q : Question}

theorem cellScope_listed_iff : S.cellScope I q = .listed ↔
    (∀ b ∈ I.toA.candBearers, b ∈ S.bs) ∧ (∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound) ∧
      ∀ p ∈ S.readPersps I q, ∀ b ∈ I.toA.candBearers, S.inPersp p b = true := by
  refine ⟨fun h => ⟨(S.cellScope_listed h).1, (S.cellScope_listed h).2, S.cellScope_listed_covered h⟩, ?_⟩
  rintro ⟨hb, hk, hp⟩
  unfold Spec.cellScope
  dsimp only
  rw [if_neg (by simpa using hb), if_neg (by simpa using hk), if_neg (by simpa [Spec.gaps] using hp)]

theorem root_placed_of_listed (h : S.cellScope I q = .listed) (hnp : 0 < S.np)
    (h0 : ∃ k ∈ relevantKeys I.toA q, k.whole = 0) {b : Nat} (hb : b ∈ I.toA.candBearers) :
    ∃ k < S.K, S.ks.getD k 0 < S.np ∧ S.cls k b = true := by
  obtain ⟨κ, hκ, e⟩ := h0
  have hp : 0 ∈ S.readPersps I q := List.mem_dedup.2 (List.mem_flatMap.2
    ⟨κ.whole, List.mem_map_of_mem hκ, by simp [e, hnp]⟩)
  have := ((cellScope_listed_iff S).1 h).2.2 0 hp b hb
  simp only [Spec.inPersp, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨k, hk, e, hc⟩ := this
  exact ⟨k, hk, by omega, hc⟩

theorem listingStable_of_unclassifiedAlong {g : List (Nat × List Nat)}
    (h : S.cellScope I q = .unclassifiedAlong g ∨ cellScopeC S I q = .unclassifiedAlong g) : ListingStable S I q := by
  suffices (∀ b ∈ I.toA.candBearers, b ∈ S.bs) ∧ ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound from
    fun S' hS => (listing_invariantC hS I q this.1 this.2).symm
  rcases h with h | h
  · unfold Spec.cellScope at h
    dsimp only at h
    split_ifs at h with h₁ h₂
    have h₂ : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound := by simpa using h₂
    exact ⟨by simpa using h₁, fun k hk => h₂ k (relevantKeysC_subset _ _ k hk)⟩
  · unfold cellScopeC at h
    dsimp only at h
    split_ifs at h with h₁ h₂
    exact ⟨by simpa using h₁, by simpa using h₂⟩

/-- Two perspectives of one class each, and a listed bearer in the first class only. -/
def rootSpec : Spec := ⟨2, [0, 1], [10], fun k b => k == 0 && b == 10⟩

theorem root_overmarks :
    let I : Input := ⟨1, [[some 10]], rootSpec.org, [], [], [], []⟩
    let q : Question := ⟨.denotes (.d 0), .constituent 0 (.d 0)⟩
    (∀ S', Spec.ListingExtension rootSpec S' → semanticAnswer { I with org := S'.org } q = .determined .yes) ∧
      rootSpec.cellScope I q = .unclassifiedAlong [(1, [10])] ∧
      cellScopeC rootSpec I q = .unclassifiedAlong [(1, [10])] := by
  intro I q
  have hm : rootSpec.cellScope I q = .unclassifiedAlong [(1, [10])] := by decide
  refine ⟨fun S' h => ?_, hm, ?_⟩
  · rw [listingStable_of_unclassifiedAlong _ (.inl hm) S' h, Organization.Atoms.semanticAnswer_eq]
    refine verdict_yes ⟨world [some 10], world_admissible rfl rfl _ rfl (by decide)⟩ fun W hA => ?_
    have : rootSpec.org.atoms.constituent 0 10 := (constituent_iff_readsClass (by decide) 10).2
      ⟨by decide, 0, by simp [ReadsClass, rootSpec, Spec.K], by decide⟩
    simp [q, fsemA, Tm.eval, ref0 hA (by decide : 0 < 1) rfl, this]
  · have : relevantKeysC I.toA q = [.constituent 0] := by simp [relevantKeysC, ckeys, q, I, Input.toA]
    unfold cellScopeC gapsC readPerspsC; rw [this]; decide

theorem constituent_class_iff {k : Nat} (hk : k < S.K) (b : Nat) :
    S.org.atoms.constituent (1 + S.np + k) b ↔ b ∈ S.bs ∧ S.cls k b = true := by
  rw [S.constituent_classBlob_iff (by unfold Spec.classBlobBound; omega), Spec.ClassPred, if_neg (by omega),
    if_neg (by omega), show 1 + S.np + k - 1 - S.np = k by omega]

theorem listing_turns_no_into_yes : ∃ S S' : Spec, Spec.ListingExtension S S' ∧
    let I : Input := ⟨1, [[some 13]], S.org, [], [], [], []⟩
    (∀ k ∈ relevantKeys I.toA Counterexamples.qGas, k.whole < S.classBlobBound) ∧
    semanticAnswer I Counterexamples.qGas = .determined .no ∧
    semanticAnswer { I with org := S'.org } Counterexamples.qGas = .determined .yes := by
  let c : Nat → Nat → Bool := fun k b => k == 0 && (b == 10 || b == 13)
  refine ⟨⟨1, [0], [10], c⟩, ⟨1, [0], [10, 13], c⟩, ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩, by decide, ?_, ?_⟩
  · exact (semanticAnswer_single _).trans (congrArg _ (if_neg fun h =>
      absurd ((constituent_class_iff ⟨1, [0], [10], c⟩ (k := 0) (by decide) 13).1 h).1 (by decide)))
  · exact (semanticAnswer_single _).trans (congrArg _ (if_pos
      ((constituent_class_iff ⟨1, [0], [10, 13], c⟩ (k := 0) (by decide) 13).2 (by decide))))

theorem conflicting_classes {b k₁ k₂ : Nat} (hb : b ∈ S.bs) (h₁ : k₁ < S.K) (h₂ : k₂ < S.K)
    (c₁ : S.cls k₁ b = true) (c₂ : S.cls k₂ b = true) :
    (∀ k ∈ [k₁, k₂], semanticAnswer ⟨1, [[some b]], S.org, [], [], [], []⟩
      ⟨.denotes (.d 0), .constituent (1 + S.np + k) (.d 0)⟩ = .determined .yes) ∧
    ∀ q, semanticAnswer ⟨1, [[some b]], S.org, [], [], [.not (.and (.constituent (1 + S.np + k₁) (.d 0))
      (.constituent (1 + S.np + k₂) (.d 0)))], []⟩ q = .noAdmissible := by
  have a₁ := (constituent_class_iff S h₁ b).2 ⟨hb, c₁⟩
  have a₂ := (constituent_class_iff S h₂ b).2 ⟨hb, c₂⟩
  refine ⟨by simp [semanticAnswer_single, a₁, a₂], fun q => ?_⟩
  rw [Organization.Atoms.semanticAnswer_eq]
  have h (a : Ans) : ¬ PossibleAnsA S.org.atoms ⟨1, [[some b]], [], [],
      [.not (.and (.constituent (1 + S.np + k₁) (.d 0)) (.constituent (1 + S.np + k₂) (.d 0)))], []⟩ q a := by
    rintro ⟨W, hA, -⟩
    have := hA.cons _ (List.mem_singleton_self _)
    simp [fsemA, Tm.eval, ref0 hA Nat.one_pos rfl, a₁, a₂] at this
  simp [semanticAnswerA, possSemA, Input.toA, h, Verdict.ofPoss]

theorem negative_kinds {k : Nat} (hk : k < S.K) (b : Nat) :
    ¬ S.org.atoms.constituent (1 + S.np + k) b ↔ ∃! i : Fin 4,
      ![b ∉ S.bs,
        b ∈ S.bs ∧ ∀ j < S.K, S.cls j b = false,
        b ∈ S.bs ∧ (∃ j < S.K, S.cls j b = true) ∧ S.inPersp (S.ks.getD k 0) b = false,
        b ∈ S.bs ∧ S.inPersp (S.ks.getD k 0) b = true ∧ S.cls k b = false] i := by
  rw [constituent_class_iff S hk]
  have hp : S.inPersp (S.ks.getD k 0) b = true → ∃ j < S.K, S.cls j b = true := by
    simp only [Spec.inPersp, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    exact fun ⟨j, hj, _, h⟩ => ⟨j, hj, h⟩
  have hc : S.cls k b = true → S.inPersp (S.ks.getD k 0) b = true := fun h =>
    List.any_eq_true.2 ⟨k, List.mem_range.2 hk, by simp [h]⟩
  have hn : (∀ j < S.K, S.cls j b = false) ↔ ¬ ∃ j < S.K, S.cls j b = true := by simp
  rw [hn]
  by_cases h₁ : b ∈ S.bs <;> by_cases h₂ : ∃ j < S.K, S.cls j b = true <;>
    cases h₃ : S.inPersp (S.ks.getD k 0) b <;> cases h₄ : S.cls k b <;>
    simp_all [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]

theorem holds_agree_iff_classPred {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks) {k : Key}
    (hk : k.whole < S.classBlobBound) {b : Nat} (hb : b ∈ S.bs) (hb' : b ∈ S'.bs) :
    (S.org.atoms.holds k b ↔ S'.org.atoms.holds k b) ↔
      (∃ X c, k = .inComponent X c) ∨ (S.ClassPred k.whole b ↔ S'.ClassPred k.whole b) := by
  have hk' : k.whole < S'.classBlobBound := by rwa [CellGen.ReadProfile.classBlobBound_eq hnp hks]
  rw [S.holds_classBlob_iff hk, S'.holds_classBlob_iff hk']
  cases k <;> simp [hb, hb']

end Cascade.Organization.CellScope.Listing
