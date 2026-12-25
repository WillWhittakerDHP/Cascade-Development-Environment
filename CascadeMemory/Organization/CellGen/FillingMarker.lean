import CascadeMemory.Organization.CellScope.ClassesRead
import CascadeMemory.Organization.CellScope.MarkerValues

/-!
# A marker for the filling of open entries

`unsettled` lists the pairs of a blob read and a candidate that the decided entries do not fix.  When it is empty the
verdict is the same over every completion (`unsettled_sound`).  For one filling that keeps the memberships that hold,
whether a listed bearer is a constituent of a class blob is unchanged exactly when no class the blob reads was filled
for it or one of them already held it (`constituent_filling_iff`); for changes that also remove memberships this
condition is not necessary (`exchange_without_common_class`).  With the marker `listed` a filling can turn *no* into
*yes* (`listed_not_filling_stable`), and one value of `unclassifiedAlong` covers a question that a filling changes and
one that none does (`same_marker_filling`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellGen.Filling
open Cascade Cascade.Reference _root_.Organization.CellGen CellScope.Listing ReadProfile
open Cascade.Examples.Supplied (qExt world world_admissible)

instance (D : ℕ → ℕ → Prop) [DecidableRel D] (S : Spec) (X b : ℕ) : Decidable (Settled D S X b) :=
  decidable_of_iff ((∀ k < S.K, ¬ ReadsClass S X k) ∨ b ∈ S.bs ∧
      ((∃ k < S.K, ReadsClass S X k ∧ D k b ∧ S.cls k b = true) ∨ ∀ k < S.K, ReadsClass S X k → D k b)) <| by
    have h {k} : ReadsClass S X k → k < S.K := And.left
    unfold Settled
    refine or_congr ⟨fun g k hk => g k (h hk) hk, fun g k _ => g k⟩ (and_congr_right fun _ => or_congr ?_ ?_)
    · exact ⟨fun ⟨k, _, g⟩ => ⟨k, g⟩, fun ⟨k, g⟩ => ⟨k, h g.1, g⟩⟩
    · exact ⟨fun g k hk => g k (h hk) hk, fun g k _ => g k⟩

/-- The pairs of a blob read and a candidate not known to be fixed by the entries `D` decides: the number is not that
of a class blob, or some completion changes whether the candidate is a constituent (`mem_unsettled_iff`).  Completions
may list more bearers, so an unlisted candidate is named too at any blob that reads a class. -/
def unsettled (D : ℕ → ℕ → Prop) [DecidableRel D] (S : Spec) (I : Input) (q : Question) : List (ℕ × ℕ) :=
  (((relevantKeysC I.toA q).map Key.whole ×ˢ I.toA.candBearers).filter
    fun x => ¬ (x.1 < S.classBlobBound ∧ Settled D S x.1 x.2)).dedup

variable {D : ℕ → ℕ → Prop} [DecidableRel D] {S S' : Spec} {I : Input} {q : Question}

theorem mem_unsettled_iff {X : ℕ} (hX : X < S.classBlobBound) (b : ℕ) : (X, b) ∈ unsettled D S I q ↔
    (∃ k ∈ relevantKeysC I.toA q, k.whole = X) ∧ b ∈ I.toA.candBearers ∧
      ∃ S', Completion D S S' ∧ ¬ (S.org.atoms.constituent X b ↔ S'.org.atoms.constituent X b) := by
  simp [unsettled, hX, ← constituent_completion_iff hX, and_assoc]

theorem unsettled_sound (h : unsettled D S I q = []) (hS : Completion D S S') :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  have h' : ∀ k ∈ relevantKeysC I.toA q, ∀ b ∈ I.toA.candBearers,
      k.whole < S.classBlobBound ∧ Settled D S k.whole b := by
    intro k hk b hb
    by_contra hn
    have : (k.whole, b) ∈ unsettled D S I q := List.mem_dedup.2 (List.mem_filter.2
      ⟨List.mem_product.2 ⟨List.mem_map_of_mem hk, hb⟩, decide_eq_true hn⟩)
    simp [h] at this
  rcases hc : I.toA.candBearers with _ | ⟨b, l⟩
  · rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
    exact semanticAnswerA_congrC fun k _ b hb => absurd (hc ▸ hb) List.not_mem_nil
  · exact completion_invariant hS I q fun k hk => ⟨(h' k hk b (by simp [hc])).1, fun b hb => (h' k hk b hb).2⟩

omit [DecidableRel D] in
theorem constituent_filling_iff (h : Completion (fun k b => S.cls k b = true) S S') {X : ℕ} (hX : X < S.classBlobBound)
    {b : ℕ} (hb : b ∈ S.bs) : (S.org.atoms.constituent X b ↔ S'.org.atoms.constituent X b) ↔
      ∀ k, ReadsClass S X k → S.cls k b ≠ S'.cls k b →
        ∃ k', ReadsClass S X k' ∧ S.cls k' b = true ∧ S'.cls k' b = true := by
  have hc {k} (e : S.cls k b = true) : S'.cls k b = true := (h.cls_eq k b hb e).trans e
  rw [constituent_iff_readsClass hX, h.constituent_iff hX]
  simp only [hb, h.listed b hb, true_and]
  refine ⟨fun e k hk hne => ?_, fun g => ⟨fun ⟨k, hk, e⟩ => ⟨k, hk, hc e⟩, fun ⟨k, hk, e⟩ => ?_⟩⟩
  · have : S'.cls k b = true := by
      cases e₁ : S.cls k b
      · simpa [e₁] using hne.symm
      · exact hc e₁
    obtain ⟨k', hk', e'⟩ := e.2 ⟨k, hk, this⟩
    exact ⟨k', hk', e', hc e'⟩
  · by_cases hne : S.cls k b = S'.cls k b
    · exact ⟨k, hk, hne.trans e⟩
    · obtain ⟨k', hk', e', -⟩ := g k hk hne
      exact ⟨k', hk', e'⟩

theorem exchange_without_common_class :
    semanticAnswer { Iw with org := T1.org } qExt = semanticAnswer { Iw with org := T2.org } qExt ∧
      ReadsClass T1 1 0 ∧ T1.cls 0 0 ≠ T2.cls 0 0 ∧
      ¬ ∃ k' < T1.K, ReadsClass T1 1 k' ∧ T1.cls k' 0 = true ∧ T2.cls k' 0 = true :=
  ⟨readProfile_invariant (S := T1) (S' := T2) rfl rfl Iw _ (by decide) (by decide) (by decide)
    (by rw [relevantKeys_Iw]; decide),
    by decide, by decide, by decide⟩

theorem listed_not_filling_stable :
    let q : Question := ⟨.denotes (.d 0), .constituent 2 (.d 0)⟩
    Completion (fun k _ => k = 1) T2 T3 ∧ T2.cellScope Iw q = .listed ∧ T3.cellScope Iw q = .listed ∧
      semanticAnswer { Iw with org := T2.org } q = .determined .no ∧
      semanticAnswer { Iw with org := T3.org } q = .determined .yes := by
  refine ⟨⟨rfl, rfl, fun _ h => h, fun k b hb hk => ?_⟩, by decide, by decide, ?_, ?_⟩
  · simp [T2, T3, List.mem_singleton.1 hb, show k = 1 from hk]
  · exact (semanticAnswer_single T2).trans (congrArg _ (if_neg fun h =>
      absurd ((constituent_class_iff T2 (k := 0) (by decide) 0).1 h).2 (by decide)))
  · exact (semanticAnswer_single T3).trans (congrArg _ (if_pos
      ((constituent_class_iff T3 (k := 0) (by decide) 0).2 (by decide))))

theorem same_marker_filling :
    let q : Question := ⟨.tt, .or (.constituent 1 (.d 0)) (.not (.constituent 1 (.d 0)))⟩
    T0.cellScope Iw qExt = .unclassifiedAlong [(0, [0])] ∧ T0.cellScope Iw q = .unclassifiedAlong [(0, [0])] ∧
      readProfile T0 Iw q ≠ readProfile T1 Iw q ∧
      semanticAnswer { Iw with org := T0.org } qExt = .determined .no ∧
      semanticAnswer { Iw with org := T1.org } qExt = .determined .yes ∧
      ∀ S : Spec, semanticAnswer { Iw with org := S.org } q = .determined .yes := by
  refine ⟨by decide, by decide, by decide, persp_read_changes_answer.2.2.1,
    persp_read_changes_answer.2.2.2, fun S => ?_⟩
  rw [Organization.Atoms.semanticAnswer_eq]
  change semanticAnswerA S.org.atoms Cascade.Examples.Supplied.Ione _ = _
  exact verdict_yes ⟨world [some 0], world_admissible rfl rfl _ rfl (by decide)⟩
    fun W _ => ⟨by simp [fsemA], by simp only [fsemA]; exact Classical.em _⟩

end Cascade.Organization.CellGen.Filling
