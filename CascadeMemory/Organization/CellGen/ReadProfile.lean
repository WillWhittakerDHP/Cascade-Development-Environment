import CascadeMemory.Organization.CellScope.Completion

/-!
# Read-profile invariance over generated classifications

The read profile lists the classification predicate `ClassPred` at every relevant key and candidate bearer.  If two
specifications have the same perspectives and classes, every candidate bearer is listed in both and the question reads
only class blobs, then equal profiles give equal semantic answers (`readProfile_invariant`), and they are not necessary
(`readProfile_not_necessary`).

`fill_invariant` is a criterion for changing entries of listed bearers.  Its clauses for the root and for the
perspective blob are needed only when the tag of the changed class names an existing perspective
(`CellScope.Listing.completion_invariant`).  That no changed entry has its class blob read does not suffice once a
perspective blob is read (`persp_read_changes_answer`).
-/

namespace Cascade.Organization.CellGen.ReadProfile

open Cascade Cascade.Reference _root_.Organization.CellGen
open Cascade.Organization.CellScope.Listing (relevantKeysC_subset semanticAnswer_congr_constituent completion_invariant
  ReadsClass)

instance classPredDecidable (S : Spec) (X b : Nat) : Decidable (S.ClassPred X b) := by
  unfold Spec.ClassPred; infer_instance

theorem classBlobBound_eq {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks) :
    S'.classBlobBound = S.classBlobBound := by
  have hK : S'.K = S.K := by simp [Spec.K, hks]
  unfold Spec.classBlobBound; rw [hnp, hK]

/-- `X` is the whole of some relevant key. -/
def Reads (I : Input) (q : Question) (X : Nat) : Prop := ∃ k ∈ relevantKeys I.toA q, k.whole = X

theorem fill_invariant {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks) (hbs : S'.bs = S.bs)
    (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound)
    (hfill : ∀ k < S.K, ∀ b ∈ I.toA.candBearers, S.cls k b ≠ S'.cls k b →
      ¬ Reads I q (1 + S.np + k) ∧
      (¬ Reads I q 0 ∨
        ∃ k' < S.K, S.ks.getD k' 0 < S.np ∧ S.cls k' b = true ∧ S'.cls k' b = true) ∧
      (¬ Reads I q (1 + S.ks.getD k 0) ∨
        ∃ k' < S.K, S.ks.getD k' 0 = S.ks.getD k 0 ∧ S.cls k' b = true ∧ S'.cls k' b = true)) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  refine completion_invariant (D := fun k b => S.cls k b = S'.cls k b)
    ⟨hnp, hks, fun _ h => hbs ▸ h, fun _ _ _ h => h.symm⟩ I q fun key hkey => ?_
  have hm := relevantKeysC_subset _ _ _ hkey
  refine ⟨hk key hm, fun b h' => .inr ⟨hb b h', or_iff_not_imp_right.2 fun hn => ?_⟩⟩
  push Not at hn
  obtain ⟨k, hr, hne⟩ := hn
  obtain ⟨h1, h2, h3⟩ := hfill k hr.1 b h' hne
  have hX : Reads I q key.whole := ⟨key, hm, rfl⟩
  have hlt := hk key hm
  unfold Spec.classBlobBound at hlt
  unfold ReadsClass at hr ⊢
  split_ifs at hr ⊢ with h0 hp
  · obtain ⟨k', hk', hp', a, c⟩ := h2.resolve_left (not_not.2 (h0 ▸ hX))
    exact ⟨k', ⟨hk', hp'⟩, a.trans c.symm, a⟩
  · obtain ⟨k', hk', hp', a, c⟩ := h3.resolve_left (not_not.2 (by
      rwa [hr.2, show 1 + (key.whole - 1) = key.whole by omega]))
    exact ⟨k', ⟨hk', hp'.trans hr.2⟩, a.trans c.symm, a⟩
  · exact absurd (by rwa [hr.2, show 1 + S.np + (key.whole - 1 - S.np) = key.whole by omega]) h1

/-! ## Reading a perspective blob -/

/-- One perspective with two classes (`0`, `1`), bearer `0` listed and in neither class. -/
def T0 : Spec := ⟨1, [0, 0], [0], fun _ _ => false⟩
/-- The same, with class `0` filled for bearer `0`. -/
def T1 : Spec := ⟨1, [0, 0], [0], fun k b => k == 0 && b == 0⟩
/-- One description with the single candidate `0`. -/
def Iw : Input := ⟨1, [[some 0]], T0.org, [], [], [], []⟩

theorem Iw_toA : Iw.toA = Cascade.Examples.Supplied.Ione := rfl

theorem relevantKeys_Iw : relevantKeys Iw.toA Cascade.Examples.Supplied.qExt = [.constituent 1] := by
  decide

theorem answer_of_spec (S : Spec) (hX : 1 < S.classBlobBound) :
    semanticAnswer { Iw with org := S.org } Cascade.Examples.Supplied.qExt =
      .determined (if 0 ∈ S.bs ∧ S.ClassPred 1 0 then .yes else .no) := by
  rw [Organization.Atoms.semanticAnswer_eq]
  show semanticAnswerA S.org.atoms Cascade.Examples.Supplied.Ione _ = _
  rw [Cascade.Examples.Supplied.qExt_semantic]
  have h := S.holds_classBlob_iff (k := .constituent 1) hX 0
  simp only at h
  have h' : S.org.atoms.constituent 1 0 ↔ 0 ∈ S.bs ∧ S.ClassPred 1 0 := h
  by_cases hc : 0 ∈ S.bs ∧ S.ClassPred 1 0
  · rw [if_pos (h'.2 hc), if_pos hc]
  · rw [if_neg (fun h'' => hc (h'.1 h'')), if_neg hc]

theorem persp_read_changes_answer :
    (∀ k b, T0.cls k b ≠ T1.cls k b → k = 0 ∧ b = 0) ∧
    (∀ key ∈ relevantKeys Iw.toA Cascade.Examples.Supplied.qExt, key.whole ≠ 1 + T0.np + 0) ∧
    semanticAnswer { Iw with org := T0.org } Cascade.Examples.Supplied.qExt = .determined .no ∧
    semanticAnswer { Iw with org := T1.org } Cascade.Examples.Supplied.qExt = .determined .yes := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k b h
    simp only [T0, T1, ne_eq] at h
    by_contra hc
    apply h
    by_cases hk : k = 0
    · subst hk; have : b ≠ 0 := fun hb => hc ⟨rfl, hb⟩; simp [this]
    · simp [hk]
  · rw [relevantKeys_Iw]; decide
  · rw [answer_of_spec T0 (by decide)]
    rw [if_neg]
    rintro ⟨-, h⟩
    revert h
    decide
  · rw [answer_of_spec T1 (by decide)]
    rw [if_pos]
    exact ⟨by decide, by decide⟩

/-- The bearer `0` is in class `1` of the one perspective and not in class `0`. -/
def T2 : Spec := ⟨1, [0, 0], [0], fun k b => k == 1 && b == 0⟩
/-- The bearer `0` is in both classes. -/
def T3 : Spec := ⟨1, [0, 0], [0], fun _ b => b == 0⟩

/-! ## The finite read profile -/

/-- The read profile: `ClassPred` at every (relevant key, candidate bearer) pair, in order. -/
def readProfile (S : Spec) (I : Input) (q : Question) : List Bool :=
  ((relevantKeys I.toA q) ×ˢ I.toA.candBearers).map (fun kb => decide (S.ClassPred kb.1.whole kb.2))

theorem classPred_agree_of_readProfile {S S' : Spec} {I : Input} {q : Question}
    (h : readProfile S I q = readProfile S' I q) :
    ∀ k ∈ relevantKeys I.toA q, ∀ b ∈ I.toA.candBearers,
      (S.ClassPred k.whole b ↔ S'.ClassPred k.whole b) := by
  intro k hk b hb
  have := (List.map_inj_left.1 h) (k, b) (List.mem_product.2 ⟨hk, hb⟩)
  simpa using this

theorem readProfile_invariant {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks)
    (I : Input) (q : Question)
    (hprof : readProfile S I q = readProfile S' I q)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hb' : ∀ b ∈ I.toA.candBearers, b ∈ S'.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q :=
  semanticAnswer_congr_constituent fun k h b h' => by
    have hm := relevantKeysC_subset _ _ _ h
    rw [S.constituent_classBlob_iff (hk k hm),
      S'.constituent_classBlob_iff (by rw [classBlobBound_eq hnp hks]; exact hk k hm)]
    exact and_congr (iff_of_true (hb b h') (hb' b h')) (classPred_agree_of_readProfile hprof k hm b h')

theorem readProfile_examples :
    readProfile T0 Iw Cascade.Examples.Supplied.qExt = [false] ∧
    readProfile T1 Iw Cascade.Examples.Supplied.qExt = [true] ∧
    readProfile T2 Iw Cascade.Examples.Supplied.qExt = readProfile T3 Iw Cascade.Examples.Supplied.qExt := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- A filled class does not change the answer at a perspective blob when another class of the perspective already holds
the bearer. -/
example :
    semanticAnswer { Iw with org := T2.org } Cascade.Examples.Supplied.qExt =
      semanticAnswer { Iw with org := T3.org } Cascade.Examples.Supplied.qExt :=
  readProfile_invariant (S := T2) (S' := T3) rfl rfl Iw _ readProfile_examples.2.2 (by decide) (by decide)
    (by rw [relevantKeys_Iw]; decide)

/-- A question reading the component atom `inComponent 1 0` of the bearer of `d0`. -/
def qComp : Question := ⟨.tt, .inComponent 1 0 (.d 0)⟩

theorem readProfile_not_necessary :
    readProfile T0 Iw qComp ≠ readProfile T1 Iw qComp ∧
    semanticAnswer { Iw with org := T0.org } qComp = semanticAnswer { Iw with org := T1.org } qComp := by
  refine ⟨by decide, ?_⟩
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congr (fun k hk b _ => by
    have hk' : k = .inComponent 1 0 := by
      have : relevantKeys Iw.toA qComp = [.inComponent 1 0] := by decide
      change k ∈ relevantKeys Iw.toA qComp at hk
      rw [this] at hk; simpa using hk
    subst hk'
    exact iff_of_false (T0.not_inComponent 1 0 b) (T1.not_inComponent 1 0 b))

end Cascade.Organization.CellGen.ReadProfile
