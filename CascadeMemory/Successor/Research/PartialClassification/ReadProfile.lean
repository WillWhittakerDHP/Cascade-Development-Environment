import Organization.CellScope
import Cascade.Examples.Supplied

/-!
# Read-profile invariance over generated classifications (B024)

`Organization.CellGen.Spec.listing_invariant` compares a specification with a *listing extension*
(same perspectives and classes, listed bearers keep their classification).  It does not cover
changing the classification `cls` of a listed bearer — e.g. filling an open membership.

Here the comparison is made at what the question actually reads: if two specifications have the same
perspectives and classes, every candidate bearer is listed in both, the question reads only class
blobs, and the classification predicate `ClassPred` agrees at every relevant key and candidate bearer,
the semantic answers agree (`readAgree_invariant`).  `listing_invariant` is a corollary
(checked below as a second proof of the release theorem's statement), and so is a filling criterion
(`fill_invariant`).  A two-class witness shows
that "no changed entry's class blob is read" alone does not suffice once a perspective blob is read
(`persp_read_witness`).  The finite check is `readProfile`: equal profiles suffice
(`readProfile_invariant`); they are not necessary.
-/

namespace PartialClassification.ReadProfile

open Cascade Cascade.Reference Organization.CellGen

/-- `ClassPred` is decidable: an `if` over bounded existentials and a Boolean test. -/
instance classPredDecidable (S : Spec) (X b : Nat) : Decidable (S.ClassPred X b) := by
  unfold Spec.ClassPred; infer_instance

theorem classBlobBound_eq {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks) :
    S'.classBlobBound = S.classBlobBound := by
  have hK : S'.K = S.K := by simp [Spec.K, hks]
  unfold Spec.classBlobBound; rw [hnp, hK]

/-- At a class blob, two specifications with the same perspectives and classes agree on an atom for a
bearer listed in both exactly when (it suffices that) they agree on `ClassPred` there. -/
theorem holds_agree_of_classPred {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks)
    {k : Key} (hk : k.whole < S.classBlobBound) {b : Nat} (hb : b ∈ S.bs) (hb' : b ∈ S'.bs)
    (hc : S.ClassPred k.whole b ↔ S'.ClassPred k.whole b) :
    S.org.atoms.holds k b ↔ S'.org.atoms.holds k b := by
  have hk' : k.whole < S'.classBlobBound := by rw [classBlobBound_eq hnp hks]; exact hk
  rw [S.holds_classBlob_iff hk, S'.holds_classBlob_iff hk']
  cases k with
  | constituent X => exact and_congr (iff_of_true hb hb') hc
  | member X => exact and_congr (iff_of_true hb hb') hc
  | inComponent X c => exact Iff.rfl
  | reaches Y ℓ => exact and_congr (iff_of_true hb hb') hc

/-- **Target 1 — read agreement.**  Same perspectives and classes, every candidate bearer listed in
both, only class blobs read, and `ClassPred` agreeing at every relevant key and candidate bearer:
the semantic answers agree.  Nothing else relates `S.cls` and `S'.cls`. -/
theorem readAgree_invariant {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks)
    (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hb' : ∀ b ∈ I.toA.candBearers, b ∈ S'.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound)
    (hc : ∀ k ∈ relevantKeys I.toA q, ∀ b ∈ I.toA.candBearers,
      (S.ClassPred k.whole b ↔ S'.ClassPred k.whole b)) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact verdictA_congr (fun k hk' b hb'' =>
    holds_agree_of_classPred hnp hks (hk k hk') (hb b hb'') (hb' b hb'') (hc k hk' b hb''))

/-- **Target 2 — `listing_invariant` as a corollary of `readAgree_invariant`.**  A second proof of
the statement of the release's `Organization.CellGen.Spec.listing_invariant` (the one theorem of that
name), from `readAgree_invariant`. -/
example {S S' : Spec} (h : Spec.ListingExtension S S') (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q :=
  readAgree_invariant h.np_eq h.ks_eq I q hb (fun b hb'' => h.listed b (hb b hb'')) hk
    (fun _ _ b hb'' => (h.classPred_iff (hb b hb'')).symm)

/-- `X` is the whole of some relevant key. -/
def Reads (I : Input) (q : Question) (X : Nat) : Prop := ∃ k ∈ relevantKeys I.toA q, k.whole = X

/-- **Target 3 — filling.**  `S'` has the same perspectives, classes and listing as `S`; every
candidate bearer is listed; only class blobs are read.  Every changed entry `(k, b)` with `k` a class
and `b` a candidate satisfies:
* its class blob `1 + np + k` is not read;
* the root `0` is not read, or `b` is (in both `S` and `S'`) in some class of an existing perspective;
* the blob `1 + ks[k]` of `k`'s perspective is not read, or `b` is (in both) in some class of the same
  perspective (necessarily a class other than `k`, since entry `k` changed).
Then the answers agree.  The last clause keeps the case of a decided perspective membership with
per-class openness inside it. -/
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
  have hK : S'.K = S.K := by simp [Spec.K, hks]
  refine readAgree_invariant hnp hks I q hb (fun b h => hbs ▸ hb b h) hk ?_
  intro key hkey b hbc
  have hread : Reads I q key.whole := ⟨key, hkey, rfl⟩
  have hlt := hk key hkey
  unfold Spec.classBlobBound at hlt
  generalize key.whole = X at hread hlt
  unfold Spec.ClassPred
  rw [hnp, hK, hks]
  by_cases h0 : X = 0
  · subst h0
    simp only [ite_true]
    by_cases hall : ∀ k < S.K, S.cls k b = S'.cls k b
    · constructor
      · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, hk1, hk2, (hall k hk1) ▸ hk3⟩
      · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, hk1, hk2, (hall k hk1).symm ▸ hk3⟩
    · push_neg at hall
      obtain ⟨k0, hk0, hne⟩ := hall
      rcases (hfill k0 hk0 b hbc hne).2.1 with hn | ⟨k', hk', hp', h1, h2⟩
      · exact absurd hread hn
      · exact iff_of_true ⟨k', hk', hp', h1⟩ ⟨k', hk', hp', h2⟩
  · simp only [if_neg h0]
    by_cases h1 : X ≤ S.np
    · simp only [if_pos h1]
      by_cases hall : ∀ k < S.K, S.ks.getD k 0 = X - 1 → S.cls k b = S'.cls k b
      · constructor
        · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, hk1, hk2, (hall k hk1 hk2) ▸ hk3⟩
        · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, hk1, hk2, (hall k hk1 hk2).symm ▸ hk3⟩
      · push_neg at hall
        obtain ⟨k0, hk0, hp0, hne⟩ := hall
        have hX : 1 + S.ks.getD k0 0 = X := by omega
        rcases (hfill k0 hk0 b hbc hne).2.2 with hn | ⟨k', hk', hp', h1', h2'⟩
        · exact absurd (hX ▸ hread) hn
        · rw [hp0] at hp'
          exact iff_of_true ⟨k', hk', hp', h1'⟩ ⟨k', hk', hp', h2'⟩
    · simp only [if_neg h1]
      have hk0 : X - 1 - S.np < S.K := by omega
      by_cases hne : S.cls (X - 1 - S.np) b = S'.cls (X - 1 - S.np) b
      · rw [hne]
      · have hX : 1 + S.np + (X - 1 - S.np) = X := by omega
        have hread' : Reads I q (1 + S.np + (X - 1 - S.np)) := by rw [hX]; exact hread
        exact absurd hread' (hfill _ hk0 b hbc hne).1

/-! ## Target 4 — reading a perspective blob: the class-blob-entry condition alone is not enough -/

/-- One perspective with two classes (`0`, `1`), bearer `5` listed and in neither class. -/
def S0 : Spec := ⟨1, [0, 0], [5], fun _ _ => false⟩
/-- The same, with class `0` filled for bearer `5`. -/
def S1 : Spec := ⟨1, [0, 0], [5], fun k b => k == 0 && b == 5⟩

/-- The only changed entry is `(0, 5)`, whose class blob is `1 + np + 0 = 2`; the perspective blob is
`1`.  Filling class `0` changes the constituency atom at the perspective blob `1` from false to true,
though blob `2` is not read by that atom. -/
theorem persp_read_witness :
    (∀ k b, S0.cls k b ≠ S1.cls k b → k = 0 ∧ b = 5) ∧
    (Key.constituent 1).whole ≠ 1 + S0.np + 0 ∧
    ¬ S0.org.atoms.holds (.constituent 1) 5 ∧ S1.org.atoms.holds (.constituent 1) 5 := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro k b h
    simp only [S0, S1, ne_eq] at h
    by_contra hc
    apply h
    by_cases hk : k = 0
    · subst hk; have : b ≠ 5 := fun hb => hc ⟨rfl, hb⟩; simp [this]
    · simp [hk]
  · have hX : (Key.constituent 1).whole < S0.classBlobBound := by decide
    rw [S0.holds_classBlob_iff hX]
    simp only
    rintro ⟨-, h⟩
    revert h
    decide
  · have hX : (Key.constituent 1).whole < S1.classBlobBound := by decide
    rw [S1.holds_classBlob_iff hX]
    simp only
    exact ⟨by decide, by decide⟩

/-! ### The same witness at the level of semantic answers -/

/-- `S0`, `S1` with the bearer renamed `0` (to reuse `Cascade.Examples.Supplied.qExt_semantic`). -/
def T0 : Spec := ⟨1, [0, 0], [0], fun _ _ => false⟩
def T1 : Spec := ⟨1, [0, 0], [0], fun k b => k == 0 && b == 0⟩
/-- One description with the single candidate `0`. -/
def Iw : Input := ⟨1, [[some 0]], T0.org, [], [], [], []⟩

theorem Iw_toA : Iw.toA = Cascade.Examples.Supplied.Ione := rfl

/-- The question `qExt` ("is the bearer of `d0` a constituent of blob 1?") reads only the perspective
blob `1`. -/
theorem relevantKeys_Iw : relevantKeys Iw.toA Cascade.Examples.Supplied.qExt = [.constituent 1] := by
  decide

theorem answer_of_spec (S : Spec) (hX : 1 < S.classBlobBound) :
    semanticAnswer { Iw with org := S.org } Cascade.Examples.Supplied.qExt =
      .determined (if 0 ∈ S.bs ∧ S.ClassPred 1 0 then .yes else .no) := by
  rw [Organization.Atoms.semanticAnswer_eq]
  show Verdict.ofPossible (PossibleAnsA S.org.atoms Cascade.Examples.Supplied.Ione _) = _
  rw [Cascade.Examples.Supplied.qExt_semantic]
  have h := S.holds_classBlob_iff (k := .constituent 1) hX 0
  simp only at h
  have h' : S.org.atoms.constituent 1 0 ↔ 0 ∈ S.bs ∧ S.ClassPred 1 0 := h
  by_cases hc : 0 ∈ S.bs ∧ S.ClassPred 1 0
  · rw [if_pos (h'.2 hc), if_pos hc]
  · rw [if_neg (fun h'' => hc (h'.1 h'')), if_neg hc]

/-- **Target 4, answer level.**  Filling class `0` for the listed candidate `0` changes the semantic
answer of `qExt` from a determined *no* to a determined *yes*, although the only changed entry's class
blob (`2`) is not read: the question reads the perspective blob `1`. -/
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

/-- `T2`: the bearer `0` is already in class `1` of the (only) perspective; class `0` is open-as-no. -/
def T2 : Spec := ⟨1, [0, 0], [0], fun k b => k == 1 && b == 0⟩
/-- `T3`: class `0` filled as well. -/
def T3 : Spec := ⟨1, [0, 0], [0], fun _ b => b == 0⟩

/-- **`fill_invariant` in use via the "other class of the same perspective" clause.**  The perspective
blob is read, the changed entry `(0, 0)` lies in that perspective, but the bearer is already in class `1`
of it in both specifications: the answers agree. -/
theorem fill_other_class_example :
    semanticAnswer { Iw with org := T2.org } Cascade.Examples.Supplied.qExt =
      semanticAnswer { Iw with org := T3.org } Cascade.Examples.Supplied.qExt := by
  have hcb : Iw.toA.candBearers = [0] := by decide
  refine fill_invariant (S := T2) (S' := T3) rfl rfl rfl Iw Cascade.Examples.Supplied.qExt
    (by rw [hcb]; decide) (by rw [relevantKeys_Iw]; decide) ?_
  intro k hk b hb hne
  rw [hcb] at hb
  simp only [List.mem_singleton] at hb
  subst hb
  have hK : T2.K = 2 := rfl
  rw [hK] at hk
  have hk0 : k = 0 := by
    rcases (show k = 0 ∨ k = 1 by omega) with h | h
    · exact h
    · subst h; exact absurd rfl hne
  subst hk0
  have hr : ∀ X, Reads Iw Cascade.Examples.Supplied.qExt X → X = 1 := by
    rintro X ⟨key, hkey, rfl⟩
    rw [relevantKeys_Iw] at hkey
    simp only [List.mem_singleton] at hkey
    subst hkey; rfl
  refine ⟨fun h => absurd (hr _ h) (by decide), Or.inl (fun h => absurd (hr _ h) (by decide)), ?_⟩
  exact Or.inr ⟨1, by decide, by decide, by decide, by decide⟩

/-! ## Target 5 — the finite read profile -/

/-- The read profile: `ClassPred` at every (relevant key, candidate bearer) pair, in order. -/
def readProfile (S : Spec) (I : Input) (q : Question) : List Bool :=
  ((relevantKeys I.toA q) ×ˢ I.toA.candBearers).map (fun kb => decide (S.ClassPred kb.1.whole kb.2))

/-- Equal read profiles give `ClassPred` agreement at every relevant key and candidate bearer. -/
theorem classPred_agree_of_readProfile {S S' : Spec} {I : Input} {q : Question}
    (h : readProfile S I q = readProfile S' I q) :
    ∀ k ∈ relevantKeys I.toA q, ∀ b ∈ I.toA.candBearers,
      (S.ClassPred k.whole b ↔ S'.ClassPred k.whole b) := by
  intro k hk b hb
  have := (List.map_inj_left.1 h) (k, b) (List.mem_product.2 ⟨hk, hb⟩)
  simpa using this

/-- **Target 5 — the finite check.**  Equal read profiles (plus same perspectives and classes, every
candidate listed in both, only class blobs read) give equal answers.  Sufficient, not necessary. -/
theorem readProfile_invariant {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks)
    (I : Input) (q : Question)
    (hprof : readProfile S I q = readProfile S' I q)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hb' : ∀ b ∈ I.toA.candBearers, b ∈ S'.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q :=
  readAgree_invariant hnp hks I q hb hb' hk (classPred_agree_of_readProfile hprof)

/-- The profile check on the hand-built examples: it separates `T0`/`T1` (where the answer changes)
and identifies `T2`/`T3` (where `fill_invariant` applies). -/
theorem readProfile_examples :
    readProfile T0 Iw Cascade.Examples.Supplied.qExt = [false] ∧
    readProfile T1 Iw Cascade.Examples.Supplied.qExt = [true] ∧
    readProfile T2 Iw Cascade.Examples.Supplied.qExt = readProfile T3 Iw Cascade.Examples.Supplied.qExt := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `T2`/`T3` agreement (`fill_other_class_example`) re-derived from the finite check: a second
proof of that statement. -/
example :
    semanticAnswer { Iw with org := T2.org } Cascade.Examples.Supplied.qExt =
      semanticAnswer { Iw with org := T3.org } Cascade.Examples.Supplied.qExt :=
  readProfile_invariant (S := T2) (S' := T3) rfl rfl Iw _ readProfile_examples.2.2 (by decide) (by decide)
    (by rw [relevantKeys_Iw]; decide)

/-- A question reading the component atom `inComponent 1 0` of the bearer of `d0`. -/
def qComp : Question := ⟨.tt, .inComponent 1 0 (.d 0)⟩

/-- **The profile check is not necessary.**  For `qComp`, `T0` and `T1` have different read profiles,
yet the same answer: no component atom holds in a generated organization, whatever `ClassPred` says. -/
theorem readProfile_not_necessary :
    readProfile T0 Iw qComp ≠ readProfile T1 Iw qComp ∧
    semanticAnswer { Iw with org := T0.org } qComp = semanticAnswer { Iw with org := T1.org } qComp := by
  refine ⟨by decide, ?_⟩
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact verdictA_congr (fun k hk b _ => by
    have hk' : k = .inComponent 1 0 := by
      have : relevantKeys Iw.toA qComp = [.inComponent 1 0] := by decide
      change k ∈ relevantKeys Iw.toA qComp at hk
      rw [this] at hk; simpa using hk
    subst hk'
    exact iff_of_false (T0.not_inComponent 1 0 b) (T1.not_inComponent 1 0 b))

end PartialClassification.ReadProfile
