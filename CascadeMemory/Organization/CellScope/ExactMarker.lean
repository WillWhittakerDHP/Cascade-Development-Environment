import CascadeMemory.Organization.CellScope.ListingStability

/-!
# When a question is listing-stable, on the class-blob fragment

Suppose every key the question, the constraints and the *called* laws read is a class blob
(`∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound`).  A listing extension `S'` then changes
atoms only at the candidate bearers `S` does not list (`unlistedCands`), and only through
`b ∈ S'.bs` and `S'.cls k b` for `k < K`.  So:

* `extend S U α` is the canonical listing extension realizing an assignment `α : Nat → Option (Nat → Bool)` on `U`
  (`none`: not listed; `some v`: listed with class vector `v`).  A listing extension has the same atoms at class blobs
  and candidates as the canonical one by any assignment that agrees with it at the unlisted candidates below `K`
  (`ext_agree_canonical`), so the same verdict (`verdict_extend`);
* the question is listing-stable iff the verdict over `extend S U α` equals the verdict over `S` for every `α` in the
  finite list `assigns U K`, one entry per choice of "unlisted" or a vector in `Bool^K` for each unlisted candidate
  (`stable_iff_finite`), which gives an executable check (`stableCheck`, `StabilityCheck.lean`).

When a cell blob is read the criterion can fail (`cell_criterion_fails`); `listingStable_iff_tails`
(`CellBlobCriterion.lean`) decides stability whatever keys are read.
-/

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Answer Cascade.Reference _root_.Organization.CellGen

/-- An assignment to bearers: `none` for not listed, `some v` for listed and in class `k` iff `v k`. -/
abbrev Assign := Nat → Option (Nat → Bool)

/-- The candidate bearers `S` does not list. -/
def unlistedCands (S : Spec) (I : Input) : List Nat :=
  I.toA.candBearers.filter (fun b => !S.bs.contains b)

theorem mem_unlistedCands {S : Spec} {I : Input} {b : Nat} :
    b ∈ unlistedCands S I ↔ b ∈ I.toA.candBearers ∧ b ∉ S.bs := by
  simp [unlistedCands]

/-- The canonical listing extension of `S` realizing `α` on `U`. -/
def extend (S : Spec) (U : List Nat) (α : Assign) : Spec where
  np := S.np
  ks := S.ks
  bs := S.bs ++ U.filter (fun b => (α b).isSome)
  cls k b := if S.bs.contains b then S.cls k b else
    match α b with
    | some v => v k
    | none => false

theorem extend_ext (S : Spec) (U : List Nat) (α : Assign) : Spec.ListingExtension S (extend S U α) :=
  ⟨rfl, rfl, fun _ hb => List.mem_append_left _ hb, fun k b hb => by simp [extend, hb]⟩

/-- The assignment an extension makes. -/
def assignOf (S' : Spec) : Assign := fun b => if b ∈ S'.bs then some (fun k => S'.cls k b) else none

/-- Two assignments say the same of the bearers of `U`, below `K`. -/
def AgreeOn (K : Nat) (U : List Nat) (α β : Assign) : Prop :=
  ∀ b ∈ U, (α b).isSome = (β b).isSome ∧ ∀ v w, α b = some v → β b = some w → ∀ j < K, v j = w j

/-! ## What a class-blob atom depends on -/

theorem classPred_congr {S1 S2 : Spec} (hnp : S2.np = S1.np) (hks : S2.ks = S1.ks) {X b : Nat}
    (hX : X < S1.classBlobBound) (hc : ∀ k < S1.K, S2.cls k b = S1.cls k b) :
    S2.ClassPred X b ↔ S1.ClassPred X b := by
  have hK : S2.K = S1.K := by simp [Spec.K, hks]
  unfold Spec.ClassPred
  rw [hnp, hK, hks]
  unfold Spec.classBlobBound at hX
  split_ifs with h0 h1
  · exact exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => by rw [hc k hk]
  · exact exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => by rw [hc k hk]
  · rw [hc _ (by omega)]

theorem holds_congr {S1 S2 : Spec} (hnp : S2.np = S1.np) (hks : S2.ks = S1.ks) {k : Key}
    (hk : k.whole < S1.classBlobBound) {b : Nat} (hmem : b ∈ S2.bs ↔ b ∈ S1.bs)
    (hc : b ∈ S1.bs → ∀ j < S1.K, S2.cls j b = S1.cls j b) :
    S2.org.atoms.holds k b ↔ S1.org.atoms.holds k b := by
  have hK : S2.K = S1.K := by simp [Spec.K, hks]
  have hk2 : k.whole < S2.classBlobBound := by
    unfold Spec.classBlobBound at hk ⊢; rw [hnp, hK]; exact hk
  rw [S1.holds_classBlob_iff hk, S2.holds_classBlob_iff hk2]
  have key : (b ∈ S2.bs ∧ S2.ClassPred k.whole b) ↔ (b ∈ S1.bs ∧ S1.ClassPred k.whole b) := by
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := hmem.1 h1
      exact ⟨h1', (classPred_congr hnp hks hk (hc h1')).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hmem.2 h1, (classPred_congr hnp hks hk (hc h1)).2 h2⟩
  cases k with
  | inComponent X c => exact Iff.rfl
  | constituent X => exact key
  | member X => exact key
  | reaches Y ℓ => exact key

theorem ext_agree_canonical {S S' : Spec} (h : Spec.ListingExtension S S') (I : Input) {k : Key}
    (hk : k.whole < S.classBlobBound) {b : Nat} (hb : b ∈ I.toA.candBearers) {β : Assign}
    (hab : AgreeOn S.K (unlistedCands S I) (assignOf S') β) :
    (extend S (unlistedCands S I) β).org.atoms.holds k b ↔ S'.org.atoms.holds k b := by
  have hK : S'.K = S.K := by simp [Spec.K, h.ks_eq]
  refine holds_congr (S1 := S') (by simp [extend, h.np_eq]) (by simp [extend, h.ks_eq])
    (by simpa [Spec.classBlobBound, hK, h.np_eq] using hk) ?_ fun hb' j hj => ?_
  all_goals by_cases hbS : b ∈ S.bs
  · simp [extend, hbS, h.listed b hbS]
  · have := (hab b (mem_unlistedCands.2 ⟨hb, hbS⟩)).1
    by_cases hb' : b ∈ S'.bs <;> simp_all [extend, assignOf, mem_unlistedCands]
  · simp [extend, hbS, h.cls_eq j b hbS]
  · have hU := hab b (mem_unlistedCands.2 ⟨hb, hbS⟩)
    simp only [assignOf, if_pos hb', Option.isSome_some] at hU
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hU.1.symm
    simp [extend, hbS, hw, hU.2 _ w rfl hw j (hK ▸ hj)]

theorem verdict_extend {S S' : Spec} {I : Input} {q : Question}
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) (h : Spec.ListingExtension S S') {β : Assign}
    (hab : AgreeOn S.K (unlistedCands S I) (assignOf S') β) :
    semanticAnswer { I with org := (extend S (unlistedCands S I) β).org } q =
      semanticAnswer { I with org := S'.org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congrC fun k hk' b hb => ext_agree_canonical h I (hk k hk') hb hab

/-! ## Finitely many assignments -/

/-- Class vectors of length `K` (values beyond `K` are `false`). -/
def vecs : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | K + 1 => (vecs K).flatMap (fun v =>
      [fun j => if j = K then false else v j, fun j => if j = K then true else v j])

/-- "Not listed", or listed with a vector of length `K`. -/
def opts (K : Nat) : List (Option (Nat → Bool)) := none :: (vecs K).map some

/-- All assignments of `opts K` to the bearers of `U` (`none` elsewhere). -/
def assigns : List Nat → Nat → List Assign
  | [], _ => [fun _ => none]
  | b :: U, K => (assigns U K).flatMap (fun f => (opts K).map (fun o => fun x => if x = b then o else f x))

theorem cover_vecs (v : Nat → Bool) : ∀ K, ∃ w ∈ vecs K, ∀ j < K, v j = w j
  | 0 => ⟨_, List.mem_singleton_self _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | K + 1 => by
    obtain ⟨w, hw, hvw⟩ := cover_vecs v K
    refine ⟨fun j => if j = K then v K else w j, ?_, ?_⟩
    · simp only [vecs, List.mem_flatMap]
      refine ⟨w, hw, ?_⟩
      cases hv : v K
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · intro j hj
      by_cases hjK : j = K
      · subst hjK; simp
      · simp only [hjK, if_false]; exact hvw j (by omega)

theorem cover_assigns (K : Nat) (α : Assign) : ∀ U, ∃ β ∈ assigns U K, AgreeOn K U α β
  | [] => ⟨_, List.mem_singleton_self _, fun b hb => absurd hb (List.not_mem_nil)⟩
  | b :: U => by
    obtain ⟨f, hf, hfa⟩ := cover_assigns K α U
    have ho : ∃ o ∈ opts K, (α b).isSome = o.isSome ∧
        ∀ v w, α b = some v → o = some w → ∀ j < K, v j = w j := by
      cases hab : α b with
      | none => exact ⟨none, List.mem_cons_self, rfl, fun _ _ h => by cases h⟩
      | some v =>
        obtain ⟨w, hw, hvw⟩ := cover_vecs v K
        refine ⟨some w, List.mem_cons_of_mem _ (List.mem_map_of_mem hw), rfl, ?_⟩
        rintro v' w' ⟨⟩ ⟨⟩; exact hvw
    obtain ⟨o, hoK, ho1, ho2⟩ := ho
    refine ⟨fun x => if x = b then o else f x, ?_, ?_⟩
    · simp only [assigns, List.mem_flatMap, List.mem_map]
      exact ⟨f, hf, o, hoK, rfl⟩
    · intro x hx
      by_cases hxb : x = b
      · subst hxb; simp only [if_true]; exact ⟨ho1, ho2⟩
      · simp only [hxb, if_false]
        exact hfa x ((List.mem_cons.1 hx).resolve_left hxb)

theorem stable_iff_finite (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    ListingStable S I q ↔ ∀ β ∈ assigns (unlistedCands S I) S.K,
      semanticAnswer { I with org := (extend S (unlistedCands S I) β).org } q =
        semanticAnswer { I with org := S.org } q :=
  ⟨fun h β _ => h _ (extend_ext S _ β), fun h S' hS =>
    let ⟨β, hβ, hab⟩ := cover_assigns S.K (assignOf S') (unlistedCands S I)
    (verdict_extend hk hS hab).symm.trans (h β hβ)⟩

/-! ## Off the fragment -/

theorem Ic_unlisted : unlistedCands Counterexamples.S Counterexamples.Ic = [] := by decide

theorem cell_criterion_fails :
    (∀ β ∈ assigns (unlistedCands Counterexamples.S Counterexamples.Ic) Counterexamples.S.K,
      semanticAnswer { Counterexamples.Ic with org := (extend Counterexamples.S
        (unlistedCands Counterexamples.S Counterexamples.Ic) β).org } Counterexamples.qCell =
        semanticAnswer { Counterexamples.Ic with org := Counterexamples.S.org } Counterexamples.qCell) ∧
    ¬ ListingStable Counterexamples.S Counterexamples.Ic Counterexamples.qCell := by
  refine ⟨?_, Counterexamples.cell_unstable⟩
  rw [Ic_unlisted]
  intro β hβ
  simp only [assigns, List.mem_singleton] at hβ
  subst hβ
  have hc : (extend Counterexamples.S [] (fun _ => none)).org.atoms.constituent 3 10 :=
    ⟨by decide, (Cascade.Org.mem_constSet _ (extend Counterexamples.S [] (fun _ => none)).acyclic ⟨3, by decide⟩ 10).1
      (by decide)⟩
  exact ((semanticAnswer_single _).trans (congrArg _ (if_pos hc))).trans
    ((semanticAnswer_single _).trans (congrArg _ (if_pos Counterexamples.cell3_S))).symm

end Cascade.Organization.CellScope.Listing
