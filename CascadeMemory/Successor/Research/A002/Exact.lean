import Research.A002.Converse

/-!
# A002 — the exact listing marker on the class-blob fragment

Suppose every key the question, the constraints and the *called* laws read is a class blob
(`∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound`).  A listing extension `S'` then changes
atoms only at the candidate bearers `S` does not list (`unlistedCands`), and only through
(`b ∈ S'.bs`, `S'.cls k b` for `k < K`).  So:

* `A002.extend S U α` — the canonical listing extension realizing an assignment
  `α : Nat → Option (Nat → Bool)` on `U` (`none`: not listed; `some v`: listed with class vector `v`);
* `A002.stable_iff_canonical` — listing-stable ⟺ the verdict over `extend S U α` equals the verdict
  over `S` for every assignment `α`;
* `A002.stable_iff_finite` — the same with `α` ranging over the finite list `assigns U K` (one entry per
  choice of "unlisted" or a vector in `Bool^K`, for each unlisted candidate);
* `A002.stableCheck` / `A002.stableCheck_sound` — an executable check (the public evaluator on each of
  the finitely many extensions), tied to the semantic statement by `Cascade.askIn_sound`.
-/

namespace A002
open Cascade Cascade.Answer Cascade.Reference Organization.CellGen

/-- An assignment to bearers: `none` — not listed; `some v` — listed, in class `k` iff `v k`. -/
abbrev Assign := Nat → Option (Nat → Bool)

/-- The candidate bearers `S` does not list. -/
def unlistedCands (S : Spec) (I : Input) : List Nat :=
  I.toA.candBearers.filter (fun b => !S.bs.contains b)

theorem mem_unlistedCands {S : Spec} {I : Input} {b : Nat} :
    b ∈ unlistedCands S I ↔ b ∈ I.toA.candBearers ∧ b ∉ S.bs := by
  simp [unlistedCands]

/-- **The canonical listing extension** of `S` realizing `α` on `U`. -/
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

/-- **At a class blob, an atom depends only on listing and the class vector below `K`.** -/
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

/-- **A listing extension agrees with its canonical extension** at every class-blob key, at every
candidate bearer. -/
theorem ext_agree_canonical {S S' : Spec} (h : Spec.ListingExtension S S') (I : Input) {k : Key}
    (hk : k.whole < S.classBlobBound) {b : Nat} (hb : b ∈ I.toA.candBearers) :
    (extend S (unlistedCands S I) (assignOf S')).org.atoms.holds k b ↔ S'.org.atoms.holds k b := by
  have hK : S'.K = S.K := by simp [Spec.K, h.ks_eq]
  have hk' : k.whole < S'.classBlobBound := by
    unfold Spec.classBlobBound at hk ⊢; rw [h.np_eq, hK]; exact hk
  refine holds_congr (S1 := S') (by simp [extend, h.np_eq]) (by simp [extend, h.ks_eq]) hk' ?_ ?_
  · by_cases hbS : b ∈ S.bs
    · exact ⟨fun _ => h.listed b hbS, fun _ => List.mem_append_left _ hbS⟩
    · have hU : b ∈ unlistedCands S I := mem_unlistedCands.2 ⟨hb, hbS⟩
      simp only [extend, List.mem_append, List.mem_filter, hbS, false_or, hU, true_and, assignOf]
      by_cases hb' : b ∈ S'.bs <;> simp [hb']
  · intro hb' j _
    by_cases hbS : b ∈ S.bs
    · simp [extend, hbS, h.cls_eq j b hbS]
    · simp [extend, hbS, assignOf, hb']

/-! ## The exact characterization -/

/-- **Exactness on the class-blob fragment**: a question all of whose call-closed keys are class blobs
is listing-stable iff its verdict over every canonical extension (every assignment of "unlisted" or a
class vector to the unlisted candidates) is its verdict over `S`. -/
theorem stable_iff_canonical (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    ListingStable S I q ↔ ∀ α : Assign,
      semanticAnswer { I with org := (extend S (unlistedCands S I) α).org } q =
        semanticAnswer { I with org := S.org } q := by
  constructor
  · intro h α; exact h _ (extend_ext S _ α)
  · intro h S' hS'
    rw [← h (assignOf S')]
    rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
    exact semanticAnswerA_congrC fun k hk' b hb => (ext_agree_canonical hS' I (hk k hk') hb).symm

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

/-- Two assignments say the same of the bearers of `U`, below `K`. -/
def AgreeOn (K : Nat) (U : List Nat) (α β : Assign) : Prop :=
  ∀ b ∈ U, (α b).isSome = (β b).isSome ∧ ∀ v w, α b = some v → β b = some w → ∀ j < K, v j = w j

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

/-- Assignments that agree on the unlisted candidates (below `K`) give the same verdict. -/
theorem verdict_agree (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) {α β : Assign}
    (hab : AgreeOn S.K (unlistedCands S I) α β) :
    semanticAnswer { I with org := (extend S (unlistedCands S I) α).org } q =
      semanticAnswer { I with org := (extend S (unlistedCands S I) β).org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine semanticAnswerA_congrC fun k hk' b hb => ?_
  have hkk : k.whole < (extend S (unlistedCands S I) α).classBlobBound := hk k hk'
  refine (holds_congr (S1 := extend S (unlistedCands S I) α) (S2 := extend S (unlistedCands S I) β)
    rfl rfl hkk ?_ ?_).symm
  · by_cases hbS : b ∈ S.bs
    · exact ⟨fun _ => List.mem_append_left _ hbS, fun _ => List.mem_append_left _ hbS⟩
    · have hU : b ∈ unlistedCands S I := mem_unlistedCands.2 ⟨hb, hbS⟩
      have h1 := (hab b hU).1
      simp only [extend, List.mem_append, List.mem_filter, hbS, false_or, hU, true_and]
      rw [h1]
  · intro hbα j hj
    by_cases hbS : b ∈ S.bs
    · simp [extend, hbS]
    · have hU : b ∈ unlistedCands S I := mem_unlistedCands.2 ⟨hb, hbS⟩
      have hsome : (α b).isSome = true := by
        simp only [extend, List.mem_append, List.mem_filter, hbS, false_or] at hbα; exact hbα.2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hab b hU).1 ▸ hsome)
      have := (hab b hU).2 v w hv hw j hj
      simp [extend, hbS, hv, hw, this]

/-- **Exactness, finitely**: on the class-blob fragment, listing-stability is the equality of the
verdict over `S` with the verdict over each of the finitely many canonical extensions
`extend S U β`, `β ∈ assigns U K` (`U` the unlisted candidates). -/
theorem stable_iff_finite (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    ListingStable S I q ↔ ∀ β ∈ assigns (unlistedCands S I) S.K,
      semanticAnswer { I with org := (extend S (unlistedCands S I) β).org } q =
        semanticAnswer { I with org := S.org } q := by
  rw [stable_iff_canonical S I q hk]
  constructor
  · intro h β _; exact h β
  · intro h α
    obtain ⟨β, hβ, hab⟩ := cover_assigns S.K α (unlistedCands S I)
    rw [verdict_agree S I q hk hab]; exact h β hβ

/-! ## An executable check, tied to the semantics -/

/-- The verdict of the public polar evaluator, if it answers. -/
def verdictOf (I : Input) (q : Question) : Option Verdict :=
  match askIn Setting.polar ⟨I, q⟩ with
  | .answered v _ => some v
  | .refused _ => none

theorem verdictOf_sound {I : Input} {q : Question} {v : Verdict} (h : verdictOf I q = some v) :
    v = semanticAnswer I q := by
  unfold verdictOf at h
  split at h
  · rename_i v' r hask
    cases h
    exact askIn_sound hask
  · cases h

/-- **The executable stability check**: run the evaluator over `S` and over each canonical extension;
`none` if any run is refused, otherwise whether all verdicts agree. -/
def stableCheck (S : Spec) (I : Input) (q : Question) : Option Bool :=
  match verdictOf { I with org := S.org } q with
  | none => none
  | some v0 =>
    let vs := (assigns (unlistedCands S I) S.K).map
      (fun β => verdictOf { I with org := (extend S (unlistedCands S I) β).org } q)
    if vs.all (fun o => o.isSome) then some (vs.all (fun o => decide (o = some v0))) else none

/-- **Soundness of the check** on the class-blob fragment: when it returns `some r`, `r` says exactly
whether the question is listing-stable. -/
theorem stableCheck_sound (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) {r : Bool}
    (h : stableCheck S I q = some r) : (ListingStable S I q ↔ r = true) := by
  unfold stableCheck at h
  split at h
  · cases h
  · rename_i v0 hv0
    have e0 := verdictOf_sound hv0
    simp only at h
    split at h
    · rename_i hall
      cases h
      rw [stable_iff_finite S I q hk]
      simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, decide_eq_true_eq, Option.isSome_iff_exists] at hall ⊢
      constructor
      · intro hst β hβ
        obtain ⟨w, hw⟩ := hall β hβ
        rw [hw, verdictOf_sound hw, hst β hβ, ← e0]
      · intro hall' β hβ
        rw [← verdictOf_sound (hall' β hβ), e0]
    · cases h

/-! ## Checks on the examples -/

/-- The fragment hypothesis for (b): the question reads only the class blob `2`. -/
theorem b_fragment : ∀ k ∈ relevantKeysC Conv.Ib.toA Conv.qGas, k.whole < Conv.S.classBlobBound := by
  rw [Conv.b_keysC]; decide

/-- (b), recovered by the exact criterion: stable (proved in `Conv.b_witness`), so every canonical
extension gives `S`'s verdict. -/
theorem b_canonical : ∀ β ∈ assigns (unlistedCands Conv.S Conv.Ib) Conv.S.K,
    semanticAnswer { Conv.Ib with org := (extend Conv.S (unlistedCands Conv.S Conv.Ib) β).org } Conv.qGas =
      semanticAnswer { Conv.Ib with org := Conv.S.org } Conv.qGas :=
  (stable_iff_finite _ _ _ b_fragment).1 Conv.b_witness.1

/-! An unstable fragment question: "is description 0 (candidate `13`, unlisted) gas?", asked of
the input `Conv.Ib2` (one description whose only candidate is the unlisted `13`), which (b′) asks
the tautological question. -/

theorem u_keysC : relevantKeysC Conv.Ib2.toA Conv.qGas = [.constituent 2] := by
  simp [relevantKeysC, ckeys, Conv.qGas, Conv.Ib2, Input.toA]

theorem u_fragment : ∀ k ∈ relevantKeysC Conv.Ib2.toA Conv.qGas, k.whole < Conv.S.classBlobBound := by
  rw [u_keysC]; decide

/-! ### Off the fragment: cell blobs break the criterion -/

theorem Ic_unlisted : unlistedCands Conv.S Conv.Ic = [] := by decide

/-- **The finite criterion is not sound once a cell blob is read**: for "is description 0 (candidate
`10`, listed) in cell blob `3`?" there are no unlisted candidates, the single canonical extension gives
`S`'s verdict, and yet the question is not listing-stable (`Conv.cell_unstable`): an extension listing
a non-candidate bearer `11` first renumbers the cells. -/
theorem cell_criterion_fails :
    (∀ β ∈ assigns (unlistedCands Conv.S Conv.Ic) Conv.S.K,
      semanticAnswer { Conv.Ic with org := (extend Conv.S (unlistedCands Conv.S Conv.Ic) β).org } Conv.qCell =
        semanticAnswer { Conv.Ic with org := Conv.S.org } Conv.qCell) ∧
    ¬ ListingStable Conv.S Conv.Ic Conv.qCell := by
  refine ⟨?_, Conv.cell_unstable⟩
  rw [Ic_unlisted]
  intro β hβ
  simp only [assigns, List.mem_singleton] at hβ
  subst hβ
  have hc : (extend Conv.S [] (fun _ => none)).org.atoms.constituent 3 10 :=
    ⟨by decide, (Cascade.Org.mem_constSet _ (extend Conv.S [] (fun _ => none)).acyclic ⟨3, by decide⟩ 10).1
      (by decide)⟩
  rw [Conv.cell_verdict _ hc, Conv.cell_verdict _ Conv.cell3_S]

end A002

open A002 in
#eval (stableCheck Conv.S Conv.Ib Conv.qGas, stableCheck Conv.S Conv.Ib2 Conv.qTaut,
  stableCheck Conv.S Conv.Ib2 Conv.qGas, (assigns (unlistedCands Conv.S Conv.Ib2) Conv.S.K).length)
