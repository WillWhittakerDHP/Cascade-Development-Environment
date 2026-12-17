import Research.ReplacementTargetTrace

open B3A13.Replacement (Config repair)


/-!
# B029 · Dated resolution across admitted histories

Nothing here is adopted.  Imports Mathlib and `Research.ReplacementTargetTrace` (card bvyg4nj2).

Model.  Worlds `W`, times `T`, occupancy history `h : W → T → R → K`, condition history
`c : W → T → K → V`, admitted set `A : Set W`.  A report "the occupant of `r` at `t₀` has
condition `v`" has as-made content `asMade h c r t₀ v w := c w t₀ (h w t₀ r) = v`.  Its place
re-reading at `t₁` is the as-made content of the other dated address `(r, t₁)`.  A
constituent-resolved record of the same report keeps `constituentContent c k t₀ v w := c w t₀ k = v`.

* F1 `constituent_preserves_iff`: over all condition histories (V nontrivial), the constituent
  record `k` preserves the as-made content on `A` iff the occupant of `r` at `t₀` is `k` on all of
  `A`.  Existential form `exists_constituent_iff_rigid`.  Both are corollaries of
  `core_separation`.
* F2(i) `asMade_eq_of_agree_upTo`, witness `Witness.later_replacement`.
* F2(ii) correction is a change of admitted set: `datedRole_preserves`,
  `constituent_after_correction_iff`, `constituent_survives_of_subset`; the uncertain-replacement-date
  family `rigid_replHist_iff`; jhp85bqx's interval result restated as
  `correction_constituent_iff`; witness `Witness.correction`.
* F3 operational embedding: worlds are initial configurations, times are positions, the occupancy
  history is `opHist w σ i r := occAfter (w.take i) σ.occ r`.  `opHist_rigid_iff` (local),
  `targetTrace_const_iff` (global, via `targetTrace_eq_iff`), the bridge
  `targetTrace_const_iff_rigid` and `targetTrace_const_iff_constituent_records`, and the asymmetry
  `execution_resolves`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace B029.DatedResolution

section Abstract

variable {W T R K V : Type}

/-- As-made content of "the occupant of `r` at `t` has condition `v`", at world `w`. -/
def asMade (h : W → T → R → K) (c : W → T → K → V) (r : R) (t : T) (v : V) (w : W) : Prop :=
  c w t (h w t r) = v

/-- Content of the constituent-resolved record "constituent `k` has condition `v` at `t`". -/
def constituentContent (c : W → T → K → V) (k : K) (t : T) (v : V) (w : W) : Prop :=
  c w t k = v

/-- Place re-reading at `t₁` of a report about role `r`: the report re-evaluated at the place's
occupant at `t₁`.  It is literally the as-made content of the dated address `(r, t₁)`
(`placeReading_eq`). -/
def placeReading (h : W → T → R → K) (c : W → T → K → V) (r : R) (t₁ : T) (v : V) (w : W) :
    Prop :=
  c w t₁ (h w t₁ r) = v

theorem placeReading_eq (h : W → T → R → K) (c : W → T → K → V) (r : R) (t₁ : T) (v : V) :
    placeReading h c r t₁ v = asMade h c r t₁ v := rfl

/-- Two contents agree at every admitted world. -/
def PreservesOn (A : Set W) (P Q : W → Prop) : Prop := ∀ w ∈ A, (P w ↔ Q w)

/-- The dated designation `(r, t)` is rigid on `A`: every admitted history puts the same
constituent in `r` at `t`. -/
def RigidOn (A : Set W) (h : W → T → R → K) (r : R) (t : T) : Prop :=
  ∀ w ∈ A, ∀ w' ∈ A, h w t r = h w' t r

/-- **Core separation.** Over all (world-indexed) evaluations, two designations give the same
value-assertion on `A` iff they designate the same constituent on `A`. -/
theorem core_separation [Nontrivial V] (A : Set W) (k₁ k₂ : W → K) (v : V) :
    (∀ c : W → K → V, ∀ w ∈ A, (c w (k₁ w) = v ↔ c w (k₂ w) = v)) ↔
      ∀ w ∈ A, k₁ w = k₂ w := by
  classical
  constructor
  · intro hP w hw
    by_contra hne
    obtain ⟨v', hv'⟩ := exists_ne v
    have := hP (fun _ k => if k = k₂ w then v' else v) w hw
    simp [hne, hv'] at this
  · intro he c w hw
    rw [he w hw]

/-- **F1.** With nontrivial conditions and all condition histories, the constituent record `k`
preserves the as-made content of the dated report on `A` iff the occupant of `r` at `t₀` is `k`
throughout `A`. -/
theorem constituent_preserves_iff [Nontrivial V] (A : Set W) (h : W → T → R → K) (r : R)
    (t₀ : T) (k : K) (v : V) :
    (∀ c : W → T → K → V, PreservesOn A (asMade h c r t₀ v) (constituentContent c k t₀ v)) ↔
      ∀ w ∈ A, h w t₀ r = k := by
  rw [← core_separation A (fun w => h w t₀ r) (fun _ => k) v]
  constructor
  · intro H c₀ w hw
    exact H (fun w _ => c₀ w) w hw
  · intro H c w hw
    exact H (fun w => c w t₀) w hw

/-- The dated-role record preserves its own as-made content on every admitted set, trivially. -/
theorem datedRole_preserves (A : Set W) (h : W → T → R → K) (c : W → T → K → V) (r : R)
    (t₀ : T) (v : V) : PreservesOn A (asMade h c r t₀ v) (asMade h c r t₀ v) :=
  fun _ _ => Iff.rfl

/-- **F1, existential form.** Some constituent record preserves the as-made content iff the
dated designation is rigid on `A`.  (`Nonempty K` only matters when `A` is empty.) -/
theorem exists_constituent_iff_rigid [Nontrivial V] [Nonempty K] (A : Set W)
    (h : W → T → R → K) (r : R) (t₀ : T) (v : V) :
    (∃ k, ∀ c : W → T → K → V,
        PreservesOn A (asMade h c r t₀ v) (constituentContent c k t₀ v)) ↔ RigidOn A h r t₀ := by
  simp_rw [constituent_preserves_iff]
  constructor
  · rintro ⟨k, hk⟩ w hw w' hw'
    rw [hk w hw, hk w' hw']
  · intro hR
    by_cases hA : A.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hA
      exact ⟨h w₀ t₀ r, fun w hw => hR w hw w₀ hw₀⟩
    · obtain ⟨k⟩ := ‹Nonempty K›
      exact ⟨k, fun w hw => absurd ⟨w, hw⟩ hA⟩

/-- **F1 corollary.** If the occupant at `t₀` is not constant on `A`, no constituent record
preserves the as-made content (while the dated-role record does, `datedRole_preserves`). -/
theorem no_constituent_of_not_rigid [Nontrivial V] (A : Set W) (h : W → T → R → K) (r : R)
    (t₀ : T) (v : V) (hn : ¬ RigidOn A h r t₀) (k : K) :
    ¬ ∀ c : W → T → K → V, PreservesOn A (asMade h c r t₀ v) (constituentContent c k t₀ v) := by
  intro H
  rw [constituent_preserves_iff] at H
  exact hn fun w hw w' hw' => by rw [H w hw, H w' hw']

/-- In a single actual history every dated designation is rigid. -/
theorem rigidOn_singleton (w₀ : W) (h : W → T → R → K) (r : R) (t : T) :
    RigidOn {w₀} h r t := by
  intro w hw w' hw'
  rw [Set.mem_singleton_iff] at hw hw'
  rw [hw, hw']

/-- With timeless conditions, the place re-reading at `t₁` preserves the as-made content at `t₀`
on `A` for every condition assignment iff no admitted history changes the occupant of `r` between
`t₀` and `t₁` (more exactly: the occupants at `t₀` and `t₁` coincide in every admitted world). -/
theorem placeReading_preserves_iff_timeless [Nontrivial V] (A : Set W) (h : W → T → R → K)
    (r : R) (t₀ t₁ : T) (v : V) :
    (∀ c₀ : W → K → V, PreservesOn A (asMade h (fun w _ => c₀ w) r t₀ v)
        (placeReading h (fun w _ => c₀ w) r t₁ v)) ↔ ∀ w ∈ A, h w t₀ r = h w t₁ r :=
  core_separation A (fun w => h w t₀ r) (fun w => h w t₁ r) v

/-- Boundary: with time-varying conditions, a re-reading at a different time never preserves the
as-made content for all condition histories (unless `A` is empty). -/
theorem placeReading_not_preserves [Nontrivial V] (A : Set W) (h : W → T → R → K) (r : R)
    (t₀ t₁ : T) (ht : t₀ ≠ t₁) (v : V) (w₀ : W) (hw₀ : w₀ ∈ A) :
    ¬ ∀ c : W → T → K → V, PreservesOn A (asMade h c r t₀ v) (placeReading h c r t₁ v) := by
  classical
  intro H
  obtain ⟨v', hv'⟩ := exists_ne v
  have := H (fun _ t _ => if t = t₁ then v' else v) w₀ hw₀
  simp [asMade, placeReading, ht, hv'] at this

/-! ## F2 (i): a later replacement does not change earlier as-made content -/

/-- **F2(i).** Histories that agree (occupancy and conditions) at all times `≤ t₀` give every
report dated `≤ t₀` the same as-made content, pointwise in the world. -/
theorem asMade_eq_of_agree_upTo [Preorder T] (h h' : W → T → R → K) (c c' : W → T → K → V)
    (t₀ : T) (hh : ∀ w, ∀ t ≤ t₀, h w t = h' w t) (hc : ∀ w, ∀ t ≤ t₀, c w t = c' w t) :
    ∀ t ≤ t₀, ∀ (r : R) (v : V), asMade h c r t v = asMade h' c' r t v := by
  intro t ht r v
  funext w
  simp only [asMade, hh w t ht, hc w t ht]

/-! ## F2 (ii): correction is a change of admitted set -/

/-- **F2(ii).** After a correction `A → A'`, a constituent record keeps preserving the as-made
content iff the occupant at `t₀` is `k` throughout `A'` (F1 at `A'`); the dated-role record's
content function `asMade h c r t₀ v` does not mention the admitted set at all
(`datedRole_preserves`). -/
theorem constituent_after_correction_iff [Nontrivial V] (A' : Set W) (h : W → T → R → K)
    (r : R) (t₀ : T) (k : K) (v : V) :
    (∀ c : W → T → K → V, PreservesOn A' (asMade h c r t₀ v) (constituentContent c k t₀ v)) ↔
      ∀ w ∈ A', h w t₀ r = k :=
  constituent_preserves_iff A' h r t₀ k v

/-- A correction that only rules histories out (`A' ⊆ A`) never invalidates a constituent
record. -/
theorem constituent_survives_of_subset (A A' : Set W) (hA : A' ⊆ A) (h : W → T → R → K)
    (r : R) (t₀ : T) (k : K) (v : V)
    (H : ∀ c : W → T → K → V, PreservesOn A (asMade h c r t₀ v) (constituentContent c k t₀ v)) :
    ∀ c : W → T → K → V, PreservesOn A' (asMade h c r t₀ v) (constituentContent c k t₀ v) :=
  fun c w hw => H c w (hA hw)

section Replacement

variable [LinearOrder T]

/-- One role, one replacement of `a` by `b` at date `d` (as jhp85bqx's `repl`). -/
def repl (a b : K) (d t : T) : K := if t < d then a else b

/-- Worlds are replacement dates; the single role is `()`. -/
def replHist (a b : K) : T → T → Unit → K := fun d t _ => repl a b d t

/-- Uncertain replacement date: with admitted dates `D`, the dated designation `((), t₀)` is rigid
iff `t₀` is before every admitted date or at/after every admitted date. -/
theorem rigid_replHist_iff (a b : K) (hab : a ≠ b) (D : Set T) (t₀ : T) :
    RigidOn D (replHist a b) () t₀ ↔ (∀ d ∈ D, t₀ < d) ∨ (∀ d ∈ D, d ≤ t₀) := by
  constructor
  · intro hR
    by_contra hc
    push Not at hc
    obtain ⟨⟨d₁, hd₁, h₁⟩, ⟨d₂, hd₂, h₂⟩⟩ := hc
    have := hR d₁ hd₁ d₂ hd₂
    simp only [replHist, repl, not_lt.mpr h₁, h₂, ite_false, ite_true] at this
    exact hab this.symm
  · rintro (H | H) w hw w' hw'
    · simp [replHist, repl, H w hw, H w' hw']
    · simp [replHist, repl, not_lt.mpr (H w hw), not_lt.mpr (H w' hw')]

/-- **jhp85bqx's interval result as an instance of F2(ii).** The constituent record resolved under
the replacement date `d` (`k = repl a b d t₀`) still preserves the as-made content after the
replacement date is corrected to `d'` iff `t₀ ∉ [min d d', max d d')`. -/
theorem correction_constituent_iff [Nontrivial V] (a b : K) (hab : a ≠ b) (d d' t₀ : T)
    (v : V) :
    (∀ c : T → T → K → V, PreservesOn {d'} (asMade (replHist a b) c () t₀ v)
        (constituentContent c (repl a b d t₀) t₀ v)) ↔
      t₀ ∉ Set.Ico (min d d') (max d d') := by
  rw [constituent_preserves_iff]
  simp only [Set.mem_singleton_iff, forall_eq, replHist, repl, Set.mem_Ico, min_le_iff,
    lt_max_iff, not_and, not_or]
  by_cases h1 : t₀ < d <;> by_cases h2 : t₀ < d' <;> simp [h1, h2, hab, hab.symm]

end Replacement

end Abstract

/-! ## F2 witnesses -/

namespace Witness

/-- Old history: the single role holds constituent `false` at all times. -/
def hOld : Unit → ℕ → Unit → Bool := fun _ _ _ => false
/-- New history: replaced by `true` at time `1`. -/
def hNew : Unit → ℕ → Unit → Bool := fun _ t _ => decide (1 ≤ t)
/-- Each constituent's condition is its own name, at all times. -/
def cId : Unit → ℕ → Bool → Bool := fun _ _ k => k

/-- **F2(i) witness.** A replacement at time 1 leaves the as-made content of the report dated 0
unchanged, but changes its place re-reading at time 1. -/
theorem later_replacement :
    asMade hOld cId () 0 false = asMade hNew cId () 0 false ∧
      placeReading hOld cId () 1 false () ∧ ¬ placeReading hNew cId () 1 false () := by
  refine ⟨?_, rfl, by simp [placeReading, hNew, cId]⟩
  refine asMade_eq_of_agree_upTo hOld hNew cId cId 0 ?_ (fun _ _ _ => rfl) 0 le_rfl () false
  intro w t ht
  have : t = 0 := Nat.le_zero.mp ht
  subst this
  rfl

/-- **F2(ii) witness.** Replacement of `false` by `true`, recorded at date 5, corrected to date 3;
report dated 4.  Under `{5}` the constituent record `false` preserves the as-made content; after
the correction to `{3}` it does not; the dated-role record preserves it under both. -/
theorem correction :
    (∀ c : ℕ → ℕ → Bool → Bool, PreservesOn {5} (asMade (replHist false true) c () 4 true)
        (constituentContent c (repl false true 5 4) 4 true)) ∧
      ¬ (∀ c : ℕ → ℕ → Bool → Bool, PreservesOn {3} (asMade (replHist false true) c () 4 true)
        (constituentContent c (repl false true 5 4) 4 true)) ∧
      (∀ c : ℕ → ℕ → Bool → Bool, PreservesOn {5} (asMade (replHist false true) c () 4 true)
        (asMade (replHist false true) c () 4 true) ∧
        PreservesOn {3} (asMade (replHist false true) c () 4 true)
        (asMade (replHist false true) c () 4 true)) := by
  refine ⟨?_, ?_, fun c => ⟨datedRole_preserves _ _ _ _ _ _, datedRole_preserves _ _ _ _ _ _⟩⟩
  · rw [correction_constituent_iff false true (by decide)]
    simp
  · rw [correction_constituent_iff false true (by decide)]
    simp

end Witness

/-! ## F3: the operational target trace as dated designation over admitted initial
configurations -/

section Operational

open B029.TargetTrace

variable {R K V : Type} [DecidableEq R] [DecidableEq K]

/-- Each entry of the target trace is the target of that letter in the configuration reached by
the prefix before it. -/
theorem targetTrace_getElem? (w : List (Letter R K V)) (σ : Config R K V) (i : ℕ) :
    (targetTrace w σ)[i]? = w[i]?.map (fun a => a.target (run (w.take i) σ)) := by
  induction w generalizing σ i with
  | nil => simp [targetTrace]
  | cons a w ih =>
    cases i with
    | zero => simp [targetTrace, run]
    | succ i => simp [targetTrace, run, ih]

/-- The occupancy history generated by running `w` from `σ`: the occupant of `r` at position `i`
(after the first `i` letters). Worlds are initial configurations, times are positions. -/
def opHist (w : List (Letter R K V)) : Config R K V → ℕ → R → K :=
  fun σ i r => occAfter (w.take i) σ.occ r

/-- The target of a role repair at position `i` is the occupant given by the dated designation
`(r, i)` in the generated history. -/
theorem role_target_eq (w : List (Letter R K V)) (σ : Config R K V) (i : ℕ) (r : R) (v : V)
    (hi : w[i]? = some (Letter.role r v)) :
    (targetTrace w σ)[i]? = some (some (opHist w σ i r)) := by
  rw [targetTrace_getElem?, hi]
  simp [Letter.target, opHist, run_occ]

/-- **F3, local.** The dated designation `(r, i)` is rigid over the admitted initial
configurations iff `r` is installed somewhere in the first `i` letters, or the admitted initial
configurations agree on the occupant of `r`. -/
theorem opHist_rigid_iff (w : List (Letter R K V)) (A₀ : Set (Config R K V)) (i : ℕ) (r : R) :
    RigidOn A₀ (opHist w) r i ↔
      r ∉ U (w.take i) ∨ ∀ σ ∈ A₀, ∀ σ' ∈ A₀, σ.occ r = σ'.occ r := by
  by_cases hr : r ∈ U (w.take i)
  · have key : ∀ o : R → K, occAfter (w.take i) o r = o r :=
      fun o => occAfter_of_mem_U _ o r hr
    simp only [RigidOn, opHist, key, hr, not_true_eq_false, false_or]
  · have key : ∀ σ σ' : Config R K V, opHist w σ i r = opHist w σ' i r :=
      fun σ σ' => occAfter_of_not_mem_U _ _ _ r hr
    exact iff_of_true (fun σ _ σ' _ => key σ σ') (Or.inl hr)

/-- **F3, global** (from `targetTrace_eq_iff`).  The whole target trace is constant on `A₀` iff
the admitted initial occupancies agree on `S w`. -/
theorem targetTrace_const_iff (w : List (Letter R K V)) (A₀ : Set (Config R K V)) :
    (∀ σ ∈ A₀, ∀ σ' ∈ A₀, targetTrace w σ = targetTrace w σ') ↔
      ∀ σ ∈ A₀, ∀ σ' ∈ A₀, ∀ r ∈ S w, σ.occ r = σ'.occ r := by
  simp only [targetTrace_eq_iff]

/-- **F3 bridge.** The target trace is constant on the admitted initial configurations iff the
dated designation of every role repair in `w` is rigid on them. -/
theorem targetTrace_const_iff_rigid (w : List (Letter R K V)) (A₀ : Set (Config R K V)) :
    (∀ σ ∈ A₀, ∀ σ' ∈ A₀, targetTrace w σ = targetTrace w σ') ↔
      ∀ i (r : R) (v : V), w[i]? = some (Letter.role r v) → RigidOn A₀ (opHist w) r i := by
  constructor
  · intro H i r v hi σ hσ σ' hσ'
    have e := congrArg (·[i]?) (H σ hσ σ' hσ')
    simp only [role_target_eq w _ i r v hi, Option.some.injEq] at e
    exact e
  · intro H σ hσ σ' hσ'
    apply List.ext_getElem?
    intro i
    rw [targetTrace_getElem?, targetTrace_getElem?]
    cases hi : w[i]? with
    | none => rfl
    | some a =>
      cases a with
      | rep k v => rfl
      | ins r k => rfl
      | role r v =>
        have := H i r v hi σ hσ σ' hσ'
        simp only [opHist] at this
        simp [Letter.target, run_occ, this]

/-- The bridge and the global form together: every role repair's dated designation is rigid on
`A₀` iff the admitted initial occupancies agree on `S w`. -/
theorem rigid_all_iff_agree_S (w : List (Letter R K V)) (A₀ : Set (Config R K V)) :
    (∀ i (r : R) (v : V), w[i]? = some (Letter.role r v) → RigidOn A₀ (opHist w) r i) ↔
      ∀ σ ∈ A₀, ∀ σ' ∈ A₀, ∀ r ∈ S w, σ.occ r = σ'.occ r := by
  rw [← targetTrace_const_iff_rigid, targetTrace_const_iff]

/-- **F3 bridge, through F1.** The target trace is constant on `A₀` iff, for each role repair
`role r _` at position `i` and each report value `x`, some constituent record preserves the
as-made content of "the occupant of `r` at `i` has condition `x`" over all condition histories. -/
theorem targetTrace_const_iff_constituent_records {X : Type} [Nontrivial X] [Nonempty K]
    (w : List (Letter R K V)) (A₀ : Set (Config R K V)) (x : X) :
    (∀ σ ∈ A₀, ∀ σ' ∈ A₀, targetTrace w σ = targetTrace w σ') ↔
      ∀ i (r : R) (v : V), w[i]? = some (Letter.role r v) →
        ∃ k, ∀ c : Config R K V → ℕ → K → X,
          PreservesOn A₀ (asMade (opHist w) c r i x) (constituentContent c k i x) := by
  rw [targetTrace_const_iff_rigid]
  simp only [exists_constituent_iff_rigid]

/-- **Asymmetry.** In one actual history (a single initial configuration) every dated
designation is rigid, so execution always resolves its targets. -/
theorem execution_resolves (w : List (Letter R K V)) (σ : Config R K V) :
    ∀ i (r : R) (v : V), w[i]? = some (Letter.role r v) → RigidOn {σ} (opHist w) r i :=
  fun i r _ _ => rigidOn_singleton σ (opHist w) r i

/-- Operational instance of the record side: two admitted initial configurations differing at a
role repaired before installation (`Witness.σ`, `Witness.σ'` of the target-trace file) leave
the first role repair's designation non-rigid, so no constituent record resolves it. -/
theorem record_does_not_resolve :
    ¬ RigidOn ({TargetTrace.Witness.σ, TargetTrace.Witness.σ'} : Set (TargetTrace.Witness.Cfg))
      (opHist TargetTrace.Witness.w) false 0 := by
  intro H
  have := H TargetTrace.Witness.σ (by simp) TargetTrace.Witness.σ' (by simp)
  revert this
  decide

end Operational

end B029.DatedResolution

#print axioms B029.DatedResolution.core_separation
#print axioms B029.DatedResolution.constituent_preserves_iff
#print axioms B029.DatedResolution.exists_constituent_iff_rigid
#print axioms B029.DatedResolution.no_constituent_of_not_rigid
#print axioms B029.DatedResolution.placeReading_preserves_iff_timeless
#print axioms B029.DatedResolution.placeReading_not_preserves
#print axioms B029.DatedResolution.asMade_eq_of_agree_upTo
#print axioms B029.DatedResolution.constituent_after_correction_iff
#print axioms B029.DatedResolution.rigid_replHist_iff
#print axioms B029.DatedResolution.correction_constituent_iff
#print axioms B029.DatedResolution.Witness.later_replacement
#print axioms B029.DatedResolution.Witness.correction
#print axioms B029.DatedResolution.targetTrace_getElem?
#print axioms B029.DatedResolution.opHist_rigid_iff
#print axioms B029.DatedResolution.targetTrace_const_iff
#print axioms B029.DatedResolution.targetTrace_const_iff_rigid
#print axioms B029.DatedResolution.rigid_all_iff_agree_S
#print axioms B029.DatedResolution.targetTrace_const_iff_constituent_records
#print axioms B029.DatedResolution.execution_resolves
#print axioms B029.DatedResolution.record_does_not_resolve
