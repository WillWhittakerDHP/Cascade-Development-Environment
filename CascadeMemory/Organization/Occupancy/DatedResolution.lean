import CascadeMemory.Organization.Occupancy.TargetTraces
import CascadeMemory.Organization.Occupancy.Attribution

open Cascade.Organization.Occupancy.Replacement (Config repair)
open Cascade.Organization.Occupancy.Replacement.Examples (TwoRoles.separate TwoRoles.Cfg)

/-!
# Dated resolution across admitted histories

Worlds `W`, times `T`, occupancy history `h : W → T → R → K`, condition history
`c : W → T → K → V`, admitted set `A : Set W`.  A report "the occupant of `r` at `t₀` has
condition `v`" has as-made content `asMade h c r t₀ v w := c w t₀ (h w t₀ r) = v`.  Its place
re-reading at `t₁` is the as-made content of the other dated address `(r, t₁)`.  A
constituent-resolved record of the same report keeps `constituentContent c k t₀ v w := c w t₀ k = v`.

* *Which records preserve a report.*  Over all condition histories with at least two values, a record by a
  name whose bearer may vary between worlds preserves the as-made content on `A` iff in every world of `A` the
  name denotes the occupant of `r` at `t₀` (`name_preserves_iff`).  So the constituent record `k` does iff that
  occupant is `k` on all of `A` (`constituent_preserves_iff`); if there is a constituent (`K` nonempty), some
  constituent record does iff the dated designation is rigid on `A` (`exists_constituent_iff_rigid`).  These rest on
  `core_separation`.
* *A later replacement* leaves earlier as-made content as it was (`asMade_eq_of_agree_upTo`,
  `Examples.Witnesses.later_replacement`).
* *A correction* is a change of the admitted set, and `constituent_preserves_iff` is then read at the
  corrected set.  For one replacement of `a` by `b ≠ a` with admitted dates `D`, the
  designation at `t₀` is rigid iff `t₀` is before every date in `D` or at or after every one
  (`rigid_replHist_iff`).  A constituent recorded under the date `d` still preserves the content under the date
  `d'` iff `t₀` is not in the interval from the earlier of the two up to, not including, the later
  (`correction_constituent_iff`).
* *Re-reading at another time.*  With timeless conditions of at least two values, the place re-reading at `t₁`
  preserves the content at `t₀` on `A`, for all conditions, iff the occupants of `r` at `t₀` and `t₁` coincide in
  every world of `A` (`placeReading_preserves_iff_timeless`).  With time-varying conditions of at least
  two values, `t₀ ≠ t₁` and `A` nonempty it does not (`placeReading_not_preserves`).
* *Words of operations.*  Take initial configurations as worlds, positions as times and
  `opHist w σ i r := occAfter (w.take i) σ.occ r` as history.  The target trace of `w` is then constant
  on the admitted configurations iff the dated designation of every role repair in `w` is rigid on them
  (`targetTrace_const_iff_rigid`, `targetTrace_const_iff_constituent_records`), iff they agree on `S w`
  (`targetTrace_const_iff`, `rigid_all_iff_agree_S`).  On several admitted configurations a designation need not be
  rigid (`record_does_not_resolve`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Organization.Occupancy.DatedResolution

open Attribution (repl)

section Abstract

variable {W T R K V : Type}

/-- As-made content of "the occupant of `r` at `t` has condition `v`", at world `w`.  The place re-reading at `t₁`
of a report about role `r` is `asMade h c r t₁ v`. -/
def asMade (h : W → T → R → K) (c : W → T → K → V) (r : R) (t : T) (v : V) (w : W) : Prop :=
  c w t (h w t r) = v

/-- Content of the constituent-resolved record "constituent `k` has condition `v` at `t`". -/
def constituentContent (c : W → T → K → V) (k : K) (t : T) (v : V) (w : W) : Prop :=
  c w t k = v

/-- Two contents agree at every admitted world. -/
def PreservesOn (A : Set W) (P Q : W → Prop) : Prop := ∀ w ∈ A, (P w ↔ Q w)

/-- The dated designation `(r, t)` is rigid on `A`: every admitted history puts the same
constituent in `r` at `t`. -/
def RigidOn (A : Set W) (h : W → T → R → K) (r : R) (t : T) : Prop :=
  ∀ w ∈ A, ∀ w' ∈ A, h w t r = h w' t r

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

theorem name_preserves_iff [Nontrivial V] (A : Set W) (h : W → T → R → K) (r : R) (t : T) (n : W → K)
    (v : V) :
    (∀ c : W → T → K → V, PreservesOn A (asMade h c r t v) (fun w => c w t (n w) = v)) ↔
      ∀ w ∈ A, h w t r = n w := by
  rw [← core_separation A (fun w => h w t r) n v]
  exact ⟨fun H c => H fun w _ => c w, fun H c => H fun w => c w t⟩

theorem constituent_preserves_iff [Nontrivial V] (A : Set W) (h : W → T → R → K) (r : R)
    (t₀ : T) (k : K) (v : V) :
    (∀ c : W → T → K → V, PreservesOn A (asMade h c r t₀ v) (constituentContent c k t₀ v)) ↔
      ∀ w ∈ A, h w t₀ r = k :=
  name_preserves_iff A h r t₀ (fun _ => k) v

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

theorem placeReading_preserves_iff_timeless [Nontrivial V] (A : Set W) (h : W → T → R → K)
    (r : R) (t₀ t₁ : T) (v : V) :
    (∀ c₀ : W → K → V, PreservesOn A (asMade h (fun w _ => c₀ w) r t₀ v)
        (asMade h (fun w _ => c₀ w) r t₁ v)) ↔ ∀ w ∈ A, h w t₀ r = h w t₁ r :=
  core_separation A (fun w => h w t₀ r) (fun w => h w t₁ r) v

theorem placeReading_not_preserves [Nontrivial V] (A : Set W) (h : W → T → R → K) (r : R)
    (t₀ t₁ : T) (ht : t₀ ≠ t₁) (v : V) (w₀ : W) (hw₀ : w₀ ∈ A) :
    ¬ ∀ c : W → T → K → V, PreservesOn A (asMade h c r t₀ v) (asMade h c r t₁ v) := by
  classical
  intro H
  obtain ⟨v', hv'⟩ := exists_ne v
  have := H (fun _ t _ => if t = t₁ then v' else v) w₀ hw₀
  simp [asMade, ht, hv'] at this

/-! ## A later replacement does not change earlier as-made content -/

theorem asMade_eq_of_agree_upTo [Preorder T] (h h' : W → T → R → K) (c c' : W → T → K → V)
    (t₀ : T) (hh : ∀ w, ∀ t ≤ t₀, h w t = h' w t) (hc : ∀ w, ∀ t ≤ t₀, c w t = c' w t) :
    ∀ t ≤ t₀, ∀ (r : R) (v : V), asMade h c r t v = asMade h' c' r t v := by
  intro t ht r v
  funext w
  simp only [asMade, hh w t ht, hc w t ht]

/-! ## Correction is a change of admitted set

After a correction `A → A'`, a constituent record keeps preserving the as-made content iff the
occupant at `t₀` is `k` throughout `A'`: this is `constituent_preserves_iff` at `A'`.  The content
`asMade h c r t₀ v` of the dated-role record does not mention the admitted set. -/

section Replacement

variable [LinearOrder T]

/-! One role, one replacement of `a` by `b` at date `d`: the single-replacement history
`Cascade.Organization.Occupancy.Attribution.repl a b d`. -/

/-- Worlds are replacement dates; the single role is `()`. -/
def replHist (a b : K) : T → T → Unit → K := fun d t _ => repl a b d t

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

/-! ## Witnesses -/

namespace Examples.Witnesses

/-- Old history: the single role holds constituent `false` at all times. -/
def hOld : Unit → ℕ → Unit → Bool := fun _ _ _ => false
/-- New history: replaced by `true` at time `1`. -/
def hNew : Unit → ℕ → Unit → Bool := fun _ t _ => decide (1 ≤ t)
/-- Each constituent's condition is its own name, at all times. -/
def cId : Unit → ℕ → Bool → Bool := fun _ _ k => k

theorem later_replacement :
    asMade hOld cId () 0 false = asMade hNew cId () 0 false ∧
      asMade hOld cId () 1 false () ∧ ¬ asMade hNew cId () 1 false () := by
  refine ⟨?_, rfl, by simp [asMade, hNew, cId]⟩
  refine asMade_eq_of_agree_upTo hOld hNew cId cId 0 ?_ (fun _ _ _ => rfl) 0 le_rfl () false
  intro w t ht
  have : t = 0 := Nat.le_zero.mp ht
  subst this
  rfl

end Examples.Witnesses

/-! ## The target trace of a word as dated designation over admitted initial configurations -/

section Operational

open TargetTraces

variable {R K V : Type} [DecidableEq R] [DecidableEq K]

theorem targetTrace_getElem? (w : List (Letter R K V)) (σ : Config R K V) (i : ℕ) :
    (targetTrace w σ)[i]? = w[i]?.map (fun a => a.target (run (w.take i) σ)) := by
  induction w generalizing σ i with
  | nil => simp [targetTrace]
  | cons a w ih =>
    cases i with
    | zero => simp [targetTrace, run]
    | succ i => simp [targetTrace, run, ih]

/-- The occupancy history generated by running `w` from `σ`: the occupant of `r` at position `i`
(after the first `i` letters). Worlds are initial configurations, times are positions, and the word is the same in
every world. -/
def opHist (w : List (Letter R K V)) : Config R K V → ℕ → R → K :=
  fun σ i r => occAfter (w.take i) σ.occ r

theorem role_target_eq (w : List (Letter R K V)) (σ : Config R K V) (i : ℕ) (r : R) (v : V)
    (hi : w[i]? = some (Letter.role r v)) :
    (targetTrace w σ)[i]? = some (some (opHist w σ i r)) := by
  rw [targetTrace_getElem?, hi]
  simp [Letter.target, opHist, run_occ]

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

theorem targetTrace_const_iff (w : List (Letter R K V)) (A₀ : Set (Config R K V)) :
    (∀ σ ∈ A₀, ∀ σ' ∈ A₀, targetTrace w σ = targetTrace w σ') ↔
      ∀ σ ∈ A₀, ∀ σ' ∈ A₀, ∀ r ∈ S w, σ.occ r = σ'.occ r := by
  simp only [targetTrace_eq_iff]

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

theorem rigid_all_iff_agree_S (w : List (Letter R K V)) (A₀ : Set (Config R K V)) :
    (∀ i (r : R) (v : V), w[i]? = some (Letter.role r v) → RigidOn A₀ (opHist w) r i) ↔
      ∀ σ ∈ A₀, ∀ σ' ∈ A₀, ∀ r ∈ S w, σ.occ r = σ'.occ r := by
  rw [← targetTrace_const_iff_rigid, targetTrace_const_iff]

theorem targetTrace_const_iff_constituent_records {X : Type} [Nontrivial X] [Nonempty K]
    (w : List (Letter R K V)) (A₀ : Set (Config R K V)) (x : X) :
    (∀ σ ∈ A₀, ∀ σ' ∈ A₀, targetTrace w σ = targetTrace w σ') ↔
      ∀ i (r : R) (v : V), w[i]? = some (Letter.role r v) →
        ∃ k, ∀ c : Config R K V → ℕ → K → X,
          PreservesOn A₀ (asMade (opHist w) c r i x) (constituentContent c k i x) := by
  rw [targetTrace_const_iff_rigid]
  simp only [exists_constituent_iff_rigid]

theorem record_does_not_resolve :
    ¬ RigidOn ({Replacement.Examples.TwoRoles.separate, Replacement.Examples.TwoRoles.swapped} :
        Set Replacement.Examples.TwoRoles.Cfg)
      (opHist Examples.Witnesses.w) false 0 := by
  intro H
  have := H Replacement.Examples.TwoRoles.separate (by simp) Replacement.Examples.TwoRoles.swapped (by simp)
  revert this
  decide

end Operational

end Cascade.Organization.Occupancy.DatedResolution
