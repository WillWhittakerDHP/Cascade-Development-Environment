import COMMISSIONS.«B3-A13».state.Change
import COMMISSIONS.«B3-A13».state.Views
import COMMISSIONS.«B3-A13».state.Replacement
import COMMISSIONS.«B3-A13».state.Bridge
import COMMISSIONS.«B3-A13».state.PriorRestrictedSufficiency
import Mathlib.Algebra.Module.Submodule.Ker

/-!
# B3-A13 · Openings (RR-15 formalizer-4)

Nothing here is adopted.  Statements on the modules' own definitions (`B3A13.Change`,
`B3A13.Replacement`, `B3A13.Views`), answering three open items.

1. **Present sufficiency, relativized** (w33xyqtz, b2r4p929).  For a prior `A₀` and a family `Ψ`
   of grounds about the earlier time, the present determines the effect of every `ψ ∈ Ψ` over
   lawful history attributions with past in `A₀` iff every `ψ ∈ Ψ` is constant on each
   `A₀ ∩ pred τ w'` (`present_sufficient_on_grounds_iff`).  w33xyqtz is the case `A₀ = univ`
   (`present_sufficient_grounds_iff`, as conjectured); b2r4p929's `present_sufficient_on_iff` and
   w6bdvzf5's `present_sufficient_iff` are re-derived as corollaries with `Ψ = all grounds`
   (`present_sufficient_on_iff_of_grounds`, `present_sufficient_iff_of_grounds`).  Linear instance
   over any ring: `ker A ≤ ker g` (`present_sufficient_linear_iff`), and `ker A ⊓ P ≤ ker g` on a
   submodule prior `P` (`present_sufficient_linear_on_iff`).
2. **Operation classes** (s42n33p2).  Under constituent repairs alone the Nerode state is
   (occupancy, conditions on occupied constituents) (`repairs_future_equiv_iff`); under
   role-addressed repairs alone it is (role state, co-occupancy pattern)
   (`roleRepairs_future_equiv_iff`), so with one role it is the role state
   (`one_role_roleRepairs_iff`); under {repairRole, install} it is the whole configuration
   (`roleInstall_future_equiv_iff`).
3. **Views on `{00, 01, 10}`** (v2e6h3kd).  The coordinate views neither separate nor glue there;
   on the free product they glue but do not separate; under the coupled law they separate but do
   not glue (`Views.coord_boundaries`).
-/

set_option autoImplicit false

namespace B3A13.Change

variable {W : Type}

/-- The possible predecessors of `w'` under the law `τ`. -/
def pred (τ : W → W → Prop) (w' : W) : Set W := {w | τ w w'}

/-- A ground is constant on a set (wholly contains it or misses it) iff membership agrees
across the set. -/
theorem constant_on_iff (S ψ : Set W) :
    (S ⊆ ψ ∨ S ∩ ψ = ∅) ↔ ∀ w ∈ S, ∀ v ∈ S, (w ∈ ψ ↔ v ∈ ψ) := by
  constructor
  · rintro (h | h) w hw v hv
    · exact ⟨fun _ => h hv, fun _ => h hw⟩
    · have hn := Set.eq_empty_iff_forall_notMem.mp h
      exact ⟨fun hwψ => absurd ⟨hw, hwψ⟩ (hn w), fun hvψ => absurd ⟨hv, hvψ⟩ (hn v)⟩
  · intro h
    by_cases hex : ∃ w ∈ S, w ∈ ψ
    · obtain ⟨w, hw, hwψ⟩ := hex
      exact Or.inl fun v hv => (h w hw v hv).mp hwψ
    · simp only [not_exists, not_and] at hex
      exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun v hv => hex v hv.1 hv.2)

/-- **Joint relaxation (prior and grounds), pointwise form.**  Over history attributions whose
past lies in the prior `A₀`, the present determines the effect of every ground in `Ψ` iff each
ground in `Ψ` has the same membership at any two `A₀`-predecessors of a common successor. -/
theorem present_sufficient_on_grounds_iff' (τ : W → W → Prop) (A₀ : Set W) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', ∀ w ∈ A₀, ∀ v ∈ A₀, τ w w' → τ v w' → (w ∈ ψ ↔ v ∈ ψ)) := by
  constructor
  · intro h ψ hψ w' w hw v hv htw htv
    have hp : present ({(w, w')} : Set (W × W)) = present {(v, w')} := by
      simp [present, Set.image_singleton]
    have hsw : ({(w, w')} : Set (W × W)) ⊆ lawful τ ∩ before A₀ := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨htw, hw⟩
    have hsv : ({(v, w')} : Set (W × W)) ⊆ lawful τ ∩ before A₀ := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨htv, hv⟩
    have e := h _ _ hsw hsv hp ψ hψ
    -- membership of `w'` in the two presents
    have mem : ∀ u : W, (w' ∈ present ({(u, w')} ∩ before ψ) ↔ u ∈ ψ) := by
      intro u
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hab, ha⟩, -⟩
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        exact ha
      · intro hu; exact ⟨(u, w'), ⟨rfl, hu⟩, rfl⟩
    rw [← mem w, ← mem v, e]
  · intro hb
    have key : ∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) ⊆ present (H' ∩ before ψ) := by
      intro H H' hH hH' hp ψ hψ x hx
      obtain ⟨⟨w, w'⟩, ⟨hwH, hwψ⟩, rfl⟩ := hx
      have : w' ∈ present H' := hp ▸ ⟨(w, w'), hwH, rfl⟩
      obtain ⟨⟨v, w''⟩, hvH, hv⟩ := this
      simp only at hv; subst hv
      have e := hb ψ hψ _ w (hH hwH).2 v (hH' hvH).2 (hH hwH).1 (hH' hvH).1
      exact ⟨(v, w''), ⟨hvH, e.mp hwψ⟩, rfl⟩
    intro H H' hH hH' hp ψ hψ
    exact Set.Subset.antisymm (key H H' hH hH' hp ψ hψ) (key H' H hH' hH hp.symm ψ hψ)

/-- **Joint relaxation (item 1b), in the card's form**: restricted to the prior `A₀` and the
family `Ψ`, the present suffices iff every ground in `Ψ` is constant on each `A₀ ∩ pred τ w'`. -/
theorem present_sufficient_on_grounds_iff (τ : W → W → Prop) (A₀ : Set W) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅) := by
  rw [present_sufficient_on_grounds_iff']
  refine forall₂_congr fun ψ _ => forall_congr' fun w' => ?_
  rw [constant_on_iff]
  constructor
  · intro h w hw v hv; exact h w hw.1 v hv.1 hw.2 hv.2
  · intro h w hw v hv htw htv; exact h w ⟨hw, htw⟩ v ⟨hv, htv⟩

/-- **w33xyqtz, proved as stated** (the prior is everything): over all lawful history
attributions, the present determines the effect of every ground in `Ψ` iff each ground in `Ψ` is
constant on every predecessor set. -/
theorem present_sufficient_grounds_iff (τ : W → W → Prop) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', pred τ w' ⊆ ψ ∨ pred τ w' ∩ ψ = ∅) := by
  have hb : before (Set.univ : Set W) = Set.univ := by ext h; simp [before]
  have e := present_sufficient_on_grounds_iff τ Set.univ Ψ
  simp only [hb, Set.inter_univ, Set.univ_inter] at e
  exact e

/-- With every ground demanded, Ψ-constancy on prior-restricted predecessor sets is
backward determinism on the prior. -/
theorem all_grounds_constant_iff (τ : W → W → Prop) (A₀ : Set W) :
    (∀ ψ ∈ (Set.univ : Set (Set W)), ∀ w', ∀ w ∈ A₀, ∀ v ∈ A₀, τ w w' → τ v w' →
        (w ∈ ψ ↔ v ∈ ψ)) ↔
      (∀ w ∈ A₀, ∀ v ∈ A₀, ∀ w', τ w w' → τ v w' → w = v) := by
  constructor
  · intro h w hw v hv w' htw htv
    exact ((h {w} trivial w' w hw v hv htw htv).mp rfl).symm
  · intro h ψ _ w' w hw v hv htw htv
    rw [h w hw v hv w' htw htv]

/-- **b2r4p929's `present_sufficient_on_iff` is the case `Ψ = all grounds`** of the joint
theorem (re-derived here as a corollary, same statement). -/
theorem present_sufficient_on_iff_of_grounds (τ : W → W → Prop) (A₀ : Set W) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ w ∈ A₀, ∀ v ∈ A₀, ∀ w', τ w w' → τ v w' → w = v) := by
  rw [← all_grounds_constant_iff, ← present_sufficient_on_grounds_iff']
  simp only [Set.mem_univ, forall_const]

/-- **w6bdvzf5's `present_sufficient_iff` is the case `A₀ = univ`, `Ψ = all grounds`.** -/
theorem present_sufficient_iff_of_grounds (τ : W → W → Prop) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ w v w', τ w w' → τ v w' → w = v) := by
  have hb : before (Set.univ : Set W) = Set.univ := by ext h; simp [before]
  have e := present_sufficient_on_iff_of_grounds τ Set.univ
  simp only [hb, Set.inter_univ, Set.mem_univ, forall_const] at e
  exact e

/-- **w33xyqtz is the case `A₀ = univ` of the joint theorem** and coincides with
`present_sufficient_grounds_iff`; stated here as the explicit specialization. -/
theorem present_sufficient_grounds_iff_eq_joint (τ : W → W → Prop) (Ψ : Set (Set W)) :
    (∀ ψ ∈ Ψ, ∀ w', pred τ w' ⊆ ψ ∨ pred τ w' ∩ ψ = ∅) ↔
      (∀ ψ ∈ Ψ, ∀ w', (Set.univ : Set W) ∩ pred τ w' ⊆ ψ ∨
        (Set.univ : Set W) ∩ pred τ w' ∩ ψ = ∅) := by
  simp only [Set.univ_inter]

namespace Table

/-- The magazine is on the table. -/
def magOn : Set C := {w | w.2 = true}

/-- **A relativized instance on the card's own law**: `onlyBook` is not backward-deterministic,
yet over *all* lawful history attributions the present determines the effect of the ground
"the magazine was on the table" (the magazine cannot move, so the ground is constant on every
predecessor set), while it does not for "the book was on the table". -/
theorem present_sufficient_magazine :
    (∀ H H' : Set (C × C), H ⊆ lawful onlyBook → H' ⊆ lawful onlyBook → present H = present H' →
        ∀ ψ ∈ ({magOn} : Set (Set C)), present (H ∩ before ψ) = present (H' ∩ before ψ)) ∧
      ¬ (∀ H H' : Set (C × C), H ⊆ lawful onlyBook → H' ⊆ lawful onlyBook →
        present H = present H' →
        ∀ ψ ∈ ({bookOn} : Set (Set C)), present (H ∩ before ψ) = present (H' ∩ before ψ)) := by
  constructor
  · rw [present_sufficient_grounds_iff]
    intro ψ hψ w'
    rw [Set.mem_singleton_iff] at hψ; subst hψ
    rw [constant_on_iff]
    intro w hw v hv
    simp only [pred, onlyBook, Set.mem_ofPred_eq] at hw hv
    simp only [magOn, Set.mem_ofPred_eq, ← hw, ← hv]
  · rw [present_sufficient_grounds_iff]
    intro h
    have := (constant_on_iff _ _).mp (h bookOn rfl (true, false)) (true, false) rfl
      (false, false) rfl
    simp [bookOn] at this

end Table

/-! ### The linear instance (item 1c) -/

section Linear

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The law given by a linear endomorphism: `w'` follows `w` iff `w' = A w`. -/
def graph (A : M →ₗ[R] M) : M → M → Prop := fun w w' => w' = A w

/-- The grounds "`g` takes value `c`", one for each `c`. -/
def levelSets (g : M →ₗ[R] N) : Set (Set M) := Set.range fun c => g ⁻¹' {c}

/-- Level sets of `g` are constant on the `P`-restricted predecessor sets of `A` iff
`P ∩ ker A ⊆ ker g`. -/
theorem levelSets_constant_iff (A : M →ₗ[R] M) (g : M →ₗ[R] N) (P : Submodule R M) :
    (∀ ψ ∈ levelSets g, ∀ w', ∀ w ∈ (P : Set M), ∀ v ∈ (P : Set M), graph A w w' →
        graph A v w' → (w ∈ ψ ↔ v ∈ ψ)) ↔
      LinearMap.ker A ⊓ P ≤ LinearMap.ker g := by
  constructor
  · intro h x ⟨hxA, hxP⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hxA
    rw [LinearMap.mem_ker]
    have := h (g ⁻¹' {0}) ⟨0, rfl⟩ 0 x hxP 0 P.zero_mem (by simp [graph, hxA])
      (by simp [graph])
    simpa using this
  · rintro h ψ ⟨c, rfl⟩ w' w hw v hv htw htv
    simp only [graph] at htw htv
    have hk : w - v ∈ LinearMap.ker A ⊓ P :=
      ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, ← htw, ← htv, sub_self],
        P.sub_mem hw hv⟩
    have hg := h hk
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hg]

/-- **Linear instance on a linearly admitted prior** (h66n9zy6's restricted inclusion): among
history attributions whose past lies in the submodule `P`, the present determines the effect of
every level-set ground of `g` iff `P ∩ ker A ⊆ ker g`. -/
theorem present_sufficient_linear_on_iff (A : M →ₗ[R] M) (g : M →ₗ[R] N) (P : Submodule R M) :
    (∀ H H' : Set (M × M), H ⊆ lawful (graph A) ∩ before (P : Set M) →
        H' ⊆ lawful (graph A) ∩ before (P : Set M) → present H = present H' →
        ∀ ψ ∈ levelSets g, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      LinearMap.ker A ⊓ P ≤ LinearMap.ker g := by
  rw [present_sufficient_on_grounds_iff', levelSets_constant_iff]

/-- **Linear instance (item 1c; dbs72p77's kernel inclusion)**: over all lawful history
attributions of the linear law `w' = A w`, the present determines the effect of every level-set
ground of the linear map `g` iff `ker A ⊆ ker g`. -/
theorem present_sufficient_linear_iff (A : M →ₗ[R] M) (g : M →ₗ[R] N) :
    (∀ H H' : Set (M × M), H ⊆ lawful (graph A) → H' ⊆ lawful (graph A) →
        present H = present H' →
        ∀ ψ ∈ levelSets g, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      LinearMap.ker A ≤ LinearMap.ker g := by
  have e := present_sufficient_linear_on_iff A g ⊤
  have hb : before ((⊤ : Submodule R M) : Set M) = Set.univ := by ext h; simp [before]
  simp only [hb, Set.inter_univ, inf_top_eq] at e
  exact e

end Linear

end B3A13.Change

/-! ## Item 2: operation classes on configurations -/

namespace B3A13.Replacement

variable {R K V : Type}

/-! ### Item 2a: constituent-addressed repairs alone -/

/-- **Nerode state under constituent-addressed repairs (item 2a)**: with nontrivial conditions,
two configurations agree at role level after every repair sequence iff they have equal occupancy
and equal conditions on occupied constituents.  `←` is `shelf_invisible_under_repairs`; `→` is
its converse, so that summary is the coarsest sufficient one. -/
theorem repairs_future_equiv_iff [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V) :
    (∀ w : List (K × V), roleState (runRepairs σ w) = roleState (runRepairs σ' w)) ↔
      σ.occ = σ'.occ ∧ ∀ r, σ.cond (σ.occ r) = σ'.cond (σ.occ r) := by
  constructor
  · intro h
    have h0 : ∀ r, σ.cond (σ.occ r) = σ'.cond (σ'.occ r) := fun r => congrFun (h []) r
    have ho : σ.occ = σ'.occ := by
      funext r
      by_contra hne
      obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
      have h1 := congrFun (h [(σ.occ r, v)]) r
      simp only [runRepairs, List.foldl, roleState, repair, Function.comp_apply,
        Function.update_self] at h1
      rw [Function.update_of_ne (Ne.symm hne), ← h0] at h1
      exact hv h1
    refine ⟨ho, fun r => ?_⟩
    have := h0 r; rw [← ho] at this; exact this
  · rintro ⟨ho, hc⟩ w
    exact shelf_invisible_under_repairs σ σ' ho hc w

/-- Constituent-addressed repairs alone distinguish occupancy. -/
theorem repairs_distinguish_occupancy [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V)
    (h : σ.occ ≠ σ'.occ) :
    ∃ w : List (K × V), roleState (runRepairs σ w) ≠ roleState (runRepairs σ' w) := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h ((repairs_future_equiv_iff σ σ').mp hc).1

/-! ### Item 2b: role-addressed repairs alone -/

/-- Run a sequence of role-addressed repairs. -/
def runRoleRepairs [DecidableEq K] (σ : Config R K V) (w : List (R × V)) : Config R K V :=
  w.foldl (fun s rv => repairRole rv.1 rv.2 s) σ

/-- **Translation for role-addressed repairs**: a role-addressed repair sequence is the
constituent-addressed sequence obtained by reading each role's occupant in the *initial*
configuration (repairs never change occupancy, so the initial occupancy is the whole record). -/
theorem runRoleRepairs_eq_runRepairs [DecidableEq K] (σ : Config R K V) (w : List (R × V)) :
    runRoleRepairs σ w = runRepairs σ (w.map fun rv => (σ.occ rv.1, rv.2)) := by
  induction w generalizing σ with
  | nil => rfl
  | cons rv w ih => exact ih (repairRole rv.1 rv.2 σ)

theorem roleState_repairRole [DecidableEq K] (r : R) (v : V) (σ : Config R K V) (r' : R) :
    roleState (repairRole r v σ) r' = if σ.occ r' = σ.occ r then v else roleState σ r' := by
  simp only [roleState, repairRole, repair, Function.comp_apply, Function.update_apply]

/-- Equal role state and equal co-occupancy pattern suffice under role-addressed repairs
(no hypothesis on `V`). -/
theorem roleRepairs_sufficient [DecidableEq K] (σ σ' : Config R K V)
    (h0 : roleState σ = roleState σ') (hk : ∀ r r', (σ.occ r = σ.occ r' ↔ σ'.occ r = σ'.occ r'))
    (w : List (R × V)) : roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w) := by
  induction w generalizing σ σ' with
  | nil => exact h0
  | cons rv w ih =>
    apply ih (repairRole rv.1 rv.2 σ) (repairRole rv.1 rv.2 σ')
    · funext r'
      rw [roleState_repairRole, roleState_repairRole]
      by_cases he : σ.occ r' = σ.occ rv.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true he),
          ite_eq_left_of_eq_true _ _ (eq_true ((hk r' rv.1).mp he))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false he),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => he ((hk r' rv.1).mpr h))), h0]
    · exact hk

/-- **Nerode state under role-addressed repairs**: with nontrivial conditions, two
configurations agree at role level after every role-addressed repair sequence iff they have the
same role state and the same co-occupancy pattern (which roles share an occupant). -/
theorem roleRepairs_future_equiv_iff [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V) :
    (∀ w : List (R × V), roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w)) ↔
      roleState σ = roleState σ' ∧ ∀ r r', (σ.occ r = σ.occ r' ↔ σ'.occ r = σ'.occ r') := by
  constructor
  · intro h
    have h0 : roleState σ = roleState σ' := h []
    have one : ∀ (σ σ' : Config R K V), roleState σ = roleState σ' →
        (∀ r v, roleState (repairRole r v σ) = roleState (repairRole r v σ')) →
        ∀ r r', σ.occ r = σ.occ r' → σ'.occ r = σ'.occ r' := by
      intro σ σ' h0 h1 r r' he
      by_contra hne
      obtain ⟨v, hv⟩ := exists_ne (roleState σ r')
      have := congrFun (h1 r v) r'
      rw [roleState_repairRole, roleState_repairRole, ite_eq_left_of_eq_true _ _ (eq_true he.symm),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hne)), ← h0] at this
      exact hv this
    have h1 : ∀ r v, roleState (repairRole r v σ) = roleState (repairRole r v σ') :=
      fun r v => h [(r, v)]
    exact ⟨h0, fun r r' => ⟨one σ σ' h0 h1 r r',
      one σ' σ h0.symm (fun r v => (h1 r v).symm) r r'⟩⟩
  · rintro ⟨h0, hk⟩ w
    exact roleRepairs_sufficient σ σ' h0 hk w

/-- **Item 2b**: with exactly one role, role-addressed repairs never distinguish configurations
with equal role state, whatever their occupancy. -/
theorem one_role_roleRepairs_invisible [DecidableEq K] [Subsingleton R] (σ σ' : Config R K V)
    (h0 : roleState σ = roleState σ') (w : List (R × V)) :
    roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w) := by
  refine roleRepairs_sufficient σ σ' h0 (fun r r' => ?_) w
  obtain rfl := Subsingleton.elim r r'
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- With one role, future equivalence under role-addressed repairs is equality of role state. -/
theorem one_role_roleRepairs_iff [DecidableEq K] [Subsingleton R] (σ σ' : Config R K V) :
    (∀ w : List (R × V), roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w)) ↔
      roleState σ = roleState σ' :=
  ⟨fun h => h [], one_role_roleRepairs_invisible σ σ'⟩

/-- The pump: repaired and replaced differ in occupancy, yet no role-addressed repair sequence
ever tells them apart. -/
theorem Pump.roleRepairs_never_distinguish :
    Pump.repaired.occ ≠ Pump.replaced.occ ∧
      ∀ w : List (Unit × Bool),
        roleState (runRoleRepairs Pump.repaired w) = roleState (runRoleRepairs Pump.replaced w) :=
  ⟨Pump.repaired_replaced_occ_ne,
    one_role_roleRepairs_invisible _ _ Pump.role_state_insufficient.1⟩

namespace TwoRoles

/-- Two roles, two constituents, all conditions `false`. -/
abbrev Cfg := Config Bool (Fin 2) Bool

/-- One constituent fills both roles. -/
def shared : Cfg := ⟨fun _ => 0, fun _ => false⟩

/-- Each role has its own constituent. -/
def separate : Cfg := ⟨fun r => if r then 1 else 0, fun _ => false⟩

theorem same_roleState : roleState shared = roleState separate := by
  funext r; cases r <;> rfl

/-- **With two roles, a role-addressed repair exposes shared occupancy.** -/
theorem roleRepair_exposes_sharing :
    roleState (repairRole true true shared) false ≠
      roleState (repairRole true true separate) false := by
  simp [roleState, repairRole, repair, shared, separate]

end TwoRoles

/-! ### Item 2c: role-addressed repair together with installation -/

/-- The alphabet {repairRole, install}. -/
inductive Op (R K V : Type) where
  | role (r : R) (v : V)
  | ins (r : R) (k : K)

/-- The action of an operation. -/
def Op.act [DecidableEq R] [DecidableEq K] : Op R K V → Config R K V → Config R K V
  | .role r v, σ => repairRole r v σ
  | .ins r k, σ => install r k σ

/-- Run a sequence of operations. -/
def runOps [DecidableEq R] [DecidableEq K] (σ : Config R K V) (w : List (Op R K V)) :
    Config R K V :=
  w.foldl (fun s o => o.act s) σ

/-- **Item 2c**: with at least one role and nontrivial conditions, future equivalence under
{repairRole, install} is equality of configurations (as for {repair, install},
`one_step_separates`). -/
theorem roleInstall_future_equiv_iff [DecidableEq R] [DecidableEq K] [Nontrivial V] (r₀ : R)
    (σ σ' : Config R K V) :
    (∀ w : List (Op R K V), roleState (runOps σ w) = roleState (runOps σ' w)) ↔ σ = σ' := by
  constructor
  · intro h
    have hc : σ.cond = σ'.cond := by
      funext k
      have := congrFun (h [Op.ins r₀ k]) r₀
      simpa [runOps, Op.act, roleState, install] using this
    have ho : σ.occ = σ'.occ := by
      funext r
      by_contra hne
      obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
      have := congrFun (h [Op.role r v, Op.ins r₀ (σ.occ r)]) r₀
      simp only [runOps, List.foldl, Op.act, roleState, repairRole, repair, install,
        Function.comp_apply, Function.update_self] at this
      rw [Function.update_of_ne hne, ← hc] at this
      exact hv this
    cases σ; cases σ'; simp_all
  · rintro rfl w; rfl

/-- Role-addressed repair right after installing `k` in that role is constituent repair of `k`. -/
theorem repairRole_install_self [DecidableEq R] [DecidableEq K] (r : R) (k : K) (v : V)
    (σ : Config R K V) : repairRole r v (install r k σ) = install r k (repair k v σ) := by
  simp only [repairRole, install, Function.update_self]
  rfl

end B3A13.Replacement

/-! ## Item 3: views on a non-product admissible class -/

namespace B3A13.Views

/-- The two coordinate (singleton-window) views on two Boolean constituents. -/
def coord (i : Fin 2) (g : Fin 2 → Bool) : Bool := g i

/-- Two-window gluing for the coordinate views, in `Realized` form: every pair of locally
attainable attributions that agree on the (empty) overlap, i.e. are both empty or both nonempty,
is the profile of some admissible attribution. -/
def CoordGlue (S : Set (Fin 2 → Bool)) : Prop :=
  ∀ e : ∀ _ : Fin 2, Set Bool, (∀ i, e i ⊆ coord i '' S) →
    ((e 0).Nonempty ↔ (e 1).Nonempty) → ∃ G, Realized S coord e G

/-- **Gluing is the weak-pullback (matching-pair) condition** for the coordinate views
(`glue_two_iff` specialised to an empty overlap, proved on the module's `Realized`). -/
theorem coordGlue_iff (S : Set (Fin 2 → Bool)) :
    CoordGlue S ↔ ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z 0 = x 0 ∧ z 1 = y 1 := by
  constructor
  · intro h x hx y hy
    have hr := h ![{x 0}, {y 1}]
      (fun i => by
        fin_cases i
        · rintro b rfl; exact ⟨x, hx, rfl⟩
        · rintro b rfl; exact ⟨y, hy, rfl⟩)
      ⟨fun _ => ⟨y 1, rfl⟩, fun _ => ⟨x 0, rfl⟩⟩
    rw [realizable_iff_canon] at hr
    have hm : x 0 ∈ profile coord (canon S coord ![{x 0}, {y 1}]) 0 := by
      rw [hr.2]; rfl
    obtain ⟨z, ⟨hzS, hz⟩, hz0⟩ := hm
    exact ⟨z, hzS, hz0, hz 1⟩
  · intro h e he hne
    refine ⟨canon S coord e, fun w hw => hw.1, ?_⟩
    funext i
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩; exact hw.2 i
    · intro l hl
      fin_cases i
      · obtain ⟨x, hx, rfl⟩ := he 0 hl
        obtain ⟨m, hm⟩ := hne.mp ⟨_, hl⟩
        obtain ⟨y, hy, rfl⟩ := he 1 hm
        obtain ⟨z, hz, hz0, hz1⟩ := h x hx y hy
        refine ⟨z, ⟨hz, ?_⟩, hz0⟩
        intro j; fin_cases j
        · show z 0 ∈ e 0; rw [hz0]; exact hl
        · show z 1 ∈ e 1; rw [hz1]; exact hm
      · obtain ⟨y, hy, rfl⟩ := he 1 hl
        obtain ⟨m, hm⟩ := hne.mpr ⟨_, hl⟩
        obtain ⟨x, hx, rfl⟩ := he 0 hm
        obtain ⟨z, hz, hz0, hz1⟩ := h x hx y hy
        refine ⟨z, ⟨hz, ?_⟩, hz1⟩
        intro j; fin_cases j
        · show z 0 ∈ e 0; rw [hz0]; exact hm
        · show z 1 ∈ e 1; rw [hz1]; exact hl

/-! ### The non-product class `S = {00, 01, 10}` -/

namespace NonProduct

/-- Two Boolean constituents, not both `true`. -/
def S : Set (Fin 2 → Bool) := {g | ¬ (g 0 = true ∧ g 1 = true)}

/-- Neither coordinate view isolates `00` in `S`. -/
theorem not_isolates_zero : ¬ Isolates S coord (fun _ => false) := by
  rintro ⟨i, hi⟩
  fin_cases i
  · have := congrFun (hi ![false, true] (by simp [S]) rfl) 1
    simp at this
  · have := congrFun (hi ![true, false] (by simp [S]) rfl) 0
    simp at this

/-- **The two coordinate views do not separate `S`.** -/
theorem not_separates : ¬ Separates S coord := by
  rw [separates_iff_isolating]
  intro h
  exact not_isolates_zero (h _ (by simp [S]))

/-- **No family of proper windows separates `S`** (every proper restriction, at once). -/
theorem proper_windows_not_separate :
    ¬ Separates S (fun (U : {U : Set (Fin 2) // U ≠ Set.univ}) (g : Fin 2 → Bool) =>
      Flat.res (V := fun _ => Bool) U.1 g) := by
  rw [separates_iff_isolating]
  intro h
  obtain ⟨⟨U, hU⟩, hiso⟩ := h (fun _ => false) (by simp [S])
  obtain ⟨p, hp⟩ : ∃ p, p ∉ U := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hU (Set.eq_univ_of_forall hc)
  have hS : Function.update (fun _ : Fin 2 => false) p true ∈ S := by
    fin_cases p <;> simp [S]
  have hres : Flat.res (V := fun _ => Bool) U (Function.update (fun _ : Fin 2 => false) p true) =
      Flat.res (V := fun _ => Bool) U (fun _ => false) := by
    funext q
    simp only [Flat.res]
    rw [Function.update_of_ne]
    rintro rfl; exact hp q.2
  have := congrFun (hiso _ hS hres) p
  simp at this

/-- The local attributions "constituent 0 is `true`" and "constituent 1 is `true`". -/
def e : ∀ _ : Fin 2, Set Bool := fun _ => {true}

/-- Each is attained in `S` (by `10` and by `01`), and they agree on the empty overlap. -/
theorem e_attainable : ∀ i, e i ⊆ coord i '' S := by
  intro i; fin_cases i
  · rintro b rfl; exact ⟨![true, false], by simp [S], rfl⟩
  · rintro b rfl; exact ⟨![false, true], by simp [S], rfl⟩

/-- **They do not glue**: their only joint candidate would be `11 ∉ S`. -/
theorem no_glue : ¬ ∃ G, Realized S coord e G := by
  rw [realizable_iff_canon]
  rintro ⟨-, hp⟩
  have hm : true ∈ profile coord (canon S coord e) 0 := by
    rw [hp]; exact Set.mem_singleton _
  obtain ⟨g, ⟨hgS, hge⟩, -⟩ := hm
  exact hgS ⟨hge 0, hge 1⟩

/-- The weak-pullback condition fails at the pair `10`, `01`. -/
theorem not_weak_pullback : ¬ ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z 0 = x 0 ∧ z 1 = y 1 := by
  intro h
  obtain ⟨z, hz, h0, h1⟩ := h ![true, false] (by simp [S]) ![false, true] (by simp [S])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact hz ⟨h0, h1⟩

theorem not_coordGlue : ¬ CoordGlue S := by
  rw [coordGlue_iff]; exact not_weak_pullback

end NonProduct

/-! ### The free product and the coupled law, for comparison -/

namespace Free

theorem not_separates : ¬ Separates Set.univ coord := by
  rw [separates_iff_isolating]
  rintro h
  obtain ⟨i, hi⟩ := h (fun _ => false) trivial
  fin_cases i
  · have := congrFun (hi ![false, true] trivial rfl) 1
    simp at this
  · have := congrFun (hi ![true, false] trivial rfl) 0
    simp at this

theorem coordGlue : CoordGlue Set.univ := by
  rw [coordGlue_iff]
  intro x _ y _
  exact ⟨![x 0, y 1], trivial, rfl, rfl⟩

end Free

namespace Coupled

/-- Under the coupled law the two coordinate views separate (window `0` alone isolates). -/
theorem coords_separate : Separates S coord := by
  rw [separates_iff_isolating]
  intro g hg
  refine ⟨0, fun g' hg' he => ?_⟩
  funext i
  fin_cases i
  · exact he
  · simp only [S, Set.mem_ofPred_eq] at hg hg'
    show g' 1 = g 1
    rw [← hg, ← hg']; exact he

theorem not_coordGlue : ¬ CoordGlue S := by
  rw [coordGlue_iff]
  intro h
  obtain ⟨z, hz, h0, h1⟩ := h (fun _ => true) rfl (fun _ => false) rfl
  simp only [S, Set.mem_ofPred_eq] at hz
  rw [hz, h1] at h0
  exact Bool.false_ne_true h0

end Coupled

namespace Pinned

/-- Constituent 0 is fixed `false`: `S = {00, 01}`. -/
def S : Set (Fin 2 → Bool) := {g | g 0 = false}

theorem coords_separate : Separates S coord := by
  rw [separates_iff_isolating]
  intro g hg
  refine ⟨1, fun g' hg' he => ?_⟩
  funext i
  fin_cases i
  · simp only [S, Set.mem_ofPred_eq] at hg hg'
    show g' 0 = g 0
    rw [hg, hg']
  · exact he

theorem coordGlue : CoordGlue S := by
  rw [coordGlue_iff]
  intro x hx y hy
  refine ⟨y, hy, ?_, rfl⟩
  simp only [S, Set.mem_ofPred_eq] at hx hy
  rw [hx, hy]

end Pinned

/-- **Separation and gluing have different boundaries once the admissible class is not a full
product** (v2e6h3kd's hand check, item 3).  For the two coordinate views:
free product — no separation, gluing;
`{00, 01, 10}` — no separation, no gluing;
coupled law `g 0 = g 1` — separation, no gluing;
`{00, 01}` — separation and gluing. -/
theorem coord_boundaries :
    (¬ Separates Set.univ coord ∧ CoordGlue Set.univ) ∧
      (¬ Separates NonProduct.S coord ∧ ¬ CoordGlue NonProduct.S) ∧
      (Separates Coupled.S coord ∧ ¬ CoordGlue Coupled.S) ∧
      (Separates Pinned.S coord ∧ CoordGlue Pinned.S) :=
  ⟨⟨Free.not_separates, Free.coordGlue⟩, ⟨NonProduct.not_separates, NonProduct.not_coordGlue⟩,
    ⟨Coupled.coords_separate, Coupled.not_coordGlue⟩, ⟨Pinned.coords_separate, Pinned.coordGlue⟩⟩

end B3A13.Views

#print axioms B3A13.Change.present_sufficient_on_grounds_iff
#print axioms B3A13.Change.present_sufficient_grounds_iff
#print axioms B3A13.Change.present_sufficient_on_iff_of_grounds
#print axioms B3A13.Change.present_sufficient_iff_of_grounds
#print axioms B3A13.Change.Table.present_sufficient_magazine
#print axioms B3A13.Change.present_sufficient_linear_on_iff
#print axioms B3A13.Change.present_sufficient_linear_iff
#print axioms B3A13.Replacement.repairs_future_equiv_iff
#print axioms B3A13.Replacement.roleRepairs_future_equiv_iff
#print axioms B3A13.Replacement.one_role_roleRepairs_iff
#print axioms B3A13.Replacement.Pump.roleRepairs_never_distinguish
#print axioms B3A13.Replacement.TwoRoles.roleRepair_exposes_sharing
#print axioms B3A13.Replacement.roleInstall_future_equiv_iff
#print axioms B3A13.Replacement.runRoleRepairs_eq_runRepairs
#print axioms B3A13.Views.coordGlue_iff
#print axioms B3A13.Views.NonProduct.proper_windows_not_separate
#print axioms B3A13.Views.NonProduct.no_glue
#print axioms B3A13.Views.coord_boundaries
