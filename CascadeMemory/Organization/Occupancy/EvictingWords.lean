import CascadeMemory.Inquiry.Revision.Acts
import CascadeMemory.Organization.Occupancy.Replacement
import CascadeMemory.Organization.Occupancy.TargetTraces

/-!
# Words of repairs and installations under evicting occupancy

Under evicting occupancy (`Replacement.Evicting.ECfg`) an installation empties the other role its constituent filled.

* A role holds `k` after a word of installations iff the last of them at that role is of `k` and `k` goes elsewhere
  in no later one, or it held `k` at the start and no installation is at the role or of `k` (`runInstalls_occ_iff`).  So
  the last installation at a role does not say what the role holds, as it does under total occupancy
  (`Replacement.runRI_occ`).
* Role repairs at distinct roles commute (`repairRole_comm`), which fails under total occupancy for two values and a
  shared constituent.  An installation at one role and a role repair at another need not (`install_repairRole_ne`).
* The targets of a known word depend on the occupancies of the roles it repairs before installing them, less the
  occupants it has by then installed elsewhere (`targetTrace_eq_iff`).
* Role-level records for constituent repairs and for installations compose (`fut_reps_inss_iff`).  Those for role
  repairs and for installations compose iff there are two roles, when there are a role, two constituents and two
  conditions (`fut_roles_inss_iff`).  With a role and two conditions, installations with either kind of repair
  demand the whole configuration (`fut_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Replacement.Evicting

open TargetTraces (Letter S)
open TargetTraces.Letter
open Cascade.Inquiry.Revision
open Withdrawal.Ledgers.EntryLedger (Fut le_fut fut_act fut_equivalence fut_mono)

variable {R K V : Type} [DecidableEq R] [DecidableEq K]

theorem runInstalls_occ_iff (σ : ECfg R K V) (w : List (R × K)) (r : R) (k : K) :
    (runInstalls σ w).occ r = some k ↔
      (∃ p q, w = p ++ (r, k) :: q ∧ ∀ x ∈ q, x.1 ≠ r ∧ x.2 ≠ k) ∨
        σ.occ r = some k ∧ ∀ x ∈ w, x.1 ≠ r ∧ x.2 ≠ k := by
  induction w generalizing σ with
  | nil => simp [runInstalls]
  | cons a w ih =>
    have h1 : (install a.1 a.2 σ).occ r = some k ↔
        a = (r, k) ∨ a.1 ≠ r ∧ a.2 ≠ k ∧ σ.occ r = some k := by
      clear ih
      obtain ⟨s, j⟩ := a
      simp only [install, evictOcc, Prod.mk.injEq]
      split_ifs <;> grind
    have h2 : (∃ p q, a :: w = p ++ (r, k) :: q ∧ ∀ x ∈ q, x.1 ≠ r ∧ x.2 ≠ k) ↔
        (a = (r, k) ∧ ∀ x ∈ w, x.1 ≠ r ∧ x.2 ≠ k) ∨
          ∃ p q, w = p ++ (r, k) :: q ∧ ∀ x ∈ q, x.1 ≠ r ∧ x.2 ≠ k := by
      clear ih
      constructor
      · rintro ⟨_ | ⟨b, p⟩, q, e, h⟩ <;> obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exacts [.inl ⟨rfl, h⟩, .inr ⟨p, q, rfl, h⟩]
      · rintro (⟨rfl, h⟩ | ⟨p, q, rfl, h⟩)
        exacts [⟨[], w, rfl, h⟩, ⟨a :: p, q, rfl, h⟩]
    refine (ih (install a.1 a.2 σ)).trans ?_
    rw [h1, h2, List.forall_mem_cons]
    clear ih h1 h2
    grind

omit [DecidableEq R] in
theorem repairRole_comm {r r' : R} (h : r ≠ r') (v v' : V) (σ : ECfg R K V) :
    repairRole r v (repairRole r' v' σ) = repairRole r' v' (repairRole r v σ) := by
  rcases e : σ.occ r with _ | k <;> rcases e' : σ.occ r' with _ | k' <;>
    simp only [repairRole, repair, e, e']
  have : k ≠ k' := fun hk => h (σ.inj r r' k e (hk ▸ e'))
  exact ext' rfl (Function.update_comm this.symm _ _ _)

theorem install_repairRole_ne {σ : ECfg R K V} {r r' : R} {k : K} {v : V} (h : r ≠ r')
    (hk : σ.occ r' = some k) (hv : v ≠ σ.cond k) :
    install r k (repairRole r' v σ) ≠ repairRole r' v (install r k σ) := fun e =>
  hv (by simpa [install, repairRole, repair, evictOcc, h.symm, hk] using congrFun (congrArg ECfg.cond e) k)

/-- The action of a letter. -/
def act (σ : ECfg R K V) : Letter R K V → ECfg R K V
  | rep k v => repair k v σ
  | ins r k => install r k σ
  | role r v => repairRole r v σ

/-- The constituent each letter of a word acts on as the word runs from `σ`: `none` for an installation and for the
repair of an empty role. -/
def targetTrace : List (Letter R K V) → ECfg R K V → List (Option K)
  | [], _ => []
  | rep k v :: w, σ => some k :: targetTrace w (act σ (rep k v))
  | ins r k :: w, σ => none :: targetTrace w (act σ (ins r k))
  | role r v :: w, σ => σ.occ r :: targetTrace w (act σ (role r v))

/-- For a role `r ∈ S w` that starts with `x`, what the first role repair of `r` in `w` finds there: `x`, or nothing if
`w` has by then installed that constituent, necessarily at another role. -/
def found : List (Letter R K V) → R → Option K → Option K
  | [], _, x => x
  | rep _ _ :: w, r, x => found w r x
  | ins _ k :: w, r, x => found w r (if x = some k then none else x)
  | role s _ :: w, r, x => if s = r then x else found w r x

theorem targetTrace_eq_iff (w : List (Letter R K V)) (σ σ' : ECfg R K V) :
    targetTrace w σ = targetTrace w σ' ↔ ∀ r ∈ S w, found w r (σ.occ r) = found w r (σ'.occ r) := by
  induction w generalizing σ σ' with
  | nil => simp [targetTrace, S]
  | cons a w ih =>
    rcases a with ⟨k, v⟩ | ⟨s, k⟩ | ⟨s, v⟩
    · simp [targetTrace, S, found, ih, act, repair]
    · simp only [targetTrace, List.cons.injEq, true_and, ih, S, Set.mem_sdiff, Set.mem_singleton_iff, found]
      refine forall_congr' fun r => ?_
      by_cases h : r = s <;> simp [act, install, evictOcc, h]
    · have occ (τ : ECfg R K V) : (act τ (role s v)).occ = τ.occ := by
        simp only [act, repairRole]; split <;> rfl
      simp only [targetTrace, List.cons.injEq, ih, S, Set.mem_insert_iff, found, occ]
      grind

/-- The constituent repairs, the installations and the role repairs, as classes of letters. -/
def reps : Set (Letter R K V) := {a | ∃ k v, a = rep k v}
@[inherit_doc reps] def inss : Set (Letter R K V) := {a | ∃ r k, a = ins r k}
@[inherit_doc reps] def roles : Set (Letter R K V) := {a | ∃ r v, a = role r v}

theorem eq_of_roleState [Nonempty R] [Nontrivial V] {σ σ' : ECfg R K V} (h : roleState σ = roleState σ')
    (hi : ∀ r k, roleState (install r k σ) = roleState (install r k σ'))
    (hr : (∀ k v, roleState (repair k v σ) = roleState (repair k v σ')) ∨
      ∀ r k v, roleState (install r k (repairRole r v σ)) = roleState (install r k (repairRole r v σ'))) :
    σ = σ' := by
  have hc : σ.cond = σ'.cond := funext fun k => by
    obtain ⟨r⟩ := ‹Nonempty R›
    simpa [roleState, install, evictOcc] using congrFun (hi r k) r
  refine ext' (funext fun r => ?_) hc
  have h0 := congrFun h r
  rcases e : σ.occ r with _ | k <;> rcases e' : σ'.occ r with _ | k' <;> simp only [roleState, e, e'] at h0
  · rfl
  · cases h0
  · cases h0
  · by_contra hk
    have hk : k' ≠ k := fun h => hk (h ▸ rfl)
    obtain ⟨v, hv⟩ := exists_ne (σ.cond k)
    rcases hr with hr | hr
    · have := congrFun (hr k v) r
      simp_all [roleState, repair]
    · have := congrFun (hr r k v) r
      simp_all [roleState, install, evictOcc, repairRole, repair]

theorem fut_eq_iff [Nonempty R] [Nontrivial V] {Ω : Set (Letter R K V)} (hi : inss ⊆ Ω)
    (hr : reps ⊆ Ω ∨ roles ⊆ Ω) (σ σ' : ECfg R K V) : Fut act roleState Ω σ σ' ↔ σ = σ' := by
  refine ⟨fun h => eq_of_roleState (fut_obs h) (fun r k => fut_obs (fut_act h (hi ⟨r, k, rfl⟩))) ?_,
    fun h => h ▸ (fut_equivalence Ω).refl σ⟩
  exact hr.imp (fun hr k v => fut_obs (fut_act h (hr ⟨k, v, rfl⟩))) fun hr r k v =>
    fut_obs (fut_act (fut_act h (hr ⟨r, v, rfl⟩)) (hi ⟨r, k, rfl⟩))

theorem fut_reps_inss_iff (σ σ' : ECfg R K V) :
    Fut act roleState (reps ∪ inss) σ σ' ↔ Fut act roleState reps σ σ' ∧ Fut act roleState inss σ σ' := by
  refine ⟨fun h => ⟨fut_mono Set.subset_union_left h, fut_mono Set.subset_union_right h⟩, fun ⟨h, h'⟩ => ?_⟩
  rcases isEmpty_or_nonempty R with _ | _
  · exact fun _ _ => funext isEmptyElim
  rcases subsingleton_or_nontrivial V with _ | _
  · refine le_fut (Fut act roleState inss) (fun _ _ => fut_obs) ?_ h'
    rintro τ τ' _ (⟨k, v, rfl⟩ | ho) hτ
    · have (τ : ECfg R K V) : act τ (rep k v) = τ := ext' rfl (Subsingleton.elim _ _)
      rwa [this, this]
    · exact fut_act hτ ho
  · exact eq_of_roleState (fut_obs h) (fun r k => fut_obs (fut_act h' ⟨r, k, rfl⟩))
      (.inl fun k v => fut_obs (fut_act h ⟨k, v, rfl⟩)) ▸ (fut_equivalence _).refl σ

theorem fut_roles_inss_iff [Nonempty R] [Nontrivial K] [Nontrivial V] :
    (∀ σ σ' : ECfg R K V, Fut act roleState (roles ∪ inss) σ σ' ↔
      Fut act roleState roles σ σ' ∧ Fut act roleState inss σ σ') ↔ Nontrivial R := by
  refine ⟨fun h => ?_, fun _ σ σ' => ⟨fun h => ⟨fut_mono Set.subset_union_left h, fut_mono Set.subset_union_right h⟩,
    fun ⟨_, h⟩ => ?_⟩⟩
  · by_contra hR
    have := not_nontrivial_iff_subsingleton.1 hR
    obtain ⟨k, k', hk⟩ := exists_pair_ne K
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨r⟩ := ‹Nonempty R›
    let c (k : K) : ECfg R K V := ⟨fun _ => some k, fun _ => v, fun r r' _ _ _ => Subsingleton.elim r r'⟩
    have hc : roleState (c k) = roleState (c k') := rfl
    have := (fut_eq_iff Set.subset_union_right (.inr Set.subset_union_left) _ _).1 ((h (c k) (c k')).2 ⟨?_, ?_⟩)
    · exact hk (Option.some_inj.1 (congrFun (congrArg ECfg.occ this) r))
    · refine le_fut (fun σ σ' => roleState σ = roleState σ') (fun _ _ => id) ?_ hc
      rintro τ τ' _ ⟨r, v, rfl⟩ hτ
      simp only [act, roleState_repairRole, hτ]
    · refine le_fut (fun σ σ' => σ.cond = σ'.cond ∧ roleState σ = roleState σ') (fun _ _ => And.right) ?_
        ⟨rfl, hc⟩
      rintro τ τ' _ ⟨r, k, rfl⟩ hτ
      exact ⟨hτ.1, one_role_install_preserves τ τ' hτ.1 r k⟩
  · refine (installs_future_equiv_iff σ σ').1 (fun w => ?_) ▸ (fut_equivalence _).refl σ
    have run (τ : ECfg R K V) : runInstalls τ w =
        Withdrawal.Ledgers.EntryLedger.runOps act τ (w.map fun x => ins x.1 x.2) := by
      induction w generalizing τ with
      | nil => rfl
      | cons a w ih => exact ih _
    rw [run, run]
    refine h _ fun _ hx => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, _, rfl⟩

end Cascade.Organization.Occupancy.Replacement.Evicting
