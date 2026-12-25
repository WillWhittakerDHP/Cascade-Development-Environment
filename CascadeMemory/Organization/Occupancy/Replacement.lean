import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
import CascadeMemory.Organization.Occupancy.Replacement.FutureEquivalence

open Cascade.Organization.Occupancy.Replacement (Config install repair repairRole roleState)

/-!
# Installation futures, evicting occupancy, and the operation monoids

The configurations and operations `Config`, `roleState`, `repair`, `install`, `repairRole` are those of
`Organization/Occupancy/Replacement/RepairVersusReplacement.lean`; `runInstalls`, `RIOp`, `RIOp.act` and
`runRI` are in `Organization/Occupancy/Replacement/FutureEquivalence.lean`.

**Future equivalence** for an alphabet: agreement of `roleState` after every word.

**Word convention.**  A word `[a₁, …, aₙ]` acts left to right (`List.foldl`): first `a₁`, last
`aₙ`.  As functions, the sequence "`f` then `g`" is `g ∘ f`.

1. Total occupancy, installations alone, with a role: two configurations are future-equivalent iff they
   have the same conditions and the same role state, so occupancy beyond what the role state shows is
   forgotten (`installs_future_equiv_iff`).
2. Evicting partial occupancy (`Evicting.ECfg`):
   (a) with two roles, future equivalence under installations is equality (`Evicting.installs_future_equiv_iff`),
       also when a constituent may start at several roles (`Evicting.evictOcc_future_equiv_iff`);
   (b) with one role it is equality of conditions and of role state
       (`Evicting.one_role_installs_future_equiv_iff`), which is not equality
       (`OneRole.not_equal_but_equiv`);
   (c) under role-addressed repairs it is equality of role state, with no hypothesis on `V`
       (`Evicting.roleRepairs_future_equiv_iff`).
3. Monoid identities (total occupancy): `repairRole_absorb`, `repairRole_last_write`; two role repairs commute
   at a configuration iff they write the same value or address roles with different occupants
   (`repairRole_comm_iff`); normal form `runRI_eq_lastWrite`, `runRI_action_eq_iff`,
   homomorphism laws `lastRep_append`, `lastIns_append`.
4. Contrast: when two constituents have the same condition, installations forget which of them is in
   which of two roles under total occupancy, and separate the two orders under eviction
   (`Contrast.total_forgets_evicting_reveals`, with both conditions `false`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type}

theorem Config.ext' {σ σ' : Config R K V} (ho : σ.occ = σ'.occ) (hc : σ.cond = σ'.cond) :
    σ = σ' := by
  cases σ; cases σ'; simp only at ho hc; subst ho; subst hc; rfl

/-! ## Monoid identities under total occupancy

As functions `Config → Config`; "`f` then `g`" is `g ∘ f`. -/

theorem repairRole_absorb [DecidableEq K] (r r' : R) (v v' : V) :
    (repairRole r' v' ∘ repairRole r v ∘ repairRole r' v' : Config R K V → Config R K V) =
      repairRole r' v' ∘ repairRole r v := by
  funext σ
  refine Config.ext' rfl (funext fun k => ?_)
  simp only [Function.comp_apply, repairRole, repair, Function.update_apply]
  split_ifs <;> simp_all

theorem repairRole_last_write [DecidableEq K] (r : R) (v v' : V) :
    (repairRole r v' ∘ repairRole r v : Config R K V → Config R K V) = repairRole r v' := by
  funext σ
  refine Config.ext' rfl (funext fun k => ?_)
  simp only [Function.comp_apply, repairRole, repair, Function.update_apply]
  split_ifs <;> simp_all

theorem repairRole_comm_iff [DecidableEq K] (σ : Config R K V) (r r' : R) (v v' : V) :
    repairRole r v (repairRole r' v' σ) = repairRole r' v' (repairRole r v σ) ↔
      (σ.occ r = σ.occ r' → v = v') := by
  constructor
  · intro h e
    simpa [repairRole, repair, e] using congrFun (congrArg Config.cond h) (σ.occ r)
  · intro h
    refine Config.ext' rfl (funext fun k => ?_)
    simp only [repairRole, repair, Function.update_apply]
    split_ifs <;> simp_all

/-! ### Normal form for the constituent-addressed monoid {repair, install} -/

/-- The condition written at `k` by one letter, if any. -/
def headRep [DecidableEq K] (k : K) : RIOp R K V → Option V
  | .rep k' v => if k = k' then some v else none
  | .ins _ _ => none

/-- The last repair at `k` in a word, if any. -/
def lastRep [DecidableEq K] (k : K) : List (RIOp R K V) → Option V
  | [] => none
  | o :: w => (lastRep k w).or (headRep k o)

/-- The constituent installed at `r` by one letter, if any. -/
def headIns [DecidableEq R] (r : R) : RIOp R K V → Option K
  | .rep _ _ => none
  | .ins r' k => if r = r' then some k else none

/-- The last installation at `r` in a word, if any. -/
def lastIns [DecidableEq R] (r : R) : List (RIOp R K V) → Option K
  | [] => none
  | o :: w => (lastIns r w).or (headIns r o)

theorem runRI_cons [DecidableEq R] [DecidableEq K] (σ : Config R K V) (o : RIOp R K V)
    (w : List (RIOp R K V)) : runRI σ (o :: w) = runRI (o.act σ) w := rfl

theorem runRI_cond [DecidableEq R] [DecidableEq K] (σ : Config R K V) (w : List (RIOp R K V))
    (k : K) : (runRI σ w).cond k = (lastRep k w).getD (σ.cond k) := by
  induction w generalizing σ with
  | nil => rfl
  | cons o w ih =>
    rw [runRI_cons, ih]
    simp only [lastRep]
    cases lastRep k w with
    | some a => rfl
    | none =>
      cases o with
      | rep k' v =>
        simp only [Option.none_or, RIOp.act, repair, headRep, Function.update_apply]
        split_ifs <;> rfl
      | ins r k' => rfl

theorem runRI_occ [DecidableEq R] [DecidableEq K] (σ : Config R K V) (w : List (RIOp R K V))
    (r : R) : (runRI σ w).occ r = (lastIns r w).getD (σ.occ r) := by
  induction w generalizing σ with
  | nil => rfl
  | cons o w ih =>
    rw [runRI_cons, ih]
    simp only [lastIns]
    cases lastIns r w with
    | some a => rfl
    | none =>
      cases o with
      | rep k' v => rfl
      | ins r' k =>
        simp only [Option.none_or, RIOp.act, install, headIns, Function.update_apply]
        split_ifs <;> rfl

theorem runRI_eq_lastWrite [DecidableEq R] [DecidableEq K] (σ : Config R K V)
    (w : List (RIOp R K V)) :
    runRI σ w = ⟨fun r => (lastIns r w).getD (σ.occ r), fun k => (lastRep k w).getD (σ.cond k)⟩ :=
  Config.ext' (funext (runRI_occ σ w)) (funext (runRI_cond σ w))

theorem option_eq_of_getD_eq {α : Type} [Nontrivial α] {o o' : Option α}
    (h : ∀ x, o.getD x = o'.getD x) : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some b =>
      obtain ⟨x, hx⟩ := exists_ne b
      exact absurd (h x) (by simpa using hx)
  | some a =>
    cases o' with
    | none =>
      obtain ⟨x, hx⟩ := exists_ne a
      exact absurd (h x) (by simpa using hx.symm)
    | some b => simpa using h a

theorem runRI_action_eq_iff [DecidableEq R] [DecidableEq K] [Nontrivial K] [Nontrivial V]
    (w w' : List (RIOp R K V)) :
    ((fun σ : Config R K V => runRI σ w) = fun σ => runRI σ w') ↔
      (∀ k, lastRep k w = lastRep k w') ∧ (∀ r, lastIns r w = lastIns r w') := by
  constructor
  · intro h
    obtain ⟨k₀⟩ := (inferInstance : Nonempty K)
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    refine ⟨fun k => option_eq_of_getD_eq fun x => ?_, fun r => option_eq_of_getD_eq fun y => ?_⟩
    · have := congrArg (fun τ : Config R K V => τ.cond k)
        (congrFun h ⟨fun _ => k₀, fun _ => x⟩)
      simpa only [runRI_cond] using this
    · have := congrArg (fun τ : Config R K V => τ.occ r)
        (congrFun h ⟨fun _ => y, fun _ => v₀⟩)
      simpa only [runRI_occ] using this
  · rintro ⟨hk, hr⟩
    funext σ
    rw [runRI_eq_lastWrite, runRI_eq_lastWrite]
    simp only [hk, hr]

theorem lastRep_append [DecidableEq K] (k : K) (w w' : List (RIOp R K V)) :
    lastRep k (w ++ w') = (lastRep k w').or (lastRep k w) := by
  induction w with
  | nil => simp [lastRep]
  | cons o w ih => simp only [List.cons_append, lastRep, ih, Option.or_assoc]

theorem lastIns_append [DecidableEq R] (r : R) (w w' : List (RIOp R K V)) :
    lastIns r (w ++ w') = (lastIns r w').or (lastIns r w) := by
  induction w with
  | nil => simp [lastIns]
  | cons o w ih => simp only [List.cons_append, lastIns, ih, Option.or_assoc]

/-! ## Evicting partial occupancy

A role may be empty (`occ r = none`); a constituent fills at most one role (`inj`); installing `k` at `r`
sets `occ r := some k` and empties every other role that held `k`.  The role state of an empty role is
`none`.  Role-addressed repair of an empty role does nothing.
`SharedPlaces.Placement` allows several constituents at one place. -/

namespace Evicting

/-- Partial, injective occupancy and constituent conditions. -/
structure ECfg (R K V : Type) where
  occ : R → Option K
  cond : K → V
  inj : ∀ (r r' : R) (k : K), occ r = some k → occ r' = some k → r = r'

/-- Role-level state; `none` for an empty role. -/
def roleState (σ : ECfg R K V) (r : R) : Option V := (σ.occ r).map σ.cond

/-- Occupancy after putting `k` into `r`, evicting `k` from any other role. -/
def evictOcc [DecidableEq R] [DecidableEq K] (occ : R → Option K) (r : R) (k : K) :
    R → Option K :=
  fun r' => if r' = r then some k else if occ r' = some k then none else occ r'

theorem evictOcc_inj [DecidableEq R] [DecidableEq K] (occ : R → Option K)
    (hinj : ∀ (r r' : R) (k : K), occ r = some k → occ r' = some k → r = r') (r : R) (k : K) :
    ∀ (r₁ r₂ : R) (k₀ : K), evictOcc occ r k r₁ = some k₀ → evictOcc occ r k r₂ = some k₀ →
      r₁ = r₂ := by
  intro r₁ r₂ k₀ h₁ h₂
  simp only [evictOcc] at h₁ h₂
  -- the four cases in which neither side was evicted (eviction cases close as `none ≠ some _`)
  split_ifs at h₁ h₂ with e₁ a e₂ b c d
  · rw [e₁, a]
  · rw [← h₁] at h₂; exact absurd h₂ e₂
  · rw [← h₂] at h₁; exact absurd h₁ b
  · exact hinj r₁ r₂ k₀ h₁ h₂

/-- Put `k` into `r`, emptying any other role `k` held. -/
def install [DecidableEq R] [DecidableEq K] (r : R) (k : K) (σ : ECfg R K V) : ECfg R K V where
  occ := evictOcc σ.occ r k
  cond := σ.cond
  inj := evictOcc_inj σ.occ σ.inj r k

/-- Change the condition of constituent `k`. -/
def repair [DecidableEq K] (k : K) (v : V) (σ : ECfg R K V) : ECfg R K V :=
  ⟨σ.occ, Function.update σ.cond k v, σ.inj⟩

/-- Repair whatever fills `r`; nothing if `r` is empty. -/
def repairRole [DecidableEq K] (r : R) (v : V) (σ : ECfg R K V) : ECfg R K V :=
  match σ.occ r with
  | none => σ
  | some k => Evicting.repair k v σ

def runInstalls [DecidableEq R] [DecidableEq K] (σ : ECfg R K V) (w : List (R × K)) :
    ECfg R K V :=
  w.foldl (fun s rk => Evicting.install rk.1 rk.2 s) σ

def runRoleRepairs [DecidableEq K] (σ : ECfg R K V) (w : List (R × V)) : ECfg R K V :=
  w.foldl (fun s rv => Evicting.repairRole rv.1 rv.2 s) σ

theorem ext' {σ σ' : ECfg R K V} (ho : σ.occ = σ'.occ) (hc : σ.cond = σ'.cond) : σ = σ' := by
  cases σ; cases σ'; simp only at ho hc; subst ho; subst hc; rfl

theorem runInstalls_cond [DecidableEq R] [DecidableEq K] (σ : ECfg R K V) (w : List (R × K)) :
    (runInstalls σ w).cond = σ.cond := by
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih => exact ih _

theorem runInstalls_occ [DecidableEq R] [DecidableEq K] (σ : ECfg R K V) (w : List (R × K)) :
    (runInstalls σ w).occ = w.foldl (fun o x => evictOcc o x.1 x.2) σ.occ := by
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih => exact ih (install a.1 a.2 σ)

theorem evictOcc_future_equiv_iff [DecidableEq R] [DecidableEq K] [Nontrivial R] (occ occ' : R → Option K)
    (cond cond' : K → V) :
    (∀ (w : List (R × K)) (r : R), (w.foldl (fun o x => evictOcc o x.1 x.2) occ r).map cond =
      (w.foldl (fun o x => evictOcc o x.1 x.2) occ' r).map cond') ↔ occ = occ' ∧ cond = cond' := by
  refine ⟨fun h => ⟨funext fun r => ?_, funext fun k => ?_⟩, by rintro ⟨rfl, rfl⟩ _ _; rfl⟩
  · obtain ⟨s, hs⟩ := exists_ne r
    have h0 := h [] r
    have h1 (k) := h [(s, k)] r
    simp only [List.foldl, evictOcc, hs.symm, if_false] at h0 h1
    rcases e : occ r with _ | k <;> rcases e' : occ' r with _ | k' <;> simp only [e, e'] at h0 h1
    · rfl
    · cases h0
    · cases h0
    · by_contra hk
      simpa [show k' ≠ k from fun h => hk (h ▸ rfl)] using h1 k
  · obtain ⟨r⟩ := (inferInstance : Nonempty R)
    simpa [evictOcc] using h [(r, k)] r

theorem installs_future_equiv_iff [DecidableEq R] [DecidableEq K] [Nontrivial R]
    (σ σ' : ECfg R K V) :
    (∀ w : List (R × K), Evicting.roleState (Evicting.runInstalls σ w) =
        Evicting.roleState (Evicting.runInstalls σ' w)) ↔
      σ = σ' := by
  refine ⟨fun h => ?_, by rintro rfl w; rfl⟩
  have := (evictOcc_future_equiv_iff σ.occ σ'.occ σ.cond σ'.cond).1 fun w r => by
    simpa only [Evicting.roleState, runInstalls_occ, runInstalls_cond] using congrFun (h w) r
  exact ext' this.1 this.2

theorem one_role_install_preserves [DecidableEq R] [DecidableEq K] [Subsingleton R]
    (σ σ' : ECfg R K V) (hc : σ.cond = σ'.cond) (r : R) (k : K) :
    Evicting.roleState (Evicting.install r k σ) = Evicting.roleState (Evicting.install r k σ') := by
  funext r'
  obtain rfl := Subsingleton.elim r' r
  simp [Evicting.roleState, Evicting.install, evictOcc, hc]

theorem one_role_installs_future_equiv_iff [DecidableEq R] [DecidableEq K] [Subsingleton R]
    [Nonempty R] (σ σ' : ECfg R K V) :
    (∀ w : List (R × K), Evicting.roleState (Evicting.runInstalls σ w) =
        Evicting.roleState (Evicting.runInstalls σ' w)) ↔
      σ.cond = σ'.cond ∧ Evicting.roleState σ = Evicting.roleState σ' := by
  constructor
  · intro h
    obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
    refine ⟨funext fun k => ?_, h []⟩
    have := congrFun (h [(r₀, k)]) r₀
    simpa [Evicting.runInstalls, Evicting.roleState, Evicting.install, evictOcc] using this
  · rintro ⟨hc, hs⟩ w
    induction w generalizing σ σ' with
    | nil => exact hs
    | cons rk w ih =>
      exact ih (Evicting.install rk.1 rk.2 σ) (Evicting.install rk.1 rk.2 σ') hc
        (one_role_install_preserves σ σ' hc rk.1 rk.2)

end Evicting
end Cascade.Organization.Occupancy.Replacement
namespace Cascade.Organization.Occupancy.Replacement.OneRole
variable {R K V : Type}

abbrev Cfg := Evicting.ECfg Unit (Fin 2) Bool

/-- Pump 0 installed; both pumps failed. -/
def a : Cfg := ⟨fun _ => some 0, fun _ => false, fun r r' _ _ _ => Subsingleton.elim r r'⟩
/-- Pump 1 installed; both pumps failed. -/
def b : Cfg := ⟨fun _ => some 1, fun _ => false, fun r r' _ _ _ => Subsingleton.elim r r'⟩

theorem not_equal_but_equiv :
    a ≠ b ∧ ∀ w : List (Unit × Fin 2), Evicting.roleState (Evicting.runInstalls a w) =
      Evicting.roleState (Evicting.runInstalls b w) := by
  refine ⟨fun h => ?_, (Evicting.one_role_installs_future_equiv_iff a b).mpr ⟨rfl, ?_⟩⟩
  · have := congrArg (fun σ : Cfg => σ.occ ()) h
    simp [a, b] at this
  · funext r; rfl

end Cascade.Organization.Occupancy.Replacement.OneRole
namespace Cascade.Organization.Occupancy.Replacement
variable {R K V : Type}
namespace Evicting

theorem roleState_repairRole [DecidableEq R] [DecidableEq K] (r : R) (v : V) (σ : ECfg R K V) :
    Evicting.roleState (Evicting.repairRole r v σ) =
      match Evicting.roleState σ r with
      | none => Evicting.roleState σ
      | some _ => Function.update (Evicting.roleState σ) r (some v) := by
  unfold Evicting.repairRole
  cases ho : σ.occ r with
  | none =>
    simp [Evicting.roleState, ho]
  | some k =>
    simp only [Evicting.roleState, ho, Option.map_some]
    funext r'
    by_cases e : r' = r
    · subst e; simp [Evicting.roleState, Evicting.repair, ho]
    · rw [Function.update_of_ne e]
      simp only [Evicting.repair]
      cases ho' : σ.occ r' with
      | none => simp [Evicting.roleState, ho']
      | some k' =>
        have hk : k' ≠ k := fun hk => e (σ.inj r' r k (hk ▸ ho') ho)
        simp [Evicting.roleState, ho', Function.update_of_ne hk]

theorem roleRepairs_future_equiv_iff [DecidableEq R] [DecidableEq K] (σ σ' : ECfg R K V) :
    (∀ w : List (R × V), Evicting.roleState (Evicting.runRoleRepairs σ w) =
        Evicting.roleState (Evicting.runRoleRepairs σ' w)) ↔
      Evicting.roleState σ = Evicting.roleState σ' := by
  constructor
  · intro h; exact h []
  · intro hs w
    induction w generalizing σ σ' with
    | nil => exact hs
    | cons rv w ih =>
      apply ih (Evicting.repairRole rv.1 rv.2 σ) (Evicting.repairRole rv.1 rv.2 σ')
      rw [Evicting.roleState_repairRole, Evicting.roleState_repairRole, hs]

end Evicting

/-! ## Contrast of total and evicting occupancy -/

namespace Contrast

open Examples.TwoRoles (separate swapped)

/-- The two orders of occupants, `TwoRoles.separate` and `TwoRoles.swapped`, under evicting occupancy. -/
def ea : Evicting.ECfg Bool (Fin 2) Bool :=
  ⟨fun r => some (separate.occ r), fun _ => false, by
    intro r r' k h h'; rw [← h'] at h; cases r <;> cases r' <;> simp [separate] at h ⊢⟩
def eb : Evicting.ECfg Bool (Fin 2) Bool :=
  ⟨fun r => some (swapped.occ r), fun _ => false, by
    intro r r' k h h'; rw [← h'] at h; cases r <;> cases r' <;> simp [swapped] at h ⊢⟩

theorem total_forgets_evicting_reveals :
    separate ≠ swapped ∧
      (∀ w : List (Bool × Fin 2), roleState (runInstalls separate w) = roleState (runInstalls swapped w)) ∧
      Evicting.roleState (Evicting.runInstalls ea [(false, 1)]) ≠
        Evicting.roleState (Evicting.runInstalls eb [(false, 1)]) := by
  refine ⟨fun h => ?_, (installs_future_equiv_iff separate swapped).mpr ⟨rfl, ?_⟩, fun h => ?_⟩
  · have := congrArg (fun σ : Config Bool (Fin 2) Bool => σ.occ true) h
    simp [separate, swapped] at this
  · funext r; cases r <;> rfl
  · have := congrFun h true
    simp [Evicting.roleState, Evicting.runInstalls, Evicting.install, Evicting.evictOcc, ea, eb,
      separate, swapped] at this

end Contrast

end Cascade.Organization.Occupancy.Replacement
