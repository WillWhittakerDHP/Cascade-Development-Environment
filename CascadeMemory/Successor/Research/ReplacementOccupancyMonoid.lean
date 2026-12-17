import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Replacement: installation futures, evicting occupancy, and the operation monoids (A011)

Nothing here is adopted.  Provisional research on B3-A13's Replacement setting.

**Provenance of the definitions.**  The first section reproduces, byte-identically (docstrings
included), the definitions it needs from three published files, in their original namespace
`B3A13.Replacement`, so that the statements below are about the same objects:

* `Config`, `roleState`, `repair`, `install` — `COMMISSIONS/B3-A13/state/Replacement.lean` at
  `lab/rr15-a13` d5ba09d95d0267c0b0d3ef8a6aabaf463e421362;
* `repairRole` — `COMMISSIONS/B3-A13/state/Bridge.lean` at the same commit;
* `runInstalls`, `RIOp`, `RIOp.act`, `runRI` — `COMMISSIONS/B3-A13/state/OpeningsBoundaries.lean`
  at `lab/critic3-rr15-openings` 693a220ac6967da3ee86c0b15b59217bdd3e799e.

(Copies rather than imports: those modules import each other by bare module names from a
commission directory; this module must not be imported together with them.)

**Future equivalence** for an alphabet: agreement of `roleState` after every word.

**Word convention.**  A word `[a₁, …, aₙ]` acts left to right (`List.foldl`): first `a₁`, last
`aₙ`.  As functions, the sequence "`f` then `g`" is `g ∘ f`.

## Results

1. Total occupancy, `{install}` alone: `installs_future_equiv_iff`.
2. Evicting partial occupancy (a proposal, `Evicting.ECfg`; not Book II's μ verbatim):
   (a) two roles: `Evicting.installs_future_equiv_iff` (equality);
   (b) one role: `Evicting.one_role_installs_future_equiv_iff`, witness
       `Evicting.OneRole.not_equal_but_equiv`;
   (c) role-addressed repairs: `Evicting.roleRepairs_future_equiv_iff` (equality of role state,
       no hypothesis on `V`).
3. Monoid identities (total occupancy): `repairRole_absorb`, `repairRole_last_write`,
   `repairRole_comm_same_value`; non-commutation `repairRole_not_comm_of_shared`,
   `repairRole_comp_ne`; normal form `runRI_eq_lastWrite`, `runRI_action_eq_iff`,
   homomorphism laws `lastRep_append`, `lastIns_append`.
4. Boundary and contrast: `installs_no_roles` (`Nonempty R` is needed in 1);
   `Contrast.total_forgets_evicting_reveals` (same two-role occupancies: installation forgets
   them under total occupancy, separates them under eviction).
-/

set_option autoImplicit false

namespace B3A13.Replacement

variable {R K V : Type}

/-! ## Copied definitions (byte-identical) -/

/-- Occupancy (organization) and constituent conditions. -/
structure Config (R K V : Type) where
  occ : R → K
  cond : K → V

/-- Role-level state. -/
def roleState (σ : Config R K V) : R → V := σ.cond ∘ σ.occ

/-- Change the condition of constituent `k`. -/
def repair [DecidableEq K] (k : K) (v : V) (σ : Config R K V) : Config R K V :=
  ⟨σ.occ, Function.update σ.cond k v⟩

/-- Put constituent `k` into role `r`. -/
def install [DecidableEq R] (r : R) (k : K) (σ : Config R K V) : Config R K V :=
  ⟨Function.update σ.occ r k, σ.cond⟩

/-- Repair addressed to a role: repair whatever constituent fills `r`. -/
def repairRole [DecidableEq K] (r : R) (v : V) (σ : Config R K V) : Config R K V :=
  repair (σ.occ r) v σ

/-- The alphabet {repair, install}. -/
inductive RIOp (R K V : Type) where
  | rep (k : K) (v : V)
  | ins (r : R) (k : K)

def RIOp.act [DecidableEq R] [DecidableEq K] : RIOp R K V → Config R K V → Config R K V
  | .rep k v, σ => repair k v σ
  | .ins r k, σ => install r k σ

def runRI [DecidableEq R] [DecidableEq K] (σ : Config R K V) (w : List (RIOp R K V)) :
    Config R K V :=
  w.foldl (fun s o => o.act s) σ

/-- Run installations only. -/
def runInstalls [DecidableEq R] (σ : Config R K V) (w : List (R × K)) : Config R K V :=
  w.foldl (fun s rk => install rk.1 rk.2 s) σ

/-! ## Helpers -/

theorem Config.ext' {σ σ' : Config R K V} (ho : σ.occ = σ'.occ) (hc : σ.cond = σ'.cond) :
    σ = σ' := by
  cases σ; cases σ'; simp only at ho hc; subst ho; subst hc; rfl

/-! ## 1. Total occupancy, installation alone -/

/-- One installation preserves "same conditions and same role state". -/
theorem install_preserves [DecidableEq R] (σ σ' : Config R K V) (hc : σ.cond = σ'.cond)
    (hs : roleState σ = roleState σ') (r : R) (k : K) :
    (install r k σ).cond = (install r k σ').cond ∧
      roleState (install r k σ) = roleState (install r k σ') := by
  refine ⟨hc, ?_⟩
  funext r'
  simp only [roleState, install, Function.comp_apply, Function.update_apply]
  split_ifs
  · rw [hc]
  · simpa [roleState] using congrFun hs r'

/-- **Target 1.**  With total occupancy and at least one role, two configurations are
future-equivalent under installation words iff they have the same constituent conditions and the
same role state.  (Occupancy beyond what the role state shows is forgotten.) -/
theorem installs_future_equiv_iff [DecidableEq R] [Nonempty R] (σ σ' : Config R K V) :
    (∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) ↔
      σ.cond = σ'.cond ∧ roleState σ = roleState σ' := by
  constructor
  · intro h
    obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
    refine ⟨funext fun k => ?_, h []⟩
    have := congrFun (h [(r₀, k)]) r₀
    simpa [runInstalls, roleState, install] using this
  · rintro ⟨hc, hs⟩ w
    induction w generalizing σ σ' with
    | nil => exact hs
    | cons rk w ih =>
      obtain ⟨hc', hs'⟩ := install_preserves σ σ' hc hs rk.1 rk.2
      exact ih (install rk.1 rk.2 σ) (install rk.1 rk.2 σ') hc' hs'

/-! ## 3. Monoid identities under total occupancy

As functions `Config → Config`; "`f` then `g`" is `g ∘ f`. -/

/-- **Role-repair law (3a)**: the sequence `repairRole r' v'`, `repairRole r v`, `repairRole r' v'`
equals the sequence `repairRole r v`, `repairRole r' v'`.  No hypothesis `r ≠ r'` is needed (for
`r = r'` it is an instance of last-write). -/
theorem repairRole_absorb [DecidableEq K] (r r' : R) (v v' : V) :
    (repairRole r' v' ∘ repairRole r v ∘ repairRole r' v' : Config R K V → Config R K V) =
      repairRole r' v' ∘ repairRole r v := by
  funext σ
  refine Config.ext' rfl (funext fun k => ?_)
  simp only [Function.comp_apply, repairRole, repair, Function.update_apply]
  split_ifs <;> simp_all

/-- **Last write within a role (3a)**: `repairRole r v` then `repairRole r v'` is `repairRole r v'`. -/
theorem repairRole_last_write [DecidableEq K] (r : R) (v v' : V) :
    (repairRole r v' ∘ repairRole r v : Config R K V → Config R K V) = repairRole r v' := by
  funext σ
  refine Config.ext' rfl (funext fun k => ?_)
  simp only [Function.comp_apply, repairRole, repair, Function.update_apply]
  split_ifs <;> simp_all

/-- **Same-value commutation (3a)**: role repairs to the same value commute. -/
theorem repairRole_comm_same_value [DecidableEq K] (r r' : R) (v : V) :
    (repairRole r v ∘ repairRole r' v : Config R K V → Config R K V) =
      repairRole r' v ∘ repairRole r v := by
  funext σ
  refine Config.ext' rfl (funext fun k => ?_)
  simp only [Function.comp_apply, repairRole, repair, Function.update_apply]
  split_ifs <;> simp_all

/-- **Non-commutation (3b), pointwise**: at a configuration where `r` and `r'` share an occupant,
role repairs to different values do not commute. -/
theorem repairRole_not_comm_of_shared [DecidableEq K] (σ : Config R K V) (r r' : R) (v v' : V)
    (hs : σ.occ r = σ.occ r') (hv : v ≠ v') :
    repairRole r v (repairRole r' v' σ) ≠ repairRole r' v' (repairRole r v σ) := by
  intro h
  have := congrArg (fun τ : Config R K V => τ.cond (σ.occ r)) h
  simp [repairRole, repair, hs] at this
  exact hv this

/-- **Non-commutation (3b), as functions**: for any roles `r, r'` (equal or not) and any
`v ≠ v'`, given at least one constituent. -/
theorem repairRole_comp_ne [DecidableEq K] [Nonempty K] (r r' : R) (v v' : V) (hv : v ≠ v') :
    (repairRole r v ∘ repairRole r' v' : Config R K V → Config R K V) ≠
      repairRole r' v' ∘ repairRole r v := by
  intro h
  obtain ⟨k₀⟩ := (inferInstance : Nonempty K)
  exact repairRole_not_comm_of_shared ⟨fun _ => k₀, fun _ => v⟩ r r' v v' rfl hv
    (congrFun h _)

/-! ### Normal form for the constituent-addressed monoid {repair, install} (3c) -/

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

/-- **Normal form (3c)**: a word acts by writing, at each role, its last installation there (if
any) and, at each constituent, its last repair there (if any). -/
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

/-- **Target 3c.**  Two {repair, install} words act equally on all configurations iff they have
the same last repair at every constituent and the same last installation at every role.
(`⇐` needs no hypothesis; `⇒` uses `Nontrivial K` and `Nontrivial V`.) -/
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

/-- `lastRep` is a monoid homomorphism into the last-write monoid (`Option` under "later wins"):
the last repair of `w ++ w'` is that of `w'` if any, else that of `w`. -/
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

/-! ## 2. Evicting partial occupancy (a proposal)

A model of our own, offered as a proposal and **not** Book II's μ verbatim: a role may be empty
(`occ r = none`); a constituent fills at most one role (`inj`); installing `k` at `r` sets
`occ r := some k` and empties every other role that held `k`.  The role state of an empty role is
`none`.  Role-addressed repair of an empty role does nothing. -/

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
  | some k => repair k v σ

def runInstalls [DecidableEq R] [DecidableEq K] (σ : ECfg R K V) (w : List (R × K)) :
    ECfg R K V :=
  w.foldl (fun s rk => install rk.1 rk.2 s) σ

def runRoleRepairs [DecidableEq K] (σ : ECfg R K V) (w : List (R × V)) : ECfg R K V :=
  w.foldl (fun s rv => repairRole rv.1 rv.2 s) σ

theorem ext' {σ σ' : ECfg R K V} (ho : σ.occ = σ'.occ) (hc : σ.cond = σ'.cond) : σ = σ' := by
  cases σ; cases σ'; simp only at ho hc; subst ho; subst hc; rfl

/-- **Target 2a.**  Under evicting occupancy with two distinct roles, future equivalence under
installation words is equality of configurations (occupancy and all conditions).  No hypothesis
on `V` or `K`. -/
theorem installs_future_equiv_iff [DecidableEq R] [DecidableEq K] [Nontrivial R]
    (σ σ' : ECfg R K V) :
    (∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) ↔
      σ = σ' := by
  constructor
  · intro h
    have hc : σ.cond = σ'.cond := by
      funext k
      obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
      have := congrFun (h [(r₀, k)]) r₀
      simpa [runInstalls, roleState, install, evictOcc] using this
    refine ext' (funext fun r => ?_) hc
    have h0 := congrFun (h []) r
    simp only [runInstalls, List.foldl, roleState] at h0
    cases ho : σ.occ r with
    | none =>
      rw [ho, Option.map_none] at h0
      exact (Option.map_eq_none_iff.mp h0.symm).symm
    | some k =>
      cases ho' : σ'.occ r with
      | none => rw [ho, ho'] at h0; simp at h0
      | some k' =>
        by_contra hne
        have hkk : k ≠ k' := fun e => hne (by rw [e])
        obtain ⟨r', hr'⟩ := exists_ne r
        have := congrFun (h [(r', k)]) r
        simp [runInstalls, roleState, install, evictOcc, Ne.symm hr', ho, ho', Ne.symm hkk] at this
  · rintro rfl w; rfl

/-- With a single role, installation always fills it, so the occupant is overwritten. -/
theorem one_role_install_preserves [DecidableEq R] [DecidableEq K] [Subsingleton R]
    (σ σ' : ECfg R K V) (hc : σ.cond = σ'.cond) (r : R) (k : K) :
    roleState (install r k σ) = roleState (install r k σ') := by
  funext r'
  obtain rfl := Subsingleton.elim r' r
  simp [roleState, install, evictOcc, hc]

/-- **Target 2b, exact form.**  With exactly one role, future equivalence under installations is
"same conditions and same role state", not equality. -/
theorem one_role_installs_future_equiv_iff [DecidableEq R] [DecidableEq K] [Subsingleton R]
    [Nonempty R] (σ σ' : ECfg R K V) :
    (∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) ↔
      σ.cond = σ'.cond ∧ roleState σ = roleState σ' := by
  constructor
  · intro h
    obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
    refine ⟨funext fun k => ?_, h []⟩
    have := congrFun (h [(r₀, k)]) r₀
    simpa [runInstalls, roleState, install, evictOcc] using this
  · rintro ⟨hc, hs⟩ w
    induction w generalizing σ σ' with
    | nil => exact hs
    | cons rk w ih =>
      exact ih (install rk.1 rk.2 σ) (install rk.1 rk.2 σ') hc
        (one_role_install_preserves σ σ' hc rk.1 rk.2)

namespace OneRole

abbrev Cfg := ECfg Unit (Fin 2) Bool

/-- Pump 0 installed; both pumps failed. -/
def a : Cfg := ⟨fun _ => some 0, fun _ => false, fun r r' _ _ _ => Subsingleton.elim r r'⟩
/-- Pump 1 installed; both pumps failed. -/
def b : Cfg := ⟨fun _ => some 1, fun _ => false, fun r r' _ _ _ => Subsingleton.elim r r'⟩

/-- **Target 2b, witness.**  With one role, eviction cannot reveal occupancy: `a ≠ b`, yet no
installation word separates them. -/
theorem not_equal_but_equiv :
    a ≠ b ∧ ∀ w : List (Unit × Fin 2), roleState (runInstalls a w) = roleState (runInstalls b w) := by
  refine ⟨fun h => ?_, (one_role_installs_future_equiv_iff a b).mpr ⟨rfl, ?_⟩⟩
  · have := congrArg (fun σ : Cfg => σ.occ ()) h
    simp [a, b] at this
  · funext r; rfl

end OneRole

/-- Role state after a role-addressed repair is a function of the role state (by injectivity of
occupancy). -/
theorem roleState_repairRole [DecidableEq R] [DecidableEq K] (r : R) (v : V) (σ : ECfg R K V) :
    roleState (repairRole r v σ) =
      match roleState σ r with
      | none => roleState σ
      | some _ => Function.update (roleState σ) r (some v) := by
  unfold repairRole
  cases ho : σ.occ r with
  | none =>
    simp [roleState, ho]
  | some k =>
    simp only [roleState, ho, Option.map_some]
    funext r'
    by_cases e : r' = r
    · subst e; simp [roleState, repair, ho]
    · rw [Function.update_of_ne e]
      simp only [repair]
      cases ho' : σ.occ r' with
      | none => simp [roleState, ho']
      | some k' =>
        have hk : k' ≠ k := fun hk => e (σ.inj r' r k (hk ▸ ho') ho)
        simp [roleState, ho', Function.update_of_ne hk]

/-- **Target 2c.**  Under evicting occupancy, future equivalence under role-addressed repairs is
equality of role state.  No hypothesis on `V`, `R` or `K`: co-occupancy cannot occur. -/
theorem roleRepairs_future_equiv_iff [DecidableEq R] [DecidableEq K] (σ σ' : ECfg R K V) :
    (∀ w : List (R × V), roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w)) ↔
      roleState σ = roleState σ' := by
  constructor
  · intro h; exact h []
  · intro hs w
    induction w generalizing σ σ' with
    | nil => exact hs
    | cons rv w ih =>
      apply ih (repairRole rv.1 rv.2 σ) (repairRole rv.1 rv.2 σ')
      rw [roleState_repairRole, roleState_repairRole, hs]

end Evicting

/-! ## Boundary and contrast -/

/-- Boundary for target 1: without roles, every pair is future-equivalent under installations,
whatever the conditions; so `Nonempty R` cannot be dropped from `installs_future_equiv_iff`. -/
theorem installs_no_roles (σ σ' : Config Empty (Fin 2) Bool) (w : List (Empty × Fin 2)) :
    roleState (runInstalls σ w) = roleState (runInstalls σ' w) :=
  funext fun r => r.elim

namespace Contrast

/-- Two roles, two constituents, all failed; occupants in one order … -/
def ta : Config Bool (Fin 2) Bool := ⟨fun r => if r then 1 else 0, fun _ => false⟩
/-- … and in the other. -/
def tb : Config Bool (Fin 2) Bool := ⟨fun r => if r then 0 else 1, fun _ => false⟩

/-- The same two configurations under evicting occupancy. -/
def ea : Evicting.ECfg Bool (Fin 2) Bool :=
  ⟨fun r => some (ta.occ r), fun _ => false, by
    intro r r' k h h'; rw [← h'] at h; cases r <;> cases r' <;> simp [ta] at h ⊢⟩
def eb : Evicting.ECfg Bool (Fin 2) Bool :=
  ⟨fun r => some (tb.occ r), fun _ => false, by
    intro r r' k h h'; rw [← h'] at h; cases r <;> cases r' <;> simp [tb] at h ⊢⟩

/-- **Contrast.**  The two orders of occupants differ.  Under total occupancy, installation words
never separate them (they forget occupancy); under eviction, the one-letter word "install
 constituent 1 at role `false`" separates them (it empties role `true` in `ea` only). -/
theorem total_forgets_evicting_reveals :
    ta ≠ tb ∧
      (∀ w : List (Bool × Fin 2), roleState (runInstalls ta w) = roleState (runInstalls tb w)) ∧
      Evicting.roleState (Evicting.runInstalls ea [(false, 1)]) ≠
        Evicting.roleState (Evicting.runInstalls eb [(false, 1)]) := by
  refine ⟨fun h => ?_, (installs_future_equiv_iff ta tb).mpr ⟨rfl, ?_⟩, fun h => ?_⟩
  · have := congrArg (fun σ : Config Bool (Fin 2) Bool => σ.occ true) h
    simp [ta, tb] at this
  · funext r; cases r <;> rfl
  · have := congrFun h true
    simp [Evicting.roleState, Evicting.runInstalls, Evicting.install, Evicting.evictOcc, ea, eb,
      ta, tb] at this

end Contrast

end B3A13.Replacement

#print axioms B3A13.Replacement.installs_future_equiv_iff
#print axioms B3A13.Replacement.repairRole_absorb
#print axioms B3A13.Replacement.repairRole_last_write
#print axioms B3A13.Replacement.repairRole_comm_same_value
#print axioms B3A13.Replacement.repairRole_comp_ne
#print axioms B3A13.Replacement.runRI_action_eq_iff
#print axioms B3A13.Replacement.lastRep_append
#print axioms B3A13.Replacement.Evicting.installs_future_equiv_iff
#print axioms B3A13.Replacement.Evicting.one_role_installs_future_equiv_iff
#print axioms B3A13.Replacement.Evicting.OneRole.not_equal_but_equiv
#print axioms B3A13.Replacement.Evicting.roleRepairs_future_equiv_iff
#print axioms B3A13.Replacement.Contrast.total_forgets_evicting_reveals
#print axioms B3A13.Replacement.installs_no_roles
