import CascadeMemory.Organization.Occupancy.Replacement.RepairVersusReplacement

/-!
# Which words of repairs and installations tell configurations apart

Two configurations are future-equivalent for a class of operations if they show the same role state after every word
of them.

* Constituent repairs, with nontrivial conditions: the occupancies and the conditions of the occupied constituents
  agree (`repairs_future_equiv_iff`).  A constituent in no role is invisible (`shelf_invisible_under_repairs`), and
  with trivial conditions so is the occupancy (`repairs_needs_nontrivial`).
* Role-addressed repairs, with nontrivial conditions: the role states agree, and the same roles share an occupant
  (`roleRepairs_future_equiv_iff`).  With one role the role states suffice (`one_role_roleRepairs_iff`),
  so role repairs do not tell a repaired pump from a replaced one (`Pump.roleRepairs_never_distinguish`).
* Installations, with a role: the conditions and the role states agree (`installs_future_equiv_iff`).  The occupancies
  can differ (`Examples.InstallOnly.not_equal_but_equiv`), but not if the conditions of the constituents are pairwise
  different (`install_future_equiv_eq_of_injective`).  Without a role all configurations are equivalent,
  also for installations together with constituent repairs (`repairInstall_needs_role`).
* Installations together with constituent repairs (`repairInstall_future_equiv_iff`) or with role-addressed repairs
  (`roleInstall_future_equiv_iff`), with a role and nontrivial conditions: the configurations are equal.  For
  constituent repairs one operation is enough (`one_step_separates`); a role (`repairInstall_needs_role`) and
  nontrivial conditions (`repairInstall_needs_nontrivial`) are needed.

Role-addressed repair does not commute with installation (`repairRole_install_not_comm`), and an installation can put
one constituent into two roles (`install_double_occupancy`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type}

/-! ## One operation, and constituent repairs -/

theorem repairRole_install_not_comm :
    repairRole () true (install () 1 Examples.Pump.start) ≠ install () 1 (repairRole () true Examples.Pump.start) := by
  intro h
  have := congrArg (fun σ : Examples.Pump.Cfg => σ.cond 0) h
  simp [repairRole, repair, install, Examples.Pump.start] at this

theorem one_step_separates [DecidableEq R] [DecidableEq K] [Nontrivial V] (r₀ : R)
    (σ σ' : Config R K V) (h0 : roleState σ = roleState σ')
    (hrep : ∀ k v, roleState (repair k v σ) = roleState (repair k v σ'))
    (hins : ∀ r k, roleState (install r k σ) = roleState (install r k σ')) : σ = σ' := by
  have hc : σ.cond = σ'.cond := by
    funext k
    have := congrFun (hins r₀ k) r₀
    simpa [roleState, install] using this
  have ho : σ.occ = σ'.occ := by
    funext r
    by_contra hne
    obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
    have h1 := congrFun (hrep (σ.occ r) v) r
    have h2 := congrFun h0 r
    simp only [roleState, repair, Function.comp, Function.update_self] at h1 h2
    rw [Function.update_of_ne (Ne.symm hne), ← hc] at h1
    rw [← hc] at h2
    exact hv (h2.trans h1.symm).symm
  cases σ; cases σ'; simp_all

/-- Run a sequence of constituent repairs. -/
def runRepairs [DecidableEq K] (σ : Config R K V) (w : List (K × V)) : Config R K V :=
  w.foldl (fun s kv => repair kv.1 kv.2 s) σ

theorem shelf_invisible_under_repairs [DecidableEq K] (σ σ' : Config R K V)
    (ho : σ.occ = σ'.occ) (hc : ∀ r, σ.cond (σ.occ r) = σ'.cond (σ.occ r))
    (w : List (K × V)) : roleState (runRepairs σ w) = roleState (runRepairs σ' w) := by
  induction w generalizing σ σ' with
  | nil =>
    funext r; have := hc r
    simp only [runRepairs, roleState, List.foldl, Function.comp]; rw [← ho]; exact this
  | cons kv w ih =>
    apply ih (repair kv.1 kv.2 σ) (repair kv.1 kv.2 σ') (by simp [repair, ho])
    intro r
    simp only [repair]
    by_cases h : σ.occ r = kv.1
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hc r

theorem Pump.repaired_replaced_occ_ne : Examples.Pump.repaired.occ ≠ Examples.Pump.replaced.occ := by
  intro h
  have := congrFun h ()
  simp [Examples.Pump.repaired, Examples.Pump.replaced, repair, install, Examples.Pump.start] at this

theorem install_double_occupancy :
    let σ : Config Bool (Fin 2) Bool := ⟨fun r => if r then 1 else 0, fun _ => true⟩
    Function.Injective σ.occ ∧ ¬ Function.Injective (install true 0 σ).occ := by
  refine ⟨fun a b h => ?_, fun h => ?_⟩
  · cases a <;> cases b <;> simp_all
  · exact absurd (h (a₁ := true) (a₂ := false) (by simp [install])) (by decide)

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

/-! ### Role-addressed repairs alone -/

/-- Run a sequence of role-addressed repairs. -/
def runRoleRepairs [DecidableEq K] (σ : Config R K V) (w : List (R × V)) : Config R K V :=
  w.foldl (fun s rv => repairRole rv.1 rv.2 s) σ

theorem runRoleRepairs_eq_runRepairs [DecidableEq K] (σ : Config R K V) (w : List (R × V)) :
    runRoleRepairs σ w = runRepairs σ (w.map fun rv => (σ.occ rv.1, rv.2)) := by
  induction w generalizing σ with
  | nil => rfl
  | cons rv w ih => exact ih (repairRole rv.1 rv.2 σ)

theorem roleState_repairRole [DecidableEq K] (r : R) (v : V) (σ : Config R K V) (r' : R) :
    roleState (repairRole r v σ) r' = if σ.occ r' = σ.occ r then v else roleState σ r' := by
  simp only [roleState, repairRole, repair, Function.comp_apply, Function.update_apply]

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

theorem one_role_roleRepairs_iff [DecidableEq K] [Subsingleton R] (σ σ' : Config R K V) :
    (∀ w : List (R × V), roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w)) ↔
      roleState σ = roleState σ' := by
  refine ⟨fun h => h [], fun h0 w => roleRepairs_sufficient σ σ' h0 (fun r r' => ?_) w⟩
  obtain rfl := Subsingleton.elim r r'
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem Pump.roleRepairs_never_distinguish :
    Examples.Pump.repaired.occ ≠ Examples.Pump.replaced.occ ∧
      ∀ w : List (Unit × Bool),
        roleState (runRoleRepairs Examples.Pump.repaired w) = roleState (runRoleRepairs Examples.Pump.replaced w) :=
  ⟨Pump.repaired_replaced_occ_ne,
    (one_role_roleRepairs_iff _ _).2 Examples.Pump.role_state_insufficient.1⟩

namespace Examples.TwoRoles

/-! The two-role configurations `Cfg`, `shared` and `separate` are declared in
`Organization/Occupancy/Replacement/RepairVersusReplacement.lean`. -/

theorem same_roleState : roleState shared = roleState separate := by
  funext r; cases r <;> rfl

theorem roleRepair_exposes_sharing :
    roleState (repairRole true true shared) false ≠
      roleState (repairRole true true separate) «false» := by
  simp [roleState, repairRole, repair, shared, separate]

end Examples.TwoRoles

/-! ### Role-addressed repair together with installation -/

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

theorem repairRole_install_self [DecidableEq R] [DecidableEq K] (r : R) (k : K) (v : V)
    (σ : Config R K V) : repairRole r v (install r k σ) = install r k (repair k v σ) := by
  simp only [repairRole, install, Function.update_self]
  rfl

/-! ### Constituent repairs together with installations -/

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

theorem repairInstall_future_equiv_iff [DecidableEq R] [DecidableEq K] [Nontrivial V] (r₀ : R)
    (σ σ' : Config R K V) :
    (∀ w : List (RIOp R K V), roleState (runRI σ w) = roleState (runRI σ' w)) ↔ σ = σ' := by
  constructor
  · intro h
    exact one_step_separates r₀ σ σ' (h []) (fun k v => h [RIOp.rep k v])
      (fun r k => h [RIOp.ins r k])
  · rintro rfl w; rfl

/-! ### Installations alone -/

/-- Run installations only. -/
def runInstalls [DecidableEq R] (σ : Config R K V) (w : List (R × K)) : Config R K V :=
  w.foldl (fun s rk => install rk.1 rk.2 s) σ

theorem runInstalls_cond [DecidableEq R] (σ : Config R K V) (w : List (R × K)) :
    (runInstalls σ w).cond = σ.cond := by
  induction w generalizing σ with
  | nil => rfl
  | cons rk w ih => exact ih (install rk.1 rk.2 σ)

namespace Examples.InstallOnly

/-! Configurations of the pump model: `Pump.Cfg` (one role, two pumps, working or not). -/

/-- Pump 0 installed; both pumps failed. -/
def a : Pump.Cfg := ⟨fun _ => 0, fun _ => false⟩
/-- Pump 1 installed; both pumps failed. -/
def b : Pump.Cfg := ⟨fun _ => 1, fun _ => false⟩

theorem not_equal_but_equiv :
    a ≠ b ∧ ∀ w : List (Unit × Fin 2), roleState (runInstalls a w) = roleState (runInstalls b w) := by
  refine ⟨fun h => ?_, fun w => ?_⟩
  · have := congrArg (fun σ : Pump.Cfg => σ.occ ()) h
    simp [a, b] at this
  · funext r
    simp only [roleState, Function.comp_apply, runInstalls_cond]
    rfl

end Examples.InstallOnly

theorem installs_future_equiv_iff [DecidableEq R] [Nonempty R] (σ σ' : Config R K V) :
    (∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) ↔
      σ.cond = σ'.cond ∧ roleState σ = roleState σ' := by
  constructor
  · intro h
    obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
    refine ⟨?_, h []⟩
    funext k
    have := congrFun (h [(r₀, k)]) r₀
    simpa [runInstalls, roleState, install] using this
  · rintro ⟨hc, h0⟩ w
    induction w generalizing σ σ' with
    | nil => exact h0
    | cons rk w ih =>
      apply ih (install rk.1 rk.2 σ) (install rk.1 rk.2 σ') hc
      funext r
      simp only [roleState, install, Function.comp_apply, Function.update_apply]
      split_ifs
      · rw [hc]
      · exact congrFun h0 r

theorem repairInstall_needs_role :
    let σ : Config Empty Bool Bool := ⟨Empty.elim, fun _ => false⟩
    let σ' : Config Empty Bool Bool := ⟨Empty.elim, fun _ => true⟩
    σ ≠ σ' ∧ ∀ w : List (RIOp Empty Bool Bool), roleState (runRI σ w) = roleState (runRI σ' w) := by
  intro σ σ'
  refine ⟨fun h => ?_, fun w => funext fun r => r.elim⟩
  have := congrArg (fun s : Config Empty Bool Bool => s.cond true) h
  simp [σ, σ'] at this

theorem repairs_needs_nontrivial :
    let σ : Config Unit Bool Unit := ⟨fun _ => false, fun _ => ()⟩
    let σ' : Config Unit Bool Unit := ⟨fun _ => true, fun _ => ()⟩
    σ.occ ≠ σ'.occ ∧ ∀ w : List (Bool × Unit), roleState (runRepairs σ w) = roleState (runRepairs σ' w) := by
  intro σ σ'
  refine ⟨fun h => ?_, fun w => funext fun _ => rfl⟩
  have := congrFun h ()
  simp [σ, σ'] at this

theorem roleState_install [DecidableEq R] (r : R) (k : K) (σ : Config R K V) (r' : R) :
    roleState (install r k σ) r' = if r' = r then σ.cond k else roleState σ r' := by
  simp only [roleState, install, Function.comp_apply, Function.update_apply]
  split_ifs <;> rfl

theorem install_future_equiv_eq_of_injective [DecidableEq R] (r₀ : R) (σ σ' : Config R K V)
    (hinj : Function.Injective σ.cond)
    (h : ∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) :
    σ = σ' := by
  have : Nonempty R := ⟨r₀⟩
  obtain ⟨hc, h0⟩ := (installs_future_equiv_iff σ σ').mp h
  have ho : σ.occ = σ'.occ := by
    funext r
    apply hinj
    have := congrFun h0 r
    simp only [roleState, Function.comp_apply] at this
    rw [this, hc]
  cases σ; cases σ'; simp_all

theorem repairInstall_needs_nontrivial :
    Examples.InstallOnly.a.occ ≠ Examples.InstallOnly.b.occ ∧
      ∀ (σ σ' : Config Unit (Fin 2) Unit) (w : List (RIOp Unit (Fin 2) Unit)),
        roleState (runRI σ w) = roleState (runRI σ' w) := by
  refine ⟨fun h => ?_, fun _ _ _ => funext fun _ => rfl⟩
  have := congrFun h ()
  simp [Examples.InstallOnly.a, Examples.InstallOnly.b] at this

end Cascade.Organization.Occupancy.Replacement
