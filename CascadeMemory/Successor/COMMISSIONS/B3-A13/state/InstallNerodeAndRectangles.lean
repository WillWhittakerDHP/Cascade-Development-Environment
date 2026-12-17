import COMMISSIONS.«B3-A13».state.OpeningsBoundaries
import COMMISSIONS.«B3-A13».state.ReviewProbeRR15

/-!
# RR-17 critic-3: boundary checks for bz88ehfn, amg233dn, zj8g3srb

Nothing here is adopted.  Statements on the B3-A13 modules' own definitions.
-/

set_option autoImplicit false

namespace B3A13.Replacement

variable {R K V : Type}

theorem roleState_install [DecidableEq R] (r : R) (k : K) (σ : Config R K V) (r' : R) :
    roleState (install r k σ) r' = if r' = r then σ.cond k else roleState σ r' := by
  simp only [roleState, install, Function.comp_apply, Function.update_apply]
  split_ifs <;> rfl

/-- **The argued Nerode state under {install} alone** (bz88ehfn, "argued, not in Lean"): with at
least one role, future equivalence under installation words is equality of conditions and of
role state.  No hypothesis on `V` or `K`. -/
theorem install_future_equiv_iff [DecidableEq R] (r₀ : R) (σ σ' : Config R K V) :
    (∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) ↔
      σ.cond = σ'.cond ∧ roleState σ = roleState σ' := by
  constructor
  · intro h
    refine ⟨?_, h []⟩
    funext k
    have := congrFun (h [(r₀, k)]) r₀
    simpa [runInstalls, roleState, install] using this
  · rintro ⟨hc, h0⟩ w
    induction w generalizing σ σ' with
    | nil => exact h0
    | cons rk w ih =>
      apply ih (install rk.1 rk.2 σ) (install rk.1 rk.2 σ') hc
      funext r'
      rw [roleState_install, roleState_install, hc, h0]

/-- Without a role the condition component is invisible: `r₀` does real work. -/
theorem install_no_role_trivial (σ σ' : Config Empty K V) (w : List (Empty × K)) :
    roleState (runInstalls σ w) = roleState (runInstalls σ' w) := funext (fun r => r.elim)

/-- **The witness's shape is necessary**: when conditions are injective, installation alone
already makes future equivalence equality (so a witness to bz88ehfn needs a non-injective
condition assignment, as `InstallOnly.a`, `InstallOnly.b` have). -/
theorem install_future_equiv_eq_of_injective [DecidableEq R] (r₀ : R) (σ σ' : Config R K V)
    (hinj : Function.Injective σ.cond)
    (h : ∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) :
    σ = σ' := by
  obtain ⟨hc, h0⟩ := (install_future_equiv_iff r₀ σ σ').mp h
  have ho : σ.occ = σ'.occ := by
    funext r
    apply hinj
    have := congrFun h0 r
    simp only [roleState, Function.comp_apply] at this
    rw [this, hc]
  cases σ; cases σ'; simp_all

/-- `Nontrivial V` does real work in `repairInstall_future_equiv_iff`: with `V = Unit`, distinct
occupancies are never told apart. -/
theorem repairInstall_needs_nontrivial :
    InstallOnly.a.occ ≠ InstallOnly.b.occ ∧
      ∀ (σ σ' : Config Unit (Fin 2) Unit) (w : List (RIOp Unit (Fin 2) Unit)),
        roleState (runRI σ w) = roleState (runRI σ' w) := by
  refine ⟨fun h => ?_, fun _ _ _ => funext fun _ => rfl⟩
  have := congrFun h ()
  simp [InstallOnly.a, InstallOnly.b] at this

end B3A13.Replacement

namespace B3A13.Views

/-- **zj8g3srb as a set equation**: two-window gluing holds iff `S` equals the product of its
coordinate projections. -/
theorem coordGlue_iff_eq_product (S : Set (Fin 2 → Bool)) :
    CoordGlue S ↔ S = {g | g 0 ∈ coord 0 '' S ∧ g 1 ∈ coord 1 '' S} := by
  rw [coordGlue_iff_rectangle]
  constructor
  · intro h
    ext g
    exact ⟨fun hg => ⟨⟨g, hg, rfl⟩, ⟨g, hg, rfl⟩⟩, fun ⟨h0, h1⟩ => h g h0 h1⟩
  · intro h g h0 h1
    rw [h]; exact ⟨h0, h1⟩

/-- **The `|S| ≥ 3` hypothesis of `bool_separates_card` is needed**: on a two-point class one
Boolean view separates, so `|S| = 2 > 1 = number of views`. -/
theorem bool_two_points_one_view :
    Separates (Set.univ : Set Bool) (L := fun _ => Bool) (fun (_ : Unit) (b : Bool) => b) ∧
      (Set.univ : Set Bool).ncard = 2 ∧ Nat.card Unit = 1 := by
  refine ⟨?_, by simp, by simp⟩
  rw [separates_iff_isolating]
  intro w _
  exact ⟨(), fun w' _ h => h⟩

end B3A13.Views

#print axioms B3A13.Replacement.install_future_equiv_iff
#print axioms B3A13.Replacement.install_future_equiv_eq_of_injective
#print axioms B3A13.Replacement.repairInstall_needs_nontrivial
#print axioms B3A13.Views.coordGlue_iff_eq_product
#print axioms B3A13.Views.bool_two_points_one_view
