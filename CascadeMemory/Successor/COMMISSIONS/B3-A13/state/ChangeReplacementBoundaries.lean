import COMMISSIONS.«B3-A13».state.OpeningsBoundaries

/-!
# RR-17 critic-1: boundary probes for jj4awee5, b28mnyfa, xf4hx5em

Nothing here is adopted.  Statements on the B3-A13 modules' own definitions.

1. `change_explains_revision_iff_refl`: reflexivity of the law is not only sufficient but
   necessary for "every admission-explicable narrowing is change-explicable" (jj4awee5 §3).
2. `change_explains_of_revision_fails_irrefl`: without reflexivity, change can be refuted in
   favour of admission (empty law).
3. `reviseFB_conflict_order_general`: under the fallback revision, any two disjoint grounds that
   are not both empty are order-dependent, from any starting attribution (b28mnyfa §4, general).
4. `installs_future_equiv_iff`: with a role, the Nerode state under installation alone is
   (cond, roleState) (xf4hx5em §10, argued there).
5. `repairInstall_needs_role`, `repairs_needs_nontrivial`: the role / Nontrivial V hypotheses
   are needed for the equality / occupancy conclusions.
-/

set_option autoImplicit false

namespace B3A13.Change

variable {W : Type}

theorem change_explains_revision_iff_refl (τ : W → W → Prop) :
    (∀ A B : Set W, (∃ φ, revise A φ = B) → ∃ φ, update τ A φ = B) ↔ ∀ w, τ w w := by
  constructor
  · intro h w
    obtain ⟨φ, hφ⟩ := h {w} {w} ⟨{w}, by simp [revise]⟩
    have : w ∈ update τ {w} φ := by rw [hφ]; rfl
    obtain ⟨⟨v, hv, ht⟩, -⟩ := this
    rw [Set.mem_singleton_iff] at hv
    subst hv; exact ht
  · intro hr A B h
    exact change_explains_of_revision τ hr A B h

theorem change_explains_of_revision_fails_irrefl :
    (∃ φ, revise ({()} : Set Unit) φ = {()}) ∧
      ¬ ∃ φ, update (fun _ _ : Unit => False) ({()} : Set Unit) φ = {()} := by
  refine ⟨⟨Set.univ, by simp [revise]⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have : () ∈ update (fun _ _ : Unit => False) ({()} : Set Unit) φ := by rw [hφ]; rfl
  obtain ⟨⟨_, _, h⟩, -⟩ := this
  exact h

open Classical in
noncomputable def reviseFB (A φ : Set W) : Set W := if (A ∩ φ).Nonempty then A ∩ φ else φ

theorem reviseFB_twice_disjoint (A ψ ψ' : Set W) (hd : ψ ∩ ψ' = ∅) :
    reviseFB (reviseFB A ψ) ψ' = ψ' := by
  have hsub : reviseFB A ψ ⊆ ψ := by
    unfold reviseFB; split_ifs
    · exact Set.inter_subset_right
    · exact le_rfl
  have : ¬ (reviseFB A ψ ∩ ψ').Nonempty := by
    rintro ⟨x, hx, hx'⟩
    have : x ∈ ψ ∩ ψ' := ⟨hsub hx, hx'⟩
    rw [hd] at this; exact this
  rw [reviseFB, if_neg this]

/-- **Recency fallback: conflicting grounds are always order-dependent.**  For any starting
attribution, two disjoint grounds not both empty give different results in the two orders. -/
theorem reviseFB_conflict_order_general (A ψ ψ' : Set W) (hd : ψ ∩ ψ' = ∅)
    (hne : ψ.Nonempty ∨ ψ'.Nonempty) :
    reviseFB (reviseFB A ψ) ψ' ≠ reviseFB (reviseFB A ψ') ψ := by
  rw [reviseFB_twice_disjoint A ψ ψ' hd, reviseFB_twice_disjoint A ψ' ψ (by rw [Set.inter_comm]; exact hd)]
  intro h
  rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
  · have : x ∈ ψ ∩ ψ' := ⟨hx, h ▸ hx⟩
    rw [hd] at this; exact this
  · have : x ∈ ψ ∩ ψ' := ⟨h ▸ hx, hx⟩
    rw [hd] at this; exact this

end B3A13.Change

namespace B3A13.Replacement

variable {R K V : Type}

theorem runInstalls_cond [DecidableEq R] (σ : Config R K V) (w : List (R × K)) :
    (runInstalls σ w).cond = σ.cond := by
  induction w generalizing σ with
  | nil => rfl
  | cons rk w ih => exact ih (install rk.1 rk.2 σ)

/-- After any installation word, each role shows either the condition of some constituent read
from `cond`, or what it showed before. -/
theorem roleState_runInstalls [DecidableEq R] (σ : Config R K V) (w : List (R × K)) (r : R) :
    (∃ k, (runInstalls σ w).occ r = k ∧ roleState (runInstalls σ w) r = σ.cond k) := by
  exact ⟨_, rfl, by simp [roleState, runInstalls_cond]⟩

/-- **Nerode state under installation alone** (xf4hx5em item 10, argued there): with a role,
two configurations are future-equivalent under {install} iff they have the same constituent
conditions and the same role state.  (Occupancy beyond what the role state shows is forgotten.)
No hypothesis on `V` or `K`; `Nonempty R` cannot be dropped
(`install_no_role_trivial`, `installs_no_roles`).  This is also bz88ehfn's "argued, not in Lean"
state (RR-17 critic-3) and Target 1 of `Research/ReplacementOccupancyMonoid.lean`, which proved
the same statement again; this is the one statement. -/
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

/-- Without a role, {repair, install} future equivalence is not equality. -/
theorem repairInstall_needs_role :
    let σ : Config Empty Bool Bool := ⟨Empty.elim, fun _ => false⟩
    let σ' : Config Empty Bool Bool := ⟨Empty.elim, fun _ => true⟩
    σ ≠ σ' ∧ ∀ w : List (RIOp Empty Bool Bool), roleState (runRI σ w) = roleState (runRI σ' w) := by
  intro σ σ'
  refine ⟨fun h => ?_, fun w => funext fun r => r.elim⟩
  have := congrArg (fun s : Config Empty Bool Bool => s.cond true) h
  simp [σ, σ'] at this

/-- With trivial conditions, constituent repairs do not distinguish occupancy. -/
theorem repairs_needs_nontrivial :
    let σ : Config Unit Bool Unit := ⟨fun _ => false, fun _ => ()⟩
    let σ' : Config Unit Bool Unit := ⟨fun _ => true, fun _ => ()⟩
    σ.occ ≠ σ'.occ ∧ ∀ w : List (Bool × Unit), roleState (runRepairs σ w) = roleState (runRepairs σ' w) := by
  intro σ σ'
  refine ⟨fun h => ?_, fun w => funext fun _ => rfl⟩
  have := congrFun h ()
  simp [σ, σ'] at this

end B3A13.Replacement

#print axioms B3A13.Change.change_explains_revision_iff_refl
#print axioms B3A13.Change.reviseFB_conflict_order_general
#print axioms B3A13.Replacement.installs_future_equiv_iff
#print axioms B3A13.Replacement.repairInstall_needs_role
#print axioms B3A13.Replacement.repairs_needs_nontrivial
