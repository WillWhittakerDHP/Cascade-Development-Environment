import Research.HorizonSimulation.Simulation

/-!
# Adjoining a fresh state (B068, targets 3 and 4)

`adjoin M r` adds to `M` one fresh admitted state `none` with exactly one enabled choice `none`,
whose response set is `r`; original states `some s` keep their choices `some c` and responses
`some '' resp s c`; there are no other enabled choices.  `star M = adjoin M {none}` is the
adjoined self-loop `⋆`; `vac M = adjoin M ∅` adjoins a state whose only choice has no response.

* `iter_adjoin`, `L_adjoin`, `V_adjoin`: for `r ⊆ {none}`, the stages, `L` and `V` of the
  extension are those of `M` (under `some`) with `none` added.
* `V_eq_L_iff_star_isSim`: `V M = L M ↔ hle (star M)` is a simulation; no hypothesis.
* `mem_V_iff_exists_sim`: `y ∈ V M` iff some admittedness-preserving simulation of `star M`
  relates `none` to `some y`; no hypothesis.
* `hle_star_none_iff`: `hle (star M) none (some y) ↔ y ∈ L M`.
-/

set_option autoImplicit false

namespace HorizonSimulation

open B040.ChoicePredecessor

variable {S C : Type} (M : ChoiceSys S C)

/-- Adjoin a fresh admitted state `none` whose one enabled choice `none` has response set `r`. -/
def adjoin (r : Set (Option S)) : ChoiceSys (Option S) (Option C) where
  adm := {z | match z with
    | none => True
    | some s => s ∈ M.adm}
  en z c := match z, c with
    | none, none => True
    | some s, some c => M.en s c
    | _, _ => False
  resp z c := match z, c with
    | none, none => r
    | some s, some c => some '' M.resp s c
    | _, _ => ∅

/-- The adjoined self-loop `⋆ = none`. -/
def star : ChoiceSys (Option S) (Option C) := adjoin M {none}

/-- An adjoined state whose only choice has an empty response set. -/
def vac : ChoiceSys (Option S) (Option C) := adjoin M ∅

/-- `D` under `some`, together with `none`. -/
def lift (D : Set S) : Set (Option S) := insert none (some '' D)

@[simp] theorem none_mem_lift (D : Set S) : (none : Option S) ∈ lift D := Set.mem_insert _ _

@[simp] theorem some_mem_lift {D : Set S} {s : S} : some s ∈ lift D ↔ s ∈ D := by
  simp [lift]

theorem lift_mono {D E : Set S} (h : D ⊆ E) : lift D ⊆ lift E :=
  Set.insert_subset_insert (Set.image_mono h)

theorem lift_injective {D E : Set S} (h : lift D = lift E) : D = E := by
  ext s
  rw [← some_mem_lift, ← some_mem_lift (D := E), h]

variable {M}

theorem adm_adjoin (r : Set (Option S)) : (adjoin M r).adm = lift M.adm := by
  ext z
  cases z with
  | none => exact iff_of_true trivial (none_mem_lift _)
  | some s => exact (show s ∈ M.adm ↔ some s ∈ lift M.adm from some_mem_lift.symm)

variable (M)

/-- On lifted sets the predecessor of the extension is the lifted predecessor. -/
theorem P_adjoin {r : Set (Option S)} (hr : r ⊆ {none}) (D : Set S) :
    P (adjoin M r) (lift D) = lift (P M D) := by
  ext z
  cases z with
  | none =>
    refine iff_of_true ⟨trivial, none, trivial, ?_⟩ (none_mem_lift _)
    exact hr.trans (Set.singleton_subset_iff.2 (none_mem_lift _))
  | some s =>
    rw [some_mem_lift]
    constructor
    · rintro ⟨ha, c', hc', hsub⟩
      cases c' with
      | none => exact hc'.elim
      | some c =>
        exact ⟨ha, c, hc', fun t ht => some_mem_lift.1 (hsub ⟨t, ht, rfl⟩)⟩
    · rintro ⟨ha, c, hc, hsub⟩
      refine ⟨ha, some c, hc, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact some_mem_lift.2 (hsub ht)

theorem iter_adjoin {r : Set (Option S)} (hr : r ⊆ {none}) :
    ∀ n, iter (adjoin M r) n = lift (iter M n)
  | 0 => adm_adjoin r
  | n + 1 => by rw [iter, iter_adjoin hr n, P_adjoin M hr]; rfl

theorem L_adjoin {r : Set (Option S)} (hr : r ⊆ {none}) :
    L (adjoin M r) = lift (L M) := by
  ext z
  rw [mem_L_iff]
  simp only [iter_adjoin M hr]
  cases z with
  | none => exact iff_of_true (fun _ => none_mem_lift _) (none_mem_lift _)
  | some s => simp only [some_mem_lift]; exact (mem_L_iff M).symm

theorem V_adjoin {r : Set (Option S)} (hr : r ⊆ {none}) :
    V (adjoin M r) = lift (V M) := by
  apply Set.Subset.antisymm
  · let D : Set S := {s | some s ∈ V (adjoin M r)}
    have hVD : V (adjoin M r) ⊆ lift D := by
      intro z hz
      cases z with
      | none => exact none_mem_lift _
      | some s => exact some_mem_lift.2 hz
    have hD : D ⊆ P M D := by
      intro s hs
      have h : some s ∈ P (adjoin M r) (lift D) :=
        (P (adjoin M r)).mono hVD ((P (adjoin M r)).map_gfp.ge hs)
      rw [P_adjoin M hr] at h
      exact some_mem_lift.1 h
    exact hVD.trans (lift_mono ((P M).le_gfp hD))
  · refine (P (adjoin M r)).le_gfp ?_
    rw [P_adjoin M hr, show P M (V M) = V M from (P M).map_gfp]

theorem iter_star (n : ℕ) : iter (star M) n = lift (iter M n) :=
  iter_adjoin M (subset_refl _) n

theorem L_star : L (star M) = lift (L M) := L_adjoin M (subset_refl _)

theorem V_star : V (star M) = lift (V M) := V_adjoin M (subset_refl _)

/-! ## Target 3: `V = L` iff the horizon preorder of the self-loop extension is a simulation -/

theorem none_mem_P_neChoices_L_star :
    (none : Option S) ∈ P (neChoices (star M)) (L (star M)) := by
  refine ⟨trivial, none, ⟨trivial, ⟨none, rfl⟩⟩, ?_⟩
  rw [L_star]
  exact Set.singleton_subset_iff.2 (none_mem_lift _)

/-- **3.** For every choice system, `V = L` iff the horizon preorder of the system with an adjoined
self-loop is a simulation. -/
theorem V_eq_L_iff_star_isSim : V M = L M ↔ IsSim (star M) (hle (star M)) := by
  rw [hle_isSim_iff_dichotomy]
  constructor
  · intro h
    right
    rw [V_star, L_star, h]
  · rintro (he | h)
    · have := none_mem_P_neChoices_L_star M
      rw [he] at this
      exact this.elim
    · rw [V_star, L_star] at h
      exact lift_injective h

/-! ## Target 4: the self-loop sees `V` through simulations and `L` through `hle` -/

/-- **4.** `y ∈ V M` iff some admittedness-preserving simulation of `star M` relates `⋆` to `y`. -/
theorem mem_V_iff_exists_sim (y : S) :
    y ∈ V M ↔ ∃ R : Option S → Option S → Prop,
      IsSim (star M) R ∧ AdmPres (star M) R ∧ R none (some y) := by
  constructor
  · intro hy
    refine ⟨fun a b => a = none ∧ ∃ v ∈ V M, b = some v, ?_, ?_, ⟨rfl, y, hy, rfl⟩⟩
    · rintro x _ ⟨rfl, v, hv, rfl⟩ _ c hc _ _
      cases c with
      | some c => exact hc.elim
      | none =>
        obtain ⟨-, c0, hc0, hr0⟩ := (P M).map_gfp.ge hv
        refine ⟨some c0, hc0, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨none, rfl, rfl, w, hr0 hw, rfl⟩
    · rintro _ _ ⟨rfl, v, hv, rfl⟩ _
      exact V_sub_adm M hv
  · rintro ⟨R, hR, ha, hy⟩
    let D : Set S := {s | R none (some s)}
    have hD : D ⊆ P M D := by
      intro s hs
      obtain ⟨c', hc', hsim⟩ := hR none (some s) hs trivial none trivial
        (Set.singleton_subset_iff.2 trivial) ⟨none, rfl⟩
      cases c' with
      | none => exact hc'.elim
      | some c =>
        refine ⟨ha _ _ hs trivial, c, hc', fun t ht => ?_⟩
        obtain ⟨x', hx', hR'⟩ := hsim (some t) ⟨t, ht, rfl⟩
        rw [Set.mem_singleton_iff.1 hx'] at hR'
        exact hR'
    exact (P M).le_gfp hD hy

/-- **4 (horizon side).** `hle (star M) ⋆ (some y)` iff `y ∈ L M`. -/
theorem hle_star_none_iff (y : S) : hle (star M) none (some y) ↔ y ∈ L M := by
  rw [mem_L_iff]
  simp only [hle, iter_star, some_mem_lift, none_mem_lift, true_imp_iff]

end HorizonSimulation
