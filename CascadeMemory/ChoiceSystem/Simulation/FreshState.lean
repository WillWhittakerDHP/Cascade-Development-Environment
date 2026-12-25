import CascadeMemory.ChoiceSystem.Simulation.Basic

/-!
# Adjoining a fresh state

`adjoin M r` adds to `M` one fresh admitted state `none` with exactly one enabled choice `none`,
whose response set is `r`; original states `some s` keep their choices `some c` and responses
`some '' resp s c`; there are no other enabled choices.  `star M = adjoin M {none}` is the
adjoined self-loop `⋆`; `vac M = adjoin M ∅` adjoins a state whose only choice has no response.

* `iter_adjoin`, `L_adjoin`, `V_adjoin`: for `r ⊆ {none}`, the stages, `L` and `V` of the
  extension are those of `M` (under `some`) with `none` added.  On the states of `M` the two
  predecessors agree whatever `r` is (`P_adjoin_some`).
* `V_eq_L_iff_star_isSim`: `V M = L M ↔ hle (star M)` is a simulation; no hypothesis.
* `V_eq_L_iff_star_isSimStay`: the same with a choice that has no response read as staying put (`IsSimStay`).
* `isSim_star_iff`: the simulations of `star M` from `none` alone that preserve admittedness are the
  post-fixed sets of `P M`.
* `mem_V_iff_exists_sim`: `y ∈ V M` iff some admittedness-preserving simulation of `star M`
  relates `none` to `some y`; no hypothesis.
* `hle_star_none_iff`: `hle (star M) none (some y) ↔ y ∈ L M`.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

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

theorem lift_injective {D E : Set S} (h : lift D = lift E) : D = E := by
  ext s
  rw [← some_mem_lift, ← some_mem_lift (D := E), h]

theorem eq_lift {A : Set (Option S)} (h : none ∈ A) : A = lift (some ⁻¹' A) := by
  ext (_ | s) <;> simp [h]

theorem P_adjoin_some (r A : Set (Option S)) : P M (some ⁻¹' A) = some ⁻¹' P (adjoin M r) A :=
  P_preimage some (fun _ => Iff.rfl) (fun _ _ c hc => ⟨some c, hc, subset_rfl⟩)
    (fun _ _ c' hc' => by obtain _ | c := c'; exacts [hc'.elim, ⟨c, hc', subset_rfl⟩]) A

theorem V_adjoin {r : Set (Option S)} (hr : r ⊆ {none}) : V (adjoin M r) = lift (V M) := by
  rw [V_eq_preimage_of_comm some (P_adjoin_some M r)]
  exact eq_lift ((P (adjoin M r)).le_gfp (a := {none})
    (by rintro _ rfl; exact ⟨trivial, none, trivial, hr⟩) rfl)

theorem iter_adjoin {r : Set (Option S)} (hr : r ⊆ {none}) (n : ℕ) :
    iter (adjoin M r) n = lift (iter M n) := by
  rw [iter_eq_preimage some rfl (P_adjoin_some M r) n]
  exact eq_lift (V_sub_iter _ n (V_adjoin M hr ▸ none_mem_lift _))

theorem L_adjoin {r : Set (Option S)} (hr : r ⊆ {none}) : L (adjoin M r) = lift (L M) := by
  rw [L_eq_preimage some rfl (P_adjoin_some M r)]
  exact eq_lift (V_sub_L _ (V_adjoin M hr ▸ none_mem_lift _))

theorem iter_star (n : ℕ) : iter (star M) n = lift (iter M n) :=
  iter_adjoin M (subset_refl _) n

theorem L_star : L (star M) = lift (L M) := L_adjoin M (subset_refl _)

theorem V_star : V (star M) = lift (V M) := V_adjoin M (subset_refl _)

/-! ## `V = L` iff the horizon preorder of the self-loop extension is a simulation -/

theorem none_mem_P_neChoices_L_star :
    (none : Option S) ∈ P (neChoices (star M)) (L (star M)) := by
  refine ⟨trivial, none, ⟨trivial, ⟨none, rfl⟩⟩, ?_⟩
  rw [L_star]
  exact Set.singleton_subset_iff.2 (none_mem_lift _)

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

theorem V_eq_L_iff_star_isSimStay : V M = L M ↔ IsSimStay (star M) (hle (star M)) := by
  refine ⟨fun h => ⟨(V_eq_L_iff_star_isSim M).1 h, fun x y hxy hx c hc he => ?_⟩,
    fun h => (V_eq_L_iff_star_isSim M).2 h.1⟩
  have hV : V (star M) = L (star M) := by rw [V_star, L_star, h]
  have hxV : x ∈ V (star M) := (P (star M)).map_gfp.le
    ⟨hx, c, hc, he.symm ▸ Set.empty_subset _⟩
  obtain ⟨-, c', hc', hr⟩ := (P (star M)).map_gfp.ge (hV ▸ mem_L_of_hle _ (hV ▸ hxV) hxy : y ∈ V (star M))
  exact ⟨c', hc', fun y' hy' => hle_of_mem_L _ (hV ▸ hr hy')⟩

/-! ## The self-loop sees `V` through simulations and `L` through `hle` -/

theorem sim_star_section {R : Option S → Option S → Prop} (hR : IsSim (star M) R)
    (ha : AdmPres (star M) R) : {s | R none (some s)} ⊆ P M {s | R none (some s)} := by
  intro s hs
  obtain ⟨_ | c, hc, h⟩ := hR none (some s) hs trivial none trivial
    (Set.singleton_subset_iff.2 trivial) ⟨none, rfl⟩
  · exact hc.elim
  · refine ⟨ha _ _ hs trivial, c, hc, fun t ht => ?_⟩
    obtain ⟨_, rfl, h⟩ := h (some t) ⟨t, ht, rfl⟩
    exact h

theorem isSim_star_iff (D : Set S) :
    (IsSim (star M) (fun a b => a = none ∧ ∃ v ∈ D, b = some v) ∧
      AdmPres (star M) fun a b => a = none ∧ ∃ v ∈ D, b = some v) ↔ D ⊆ P M D := by
  refine ⟨fun h => by simpa using sim_star_section M h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · rintro _ _ ⟨rfl, v, hv, rfl⟩ _ (_ | c) hc _ _
    · obtain ⟨-, c, hc, hr⟩ := h hv
      refine ⟨some c, hc, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨none, rfl, rfl, w, hr hw, rfl⟩
    · exact hc.elim
  · rintro _ _ ⟨rfl, v, hv, rfl⟩ _
    exact (h hv).1

theorem mem_V_iff_exists_sim (y : S) :
    y ∈ V M ↔ ∃ R : Option S → Option S → Prop,
      IsSim (star M) R ∧ AdmPres (star M) R ∧ R none (some y) :=
  ⟨fun hy => let ⟨h, h'⟩ := (isSim_star_iff M (V M)).2 (P M).map_gfp.ge; ⟨_, h, h', rfl, y, hy, rfl⟩,
    fun ⟨_, h, h', hy⟩ => (P M).le_gfp (sim_star_section M h h') hy⟩

theorem hle_star_none_iff (y : S) : hle (star M) none (some y) ↔ y ∈ L M := by
  rw [mem_L_iff]
  simp only [hle, iter_star, some_mem_lift, none_mem_lift, true_imp_iff]

end Cascade.ChoiceSystem.Simulation
