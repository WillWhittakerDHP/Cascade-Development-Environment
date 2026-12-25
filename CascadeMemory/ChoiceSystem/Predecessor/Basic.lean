import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Lattice
import Mathlib.Order.FixedPoints

/-!
# Choice systems: the one-step predecessor, its finite iterates and its greatest post-fixed point

A *choice system* has an admitted set `adm`, an enabling relation `en s c` saying that choice `c`
is available at state `s`, and a response set `resp s c`.  Its one-step predecessor is

  `P D = {s ∈ adm | ∃ c, en s c ∧ resp s c ⊆ D}`.

* `iter n`: the finite iterates `F₀ = adm`, `Fₙ₊₁ = P Fₙ` (a descending chain, `iter_antitone`).
* `L = ⋂ₙ Fₙ`: the states that survive every finite horizon.
* `V`: the greatest post-fixed point of `P`, which is Mathlib's `OrderHom.gfp (P M)`; that it is the
  largest post-fixed set, is post-fixed and is a fixed point are `OrderHom.le_gfp`,
  `(P M).map_gfp.ge` and `OrderHom.map_gfp`.  It lies under the whole chain (`V_sub_iter`, `V_sub_L`),
  equals a stage at which the chain is stationary (`V_eq_iter_of_stable`, Saint-Pierre's stopping
  rule), and equals `adm` exactly when `adm` is itself post-fixed (`adm_sub_P_iff`).
* A map `d` of states whose preimage commutes with the two predecessors carries the kernel back to the kernel
  (`V_eq_preimage_of_comm`) and, if it also carries admission back, every horizon and their limit
  (`iter_eq_preimage`, `L_eq_preimage`).  It commutes when admission agrees and the choices match forth and
  back (`P_preimage`).

Instances:

* `Cascade.ChoiceSystem.Viability.FormedPresents.viabChoice T` (a choice is an input together with
  an admitted successor; the response set is that successor alone): `P` is "admitted, with some
  input leading to an admitted condition of the set", `iter` is `n`-step formation, `V` is the
  viability kernel (`∃ x ∃ s'`);
* `Cascade.ChoiceSystem.Viability.rviabChoice T` (a choice is an enabled input; the response set is
  every response to it): `V` is controller-input, nature-response viability (`∃ x ∀ s'`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

/-- A choice-family system: admitted states, enabled choices, response set of each choice. -/
structure ChoiceSys (S C : Type) where
  adm : Set S
  en : S → C → Prop
  resp : S → C → Set S

variable {S C : Type} (M : ChoiceSys S C)

/-- The choice-family predecessor `P D = {s ∈ adm | ∃ c enabled, resp s c ⊆ D}`, as a monotone map
of sets (monotonicity is `(P M).mono`). -/
def P : Set S →o Set S where
  toFun D := {s | s ∈ M.adm ∧ ∃ c, M.en s c ∧ M.resp s c ⊆ D}
  monotone' _ _ h _ := fun ⟨hs, c, hc, hr⟩ => ⟨hs, c, hc, hr.trans h⟩

/-- Iterates `F₀ = adm`, `Fₙ₊₁ = P Fₙ`. -/
def iter : ℕ → Set S
  | 0 => M.adm
  | n + 1 => P M (iter n)

/-- The finite-horizon limit `L = ⋂ₙ Fₙ`. -/
def L : Set S := ⋂ n, iter M n

/-- The greatest post-fixed point of `P`: Mathlib's greatest fixed point of the monotone map `P M`
(the union of the sets `D ⊆ P D`; such a set lies in `adm` because `P D ⊆ adm`). -/
def V : Set S := OrderHom.gfp (P M)

theorem P_sub_adm (D : Set S) : P M D ⊆ M.adm := fun _ h => h.1

theorem iter_succ_sub : ∀ n, iter M (n + 1) ⊆ iter M n
  | 0 => P_sub_adm M _
  | n + 1 => (P M).mono (iter_succ_sub n)

theorem iter_antitone : Antitone (iter M) := antitone_nat_of_succ_le (iter_succ_sub M)

theorem V_sub_adm : V M ⊆ M.adm := (P M).map_gfp.ge.trans (P_sub_adm M _)

theorem V_sub_iter : ∀ n, V M ⊆ iter M n
  | 0 => V_sub_adm M
  | n + 1 => (P M).map_gfp.ge.trans ((P M).mono (V_sub_iter n))

theorem V_sub_L : V M ⊆ L M := Set.subset_iInter (V_sub_iter M)

theorem V_eq_iter_of_stable {n : ℕ} (h : iter M (n + 1) = iter M n) : V M = iter M n :=
  (V_sub_iter M n).antisymm ((P M).le_gfp fun _ hs => (h ▸ hs : _ ∈ iter M (n + 1)))

theorem adm_sub_P_iff : M.adm ⊆ P M M.adm ↔ V M = M.adm :=
  ⟨fun h => (V_sub_adm M).antisymm ((P M).le_gfp h), fun h => by
    have : V M ⊆ P M (V M) := (P M).map_gfp.ge
    rwa [h] at this⟩

section Preimage

variable {M} {T D : Type} {N : ChoiceSys T D}

theorem P_preimage (d : S → T) (hadm : ∀ s, s ∈ M.adm ↔ d s ∈ N.adm)
    (forth : ∀ s ∈ M.adm, ∀ c, M.en s c → ∃ c', N.en (d s) c' ∧ N.resp (d s) c' ⊆ d '' M.resp s c)
    (back : ∀ s ∈ M.adm, ∀ c', N.en (d s) c' → ∃ c, M.en s c ∧ d '' M.resp s c ⊆ N.resp (d s) c')
    (A : Set T) : P M (d ⁻¹' A) = d ⁻¹' P N A := by
  ext s
  constructor
  · rintro ⟨ha, c, hc, hr⟩
    obtain ⟨c', hc', h⟩ := forth s ha c hc
    exact ⟨(hadm s).1 ha, c', hc', h.trans (Set.image_subset_iff.2 hr)⟩
  · rintro ⟨ha, c', hc', hr⟩
    obtain ⟨c, hc, h⟩ := back s ((hadm s).2 ha) c' hc'
    exact ⟨(hadm s).2 ha, c, hc, Set.image_subset_iff.1 (h.trans hr)⟩

theorem iter_eq_preimage (d : S → T) (ha : M.adm = d ⁻¹' N.adm)
    (h : ∀ A, P M (d ⁻¹' A) = d ⁻¹' P N A) (n : ℕ) : iter M n = d ⁻¹' iter N n := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [iter, ih, h]; rfl

theorem L_eq_preimage (d : S → T) (ha : M.adm = d ⁻¹' N.adm)
    (h : ∀ A, P M (d ⁻¹' A) = d ⁻¹' P N A) : L M = d ⁻¹' L N := by
  simp only [L, Set.preimage_iInter, iter_eq_preimage d ha h]

theorem V_eq_preimage_of_comm (d : S → T) (h : ∀ A, P M (d ⁻¹' A) = d ⁻¹' P N A) :
    V M = d ⁻¹' V N := by
  refine Set.Subset.antisymm (Set.image_subset_iff.1 ((P N).le_gfp ?_)) ((P M).le_gfp ?_)
  · refine Set.image_subset_iff.2 ((P M).map_gfp.ge.trans ?_)
    rw [← h]
    exact (P M).mono (Set.subset_preimage_image _ _)
  · change _ ⊆ P M _
    rw [h]
    exact Set.preimage_mono (P N).map_gfp.ge

end Preimage

end Cascade.ChoiceSystem.Predecessor
