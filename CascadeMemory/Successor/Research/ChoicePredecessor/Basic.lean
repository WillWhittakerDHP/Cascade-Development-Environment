import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Lattice

/-!
# Choice systems: the one-step predecessor, its finite iterates and its greatest post-fixed point

A *choice system* has an admitted set `adm`, an enabling relation `en s c` saying that choice `c`
is available at state `s`, and a response set `resp s c`.  Its one-step predecessor is

  `P D = {s ∈ adm | ∃ c, en s c ∧ resp s c ⊆ D}`.

* `iter n`: the finite iterates `F₀ = adm`, `Fₙ₊₁ = P Fₙ` (a descending chain, `iter_antitone`).
* `L = ⋂ₙ Fₙ`: the states that survive every finite horizon.
* `V`: the greatest post-fixed point of `P` (`le_V`, `V_post`, `V_fixed`); it lies under the whole
  chain (`V_sub_iter`, `V_sub_L`), equals a stage at which the chain is stationary
  (`V_eq_iter_of_stable`), and equals `adm` exactly when `adm` is itself post-fixed
  (`adm_sub_P_iff`).

This module holds the construction and its order-theoretic facts only, and imports no commission's
file.  The systems studied in the tree are instances of it:

* `B3A08.Formation.viabChoice T` (a choice is an input together with an admitted successor; the
  response set is that successor alone): `P` is "admitted, with some input leading to an admitted
  condition of the set", `iter` is `n`-step formation, `V` is the viability kernel (`∃ x ∃ s'`);
* `B3A11.Critic.rviabChoice T` (a choice is an enabled input; the response set is every response to
  it): `V` is controller-input, nature-response viability (`∃ x ∀ s'`);
* the systems of `Research/HorizonSimulation` and `Research/AfterEveryFiniteHorizon.lean`.

When `V = L` (the finite-witness condition, finite bases of choices) is the subject of
`Research/ChoicePredecessor/FiniteWitness.lean`, where the construction was first written
(commission B040; hence the namespace).
-/

set_option autoImplicit false

namespace B040.ChoicePredecessor

/-- A choice-family system: admitted states, enabled choices, response set of each choice. -/
structure ChoiceSys (S C : Type) where
  adm : Set S
  en : S → C → Prop
  resp : S → C → Set S

variable {S C : Type} (M : ChoiceSys S C)

/-- The choice-family predecessor `P D = {s ∈ adm | ∃ c enabled, resp s c ⊆ D}`. -/
def P (D : Set S) : Set S := {s | s ∈ M.adm ∧ ∃ c, M.en s c ∧ M.resp s c ⊆ D}

/-- Iterates `F₀ = adm`, `Fₙ₊₁ = P Fₙ`. -/
def iter : ℕ → Set S
  | 0 => M.adm
  | n + 1 => P M (iter n)

/-- The finite-horizon limit `L = ⋂ₙ Fₙ`. -/
def L : Set S := ⋂ n, iter M n

/-- The greatest post-fixed point of `P` inside `adm`: union of `D ⊆ adm` with `D ⊆ P D`. -/
def V : Set S := ⋃₀ {D | D ⊆ M.adm ∧ D ⊆ P M D}

theorem P_mono {D D' : Set S} (h : D ⊆ D') : P M D ⊆ P M D' :=
  fun _ ⟨hs, c, hc, hr⟩ => ⟨hs, c, hc, hr.trans h⟩

theorem P_sub_adm (D : Set S) : P M D ⊆ M.adm := fun _ h => h.1

theorem iter_succ_sub : ∀ n, iter M (n + 1) ⊆ iter M n
  | 0 => P_sub_adm M _
  | n + 1 => P_mono M (iter_succ_sub n)

theorem iter_antitone : Antitone (iter M) := antitone_nat_of_succ_le (iter_succ_sub M)

theorem V_sub_adm : V M ⊆ M.adm := by
  rintro _ ⟨D, ⟨hDa, -⟩, hs⟩
  exact hDa hs

theorem le_V {D : Set S} (hD : D ⊆ P M D) : D ⊆ V M :=
  fun _ hs => ⟨D, ⟨fun _ ht => (hD ht).1, hD⟩, hs⟩

theorem V_post : V M ⊆ P M (V M) := by
  rintro _ ⟨D, ⟨-, hDP⟩, hs⟩
  exact P_mono M (le_V M hDP) (hDP hs)

theorem V_fixed : P M (V M) = V M :=
  Set.Subset.antisymm (le_V M (P_mono M (V_post M))) (V_post M)

theorem V_sub_iter : ∀ n, V M ⊆ iter M n
  | 0 => V_sub_adm M
  | n + 1 => (V_post M).trans (P_mono M (V_sub_iter n))

theorem V_sub_L : V M ⊆ L M := Set.subset_iInter (V_sub_iter M)

/-- **The stopping rule** (Saint-Pierre): once the chain is stationary, it is the kernel. -/
theorem V_eq_iter_of_stable {n : ℕ} (h : iter M (n + 1) = iter M n) : V M = iter M n :=
  (V_sub_iter M n).antisymm (le_V M fun _ hs => (h ▸ hs : _ ∈ iter M (n + 1)))

/-- **Admission is post-fixed exactly when it is its own kernel.** -/
theorem adm_sub_P_iff : M.adm ⊆ P M M.adm ↔ V M = M.adm :=
  ⟨fun h => (V_sub_adm M).antisymm (le_V M h), fun h => by
    have := V_post M
    rwa [h] at this⟩

end B040.ChoicePredecessor
