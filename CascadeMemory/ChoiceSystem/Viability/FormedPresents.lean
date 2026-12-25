import Cascade.Assembly
import CascadeMemory.ChoiceSystem.Predecessor.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Admitted conditions, formed presents and viability

A relational system `Sys` has a set `adm` of admitted conditions and a step relation indexed by inputs.  A *formed
present* at an input `x` is an admitted condition with an admitted response at `x` (`formedTo T T.adm x`).

There are four kernels, according to whether the input and the response are quantified by `∃` or `∀`:
`V (viabChoice T)` (some input, some response: the viability kernel), `Inv T` (every input, some response: the
discriminating kernel, Cardaliaguet), `AInv T` (every input, every response: Aubin's invariance kernel) and
`V (rviabChoice T)` (some input, every response; `ChoiceSystem/Viability/Robust.lean`).

`viabChoice T` reads the system as a choice system (`ChoiceSystem/Predecessor/Basic.lean`), whose general theorems, in
the namespace `Cascade.ChoiceSystem.Predecessor`, then apply:

* `P (viabChoice T) K` is the set of admitted conditions with some input leading to an admitted condition of `K`
  (`mem_P_viabChoice_iff`).
* `iter (viabChoice T) n` is the set of conditions that can respond admissibly `n` times in succession: `iter 0 = adm`,
  and `iter (n + 1)` asks for a response into `iter n` (`mem_iter_viabChoice_succ_iff`).  `iter 1` is the union over
  the inputs of the formed presents (`iter_succ_eq_iUnion_formedTo`).
* `D ⊆ P D` says that `D ⊆ adm` and that every member of `D` has a response inside `D`, so that `D` is a viability
  domain (`subset_P_viabChoice_iff`).  `V (viabChoice T)` is the largest one: it is Mathlib's `OrderHom.gfp` of `P`.
* The kernel lies in every `iter n` (`V_sub_iter`) and equals `iter n` once `iter (n + 1) = iter n`
  (`V_eq_iter_of_stable`, Saint-Pierre's stopping rule).  When every condition of the intersection of the `iter n` has
  finitely many admitted successors, the kernel is that intersection (`viab_eq_iInter_of_finiteSucc`); in general it
  is not (`Examples.InfiniteBranching.viab_ne_iInter`).

If there is an input, `Inv T ⊆ V (viabChoice T)` (`inv_sub_viab`), and the inclusion can be strict (`kernel_order` in
`ChoiceSystem/Viability/KernelOrder.lean`).

The examples are finite systems.  `field_changes`: with one deadlocked admitted condition, the question which
condition obtains has two values over the admitted conditions and one over the formed presents.
`passive_viable`: when each condition steps to itself, every condition is viable.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability.FormedPresents

open Cascade.Answer
open Predecessor

variable {S X : Type}

/-- A relational system: the admitted conditions and an input-indexed step relation.  `step s x s'` says that `s'` is an
enabled response to the input `x` at `s`, not that it occurs. -/
structure Sys (S X : Type) where
  adm : Set S
  step : S → X → S → Prop

variable (T : Sys S X)

/-- Admitted, with a response at input `x` into `K`.  `formedTo T T.adm x` asks for an admitted response;
`formedTo T Set.univ x` asks only for an enabled one. -/
def formedTo (K : Set S) (x : X) : Set S := {s | s ∈ T.adm ∧ ∃ s', T.step s x s' ∧ s' ∈ K}

/-- The system as a choice system: a choice at `s` is an input together with an admitted successor on
it; its response set is that successor alone. -/
def viabChoice : ChoiceSys S (X × S) where
  adm := T.adm
  en s c := T.step s c.1 c.2 ∧ c.2 ∈ T.adm
  resp _ c := {c.2}

/-- Admitted successor states of `s`, over all inputs. -/
def _root_.Cascade.ChoiceSystem.Viability.succSet (s : S) : Set S := {t | t ∈ T.adm ∧ ∃ x, T.step s x t}

/-- Admitted, with every input admitting a response into `K`. -/
def preAll (K : Set S) : Set S := {s | s ∈ T.adm ∧ ∀ x, ∃ s', T.step s x s' ∧ s' ∈ K}

/-- A discriminating domain: every member has, to every input, some response inside. -/
def InvDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∀ x, ∃ s', T.step s x s' ∧ s' ∈ D

/-- The discriminating kernel: the union of the discriminating domains. -/
def Inv : Set S := ⋃₀ {D | InvDomain T D}

theorem mem_P_viabChoice_iff {K : Set S} {s : S} :
    s ∈ P (viabChoice T) K ↔ s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ T.adm ∧ s' ∈ K := by
  constructor
  · rintro ⟨hs, ⟨x, t⟩, ⟨hst, ht⟩, hr⟩
    exact ⟨hs, x, t, hst, ht, hr rfl⟩
  · rintro ⟨hs, x, t, hst, ht, htK⟩
    exact ⟨hs, (x, t), ⟨hst, ht⟩, Set.singleton_subset_iff.2 htK⟩

theorem mem_iter_viabChoice_succ_iff {n : ℕ} {s : S} :
    s ∈ iter (viabChoice T) (n + 1) ↔
      s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ iter (viabChoice T) n := by
  show s ∈ P (viabChoice T) (iter (viabChoice T) n) ↔ _
  rw [mem_P_viabChoice_iff]
  exact ⟨fun ⟨hs, x, t, hst, _, ht⟩ => ⟨hs, x, t, hst, ht⟩,
    fun ⟨hs, x, t, hst, ht⟩ => ⟨hs, x, t, hst, iter_antitone _ (Nat.zero_le n) ht, ht⟩⟩

theorem subset_P_viabChoice_iff {D : Set S} :
    D ⊆ P (viabChoice T) D ↔ D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x s', T.step s x s' ∧ s' ∈ D := by
  constructor
  · intro h
    refine ⟨fun s hs => (h hs).1, fun s hs => ?_⟩
    obtain ⟨-, x, t, hst, -, ht⟩ := (mem_P_viabChoice_iff T).1 (h hs)
    exact ⟨x, t, hst, ht⟩
  · rintro ⟨hD, h⟩ s hs
    obtain ⟨x, t, hst, ht⟩ := h s hs
    exact (mem_P_viabChoice_iff T).2 ⟨hD hs, x, t, hst, hD ht, ht⟩

theorem exists_step_of_mem_V {s : S} (hs : s ∈ V (viabChoice T)) :
    ∃ x s', T.step s x s' ∧ s' ∈ V (viabChoice T) :=
  ((subset_P_viabChoice_iff T).1 (OrderHom.map_gfp _).ge).2 s hs

/-! ### The discriminating and the invariance kernel -/

theorem inv_domain : InvDomain T (Inv T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩ x
    obtain ⟨s', h, h'⟩ := hD.2 s hs x
    exact ⟨s', h, D, hD, h'⟩

theorem inv_sub_viab [Nonempty X] : Inv T ⊆ V (viabChoice T) := by
  apply OrderHom.le_gfp
  refine (subset_P_viabChoice_iff T).2 ⟨(inv_domain T).1, fun s hs => ?_⟩
  obtain ⟨s', h, h'⟩ := (inv_domain T).2 s hs (Classical.arbitrary X)
  exact ⟨_, s', h, h'⟩

/-- An invariance domain: every response to every input stays inside. -/
def AInvDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∀ x s', T.step s x s' → s' ∈ D

def AInv : Set S := ⋃₀ {D | AInvDomain T D}

theorem ainv_domain : AInvDomain T (AInv T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩ x s' h
    exact ⟨D, hD, hD.2 s hs x s' h⟩

/-! ## Examples -/

namespace Examples.AdmittedConditions

/-- One input; `true` steps to itself, and `false` is admitted but has no response. -/
def T₁ : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s = true ∧ s' = true⟩

theorem formed_eq : formedTo T₁ T₁.adm () = {true} := by
  ext s; cases s <;> simp [formedTo, T₁]

theorem viab_eq : V (viabChoice T₁) = {true} := by
  apply Set.Subset.antisymm
  · intro s hs
    obtain ⟨_, _, h, _⟩ := exists_step_of_mem_V T₁ hs
    simpa using h.1
  · intro s hs
    rw [Set.mem_singleton_iff.1 hs]
    exact OrderHom.le_gfp _ ((subset_P_viabChoice_iff T₁ (D := {true})).2
      ⟨by simp [T₁], fun s hs => ⟨(), true, ⟨hs, rfl⟩, rfl⟩⟩) rfl

theorem field_changes :
    Field T₁.adm id = {true, false} ∧ Field (formedTo T₁ T₁.adm ()) id = {true} := by
  constructor
  · ext b; cases b <;> simp [Field, T₁]
  · rw [formed_eq]; simp [Field]

/-- Each condition has itself as its only response. -/
def T₄ : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s' = s⟩

/-- The alternating system: each condition's only response is to the other condition. -/
def T₅ : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s' = !s⟩

theorem passive_viable : V (viabChoice T₄) = Set.univ :=
  Set.eq_univ_of_forall fun s => OrderHom.le_gfp _ ((subset_P_viabChoice_iff T₄ (D := Set.univ)).2
    ⟨fun _ _ => trivial, fun s _ => ⟨(), s, rfl, trivial⟩⟩) trivial

end Examples.AdmittedConditions

end Cascade.ChoiceSystem.Viability.FormedPresents
