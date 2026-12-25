import CascadeMemory.Form.Graph.Certificates.CutsAndBundles
import Cascade.Excursion

/-!
# Forced exits, and separation in both directions

A route that gets out of a set whose only exit is `D` passes `D` (`reach_forced_exit`). Both the reached outside vertex
and the exit condition are needed (`forced_exit_premises_needed`). A sealed split with no interface vertex separates
its two sides along steps taken in either direction (`sealed_iff_of_eqvGen`), where a cut closed under forward steps
separates one way only (`forward_closed_one_way`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation
open Cascade.Excursion.Confinement (NoExit)

variable {V : Type*} {R : V → V → Prop}

theorem reach_forced_exit {U : Set V} {D s b : V} (hD : ∀ x y, x ∈ U → R x y → y ∉ U → y = D)
    (hs : s ∈ U) (hb : b ∉ U) (h : ReflTransGen R s b) : ReflTransGen R s D := by
  by_contra hn
  exact hb (NoExit.mem (U := {y | y ∈ U ∧ ReflTransGen R s y}) (fun x y hx e =>
    ⟨by_contra fun hy => hn (hD x y hx.1 e hy ▸ hx.2.tail e), hx.2.tail e⟩) ⟨hs, .refl⟩ h).1

theorem forced_exit_premises_needed :
    ((∀ x y : Fin 3, x ∈ ({0} : Set (Fin 3)) → False → y ∉ ({0} : Set (Fin 3)) → y = 2) ∧
        ¬ ReflTransGen (fun _ _ : Fin 3 => False) 0 2) ∧
      (∃ b ∉ ({0} : Set (Fin 3)), ReflTransGen (fun x y : Fin 3 => x = 0 ∧ y = 1) 0 b) ∧
        ¬ ReflTransGen (fun x y : Fin 3 => x = 0 ∧ y = 1) 0 2 := by
  refine ⟨⟨fun _ _ _ h => h.elim, fun h => ?_⟩, ⟨1, by simp, .single ⟨rfl, rfl⟩⟩, fun h => ?_⟩
  · exact absurd (NoExit.mem (U := {v | v = 0}) (fun _ _ _ h => h.elim) rfl h) (by decide : ¬ (2 : Fin 3) = 0)
  · exact NoExit.mem (U := {v | v ≠ 2}) (fun _ _ _ ⟨_, h⟩ => h ▸ (by decide : (1 : Fin 3) ≠ 2))
      (by decide : (0 : Fin 3) ≠ 2) h rfl

theorem sealed_iff_of_eqvGen {V : Type} {R : V → V → Prop} {In : V → Prop}
    (h : Excursion.Sealed R In fun _ => False) {a b : V} (hab : EqvGen R a b) : In a ↔ In b := by
  induction hab with
  | rel x y e => exact ⟨fun hx => (h.fwd x y e hx).resolve_right id, fun hy => (h.bwd x y e hy).resolve_right id⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem forward_closed_one_way :
    (∀ x y : Bool, x = false ∧ y = true → x ∈ ({true} : Set Bool) → y ∈ ({true} : Set Bool)) ∧
      ReflTransGen (fun x y : Bool => x = false ∧ y = true) false true :=
  ⟨fun _ _ h _ => h.2, .single ⟨rfl, rfl⟩⟩

end Cascade.Form.Graph.Certificates.CutsAndBundles
