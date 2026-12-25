import Organization.Lift
import Mathlib.Data.Fin.VecNotation

/-!
# Chains of covering steps between regions

`Organization.Lift.Cov R U V` says that every member of `U` has an `R`-step to a member of `V`, and `CovR R U V` that
every member of `V` is entered from a member of `U`.  A chain of steps of either kind gives a relation of the same kind
between its ends for the reach of `R` (`cov_rtc_of_chain`, `covR_rtc_of_chain`).  The converse fails, even for regions
that partition the points: the members of a region can reach the same region through different regions
(`cov_rtc_not_chain`).

When regions `J` are made of regions `I`, a covering step of covering steps is a covering step between the unions
(`cov_comp_of_cov_cov`), and not conversely (`cov_comp_not_cov_cov`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Organization.Lift.CoverChains

open _root_.Organization.Lift Relation

variable {X G H : Type} {R : X → X → Prop}

theorem cov_rtc_of_chain {U V : Set X} (h : ReflTransGen (Cov R) U V) : Cov (ReflTransGen R) U V := by
  induction h with
  | refl => exact fun a ha => ⟨a, ha, .refl⟩
  | tail _ s ih =>
    intro a ha
    obtain ⟨b, hb, h⟩ := ih a ha
    obtain ⟨c, hc, h'⟩ := s b hb
    exact ⟨c, hc, h.tail h'⟩

theorem covR_rtc_of_chain {U V : Set X} (h : ReflTransGen (CovR R) U V) : CovR (ReflTransGen R) U V :=
  fun c hc => (cov_rtc_of_chain (R := conv R) h.swap c hc).imp fun _ h => ⟨h.1, h.2.swap⟩

theorem cov_rtc_not_chain :
    let f : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]
    let R : Fin 5 → Fin 5 → Prop := fun x y => (x, y) ∈ [(0, 2), (1, 3), (2, 4), (3, 4)]
    Cov (ReflTransGen R) (f ⁻¹' {0}) (f ⁻¹' {3}) ∧
      ¬ ReflTransGen (fun g k => Cov R (f ⁻¹' {g}) (f ⁻¹' {k})) 0 3 := by
  intro f R
  constructor
  · intro a ha
    obtain rfl | rfl := (by decide : ∀ a, f a = 0 → a = 0 ∨ a = 1) a ha
    · exact ⟨4, rfl, (ReflTransGen.single (by decide : R 0 2)).tail (by decide : R 2 4)⟩
    · exact ⟨4, rfl, (ReflTransGen.single (by decide : R 1 3)).tail (by decide : R 3 4)⟩
  · intro h
    obtain h | ⟨k, h, -⟩ := h.cases_head
    · exact absurd h (by decide)
    · exact (by decide : ∀ k, ¬ ∀ a, f a = 0 → ∃ b, f b = k ∧ R a b) k h

theorem cov_comp_of_cov_cov {I : X → G → Prop} {J : G → H → Prop} {k l : H}
    (h : Cov (fun g g' => Cov R {x | I x g} {x | I x g'}) {g | J g k} {g | J g l}) :
    Cov R {x | Comp I J x k} {x | Comp I J x l} := by
  rintro x ⟨g, hx, hg⟩
  obtain ⟨g', hg', h⟩ := h g hg
  obtain ⟨y, hy, h⟩ := h x hx
  exact ⟨y, ⟨g', hy, hg'⟩, h⟩

theorem cov_comp_not_cov_cov :
    let I : Fin 4 → Fin 3 → Prop := fun x g => (![0, 0, 1, 2] : Fin 4 → Fin 3) x = g
    let J : Fin 3 → Fin 2 → Prop := fun g k => (![0, 1, 1] : Fin 3 → Fin 2) g = k
    let R : Fin 4 → Fin 4 → Prop := fun x y => (x, y) ∈ [(0, 2), (1, 3)]
    Cov R {x | Comp I J x 0} {x | Comp I J x 1} ∧
      ¬ Cov (fun g g' => Cov R {x | I x g} {x | I x g'}) {g | J g 0} {g | J g 1} := by
  simp only [Cov, Comp, Set.mem_setOf_eq]
  decide

end Cascade.Organization.Lift.CoverChains
