import Cascade.Assembly
import Cascade.Observation

/-!
# Exterior recovery of an inside target through an interface

In an assembled family (`Cascade.Assembly.PreSurgery`) the outside part is read and the target is a function of the
inside part.

* If the target is a function of the interface value, the outside part resolves it (`ext_resolves_of_iface`).
* Under amalgamation (`Cascade.Assembly.Amalg`) the converse holds (`ext_resolves_iff_iface`).
* Without amalgamation the outside part can resolve an inside target that the interface does not determine
  (`diag_ext_resolves_more`, on `Cascade.Assembly.diagS`, whose interface has one point).
-/

namespace Cascade.Observation.Views.InterfaceRecovery

open Cascade.Assembly Cascade.Observation

variable {M X Y I A : Type} {Γ : Set M}

theorem ext_resolves_of_iface (S : PreSurgery Γ X Y I) (q : X → A)
    (hq : ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → q (S.ins m) = q (S.ins m')) :
    Resolves Γ S.out (q ∘ S.ins) := by
  intro m hm m' hm' ho
  apply hq m hm m' hm'
  rw [S.compat m hm, S.compat m' hm', ho]

theorem ext_resolves_iff_iface (S : PreSurgery Γ X Y I) (hA : Amalg S) (q : X → A) :
    Resolves Γ S.out (q ∘ S.ins) ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → q (S.ins m) = q (S.ins m') := by
  refine ⟨fun h m hm m' hm' hι => ?_, ext_resolves_of_iface S q⟩
  have he : S.ι (S.ins m) = S.κ (S.out m') := hι.trans (S.compat m' hm')
  obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
  have := h m'' hm'' m' hm' e2
  simp only [Function.comp] at this
  rw [← e1]; exact this

theorem diag_ext_resolves_more :
    Resolves diag diagS.out (id ∘ diagS.ins) ∧
      ¬ (∀ m ∈ diag, ∀ m' ∈ diag, diagS.ι (diagS.ins m) = diagS.ι (diagS.ins m') →
          diagS.ins m = diagS.ins m') ∧
      ¬ Amalg diagS := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ (hab : a = b) ⟨a', b'⟩ (hab' : a' = b') (h : b = b')
    simp only [diagS, Function.comp, id]
    rw [hab, hab', h]
  · intro h
    have := h (true, true) rfl (false, false) rfl rfl
    simp [diagS] at this
  · intro hA
    obtain ⟨m, hm, e1, e2⟩ := hA (true, true) rfl (false, false) rfl rfl
    have hm' : m.1 = m.2 := hm
    simp only [diagS] at e1 e2
    rw [e1, e2] at hm'
    exact absurd hm' (by decide)

end Cascade.Observation.Views.InterfaceRecovery
