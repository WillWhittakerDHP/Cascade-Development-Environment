import CascadeMemory.ChoiceSystem.Simulation.Basic
import CascadeMemory.ChoiceSystem.Predecessor.Limits

/-!
# Finitely many choices up to the horizon preorder

`V = L` exactly when at each state of `L` finitely many enabled choices serve for all of them, where
`b` serves for `c` if every response to `b` lies above some response to `c` in the horizon preorder.
For `V = L` it is enough that finitely many choices serve in this sense with a relation contained in `hle M`
in its place; by `sim_le_hle` a simulation that preserves admittedness is one, when no enabled choice has
an empty response set.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

variable {S C : Type} (M : ChoiceSys S C)

theorem V_eq_L_iff_finite_basis_hle : V M = L M ↔ ∀ s ∈ L M, ∃ B : Finset C, (∀ b ∈ B, M.en s b) ∧
    ∀ c, M.en s c → ∃ b ∈ B, ∀ y ∈ M.resp s b, ∃ x ∈ M.resp s c, hle M x y := by
  classical
  rw [V_eq_L_iff]
  constructor
  · intro h s hs
    obtain ⟨-, c₀, hc₀, hr⟩ := h hs
    by_cases he : ∃ c, M.en s c ∧ M.resp s c = ∅
    · obtain ⟨c, hc, he⟩ := he
      exact ⟨{c}, by simpa, fun _ _ => ⟨c, by simp, by simp [he]⟩⟩
    · refine ⟨{c₀}, by simpa, fun c hc => ⟨c₀, by simp, fun y hy => ?_⟩⟩
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 fun e => he ⟨c, hc, e⟩
      exact ⟨x, hx, hle_of_mem_L M (hr hy)⟩
  · intro h s hs
    obtain ⟨B, hB, hb⟩ := h s hs
    have hn : ∀ n, ∃ b ∈ B, M.resp s b ⊆ iter M n := fun n => by
      obtain ⟨-, c, hc, hr⟩ := (mem_L_iff M).1 hs (n + 1)
      obtain ⟨b, hbB, hbc⟩ := hb c hc
      exact ⟨b, hbB, fun y hy => let ⟨x, hx, hxy⟩ := hbc y hy; hxy n (hr hx)⟩
    choose f hfB hf using hn
    obtain ⟨b, hbinf⟩ := Finite.exists_infinite_fiber fun n => (⟨f n, hfB n⟩ : B)
    refine ⟨L_sub_adm M hs, b, hB b b.2, fun y hy => (mem_L_iff M).2 fun n => ?_⟩
    obtain ⟨m, hm, hnm⟩ := (Set.infinite_coe_iff.1 hbinf).exists_gt n
    have e : f m = b := congrArg Subtype.val hm
    exact iter_antitone M hnm.le (hf m (e ▸ hy))

end Cascade.ChoiceSystem.Simulation
