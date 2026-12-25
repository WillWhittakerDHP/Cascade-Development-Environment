import CascadeMemory.Histories.Equivalence.JoiningAtCut
import CascadeMemory.Organization.Correspondence.JoinTranslation
import Mathlib.Tactic.TFAE

/-!
# Exchange with a carrier of the same value

Let `R` relate inputs to middles and `S` middles to outputs, and let `h` give each middle a value.  `Exchange h R`
asks of `S`, read from outputs to middles as `flip S`, that a chain through two middles with one value be carried by a
single middle with that same value; `MiddleExchange R h S` allows a carrier with another value.

* `Exchange` is middle exchange with the inputs refined by the value of the middle that they reach
  (`exchange_iff_inputs`), and implies middle exchange (`middleExchange_of_exchange`).  The converse fails, already for
  graphs of maps (`Assembly.Compatibility.KeyedImages.Examples.Parity.mixes_not_mixingClosed`).
* Required of every relation on the left, or of every one on the right, the two conditions agree: they are `RightSat`
  (`rightSat_tfae`) and `LeftSat` (`leftSat_tfae`).
* If a further attribute `o` of the middle is reported beside the outputs, right saturation says in addition that
  middles with one value have the same `o` as soon as one of them has an output (`rightSat_attribute_iff`).
-/

set_option autoImplicit false

namespace Cascade.Relational

open Organization.Correspondence.JoinTranslation (Exchange)

variable {α μ γ ν κ : Type}

theorem exchange_iff_inputs {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} :
    Exchange h R (flip S) ↔ MiddleExchange (fun (p : α × ν) m => R p.1 m ∧ h m = p.2) h S := by
  constructor
  · rintro H ⟨a, _⟩ c ⟨_, ⟨m, ⟨hR, rfl⟩, rfl⟩, m', he, hS⟩
    obtain ⟨n, e, hn, hc⟩ := H a c m m' hR hS he.symm
    exact ⟨n, ⟨hn, e⟩, hc⟩
  · intro H a c m m' hR hS he
    obtain ⟨n, ⟨hn, e⟩, hc⟩ := H (a, h m) c ⟨_, ⟨m, ⟨hR, rfl⟩, rfl⟩, m', he.symm, hS⟩
    exact ⟨n, e, hn, hc⟩

theorem middleExchange_of_exchange {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop}
    (H : Exchange h R (flip S)) : MiddleExchange R h S := by
  rintro a c ⟨_, ⟨m, hR, rfl⟩, m', he, hS⟩
  obtain ⟨n, -, hn, hc⟩ := H a c m m' hR hS he.symm
  exact ⟨n, hn, hc⟩

theorem rightSat_tfae {h : μ → ν} {S : μ → γ → Prop} :
    List.TFAE [RightSat h S,
      ∀ (α : Type) (R : α → μ → Prop), Exchange h R (flip S),
      ∀ (α : Type) (R : α → μ → Prop), MiddleExchange R h S] := by
  tfae_have 1 → 2 := fun H _ _ _ c m m' hR hS he => ⟨m, rfl, hR, H m m' c he hS⟩
  tfae_have 2 → 3 := fun H α R => middleExchange_of_exchange (H α R)
  tfae_have 3 → 1 := by
    intro H m m' c he hS
    obtain ⟨_, rfl, hc⟩ := H μ Eq m c ⟨h m, ⟨m, rfl, rfl⟩, m', he.symm, hS⟩
    exact hc
  tfae_finish

theorem leftSat_tfae {R : α → μ → Prop} {h : μ → ν} :
    List.TFAE [LeftSat R h,
      ∀ (γ : Type) (S : μ → γ → Prop), Exchange h R (flip S),
      ∀ (γ : Type) (S : μ → γ → Prop), MiddleExchange R h S] := by
  tfae_have 1 → 2 := fun H _ _ a _ m m' hR hS he => ⟨m', he.symm, H a m m' hR he, hS⟩
  tfae_have 2 → 3 := fun H γ S => middleExchange_of_exchange (H γ S)
  tfae_have 3 → 1 := Histories.Equivalence.middleExchange_forall_iff.1
  tfae_finish

theorem rightSat_attribute_iff {h : μ → ν} {S : μ → γ → Prop} (o : μ → κ) :
    RightSat h (fun m (c : κ × γ) => o m = c.1 ∧ S m c.2) ↔
      RightSat h S ∧ ∀ m m', h m = h m' → (∃ c, S m' c) → o m = o m' := by
  constructor
  · exact fun H => ⟨fun m m' c he hS => (H m m' (o m', c) he ⟨rfl, hS⟩).2,
      fun m m' he ⟨c, hS⟩ => (H m m' (o m', c) he ⟨rfl, hS⟩).1⟩
  · rintro ⟨H, ho⟩ m m' ⟨_, c⟩ he ⟨rfl, hS⟩
    exact ⟨ho m m' he ⟨c, hS⟩, H m m' c he hS⟩

end Cascade.Relational
