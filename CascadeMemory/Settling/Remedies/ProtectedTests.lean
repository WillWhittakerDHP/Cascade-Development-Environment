import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Settling.Remedies.ChangingAccess
import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# Settling with tests that must be safe at every live case

`safe i x` says that test `i` does no harm in case `x`.  A test may be performed when it is safe at every case still
live, so a reading that excludes cases can admit tests that were not admitted before.  This is access that changes with
the readings (`SettleableFrom`), and the state is the set of live cases.  A test here only reports: it changes neither
the case nor which tests are safe in it.

More generally let the accessible tests `acc K` depend on the set `K` of live cases, and let no test be lost when cases
are excluded (`Antitone acc`).  Suppose the response type is nonempty, and either `Γ` has at most `n + 1` cases, or at
most `n` tests tell apart some two cases of `Γ` while accessible when only those two are live.  Then `Γ` is settleable
within `n` readings iff every nonempty part `Δ` of `Γ` that no test of `acc Δ` splits has a common acceptable response
(`settleableFrom_cell_iff`; for safe tests, `settleableSafely_iff`).  Without the bound it is
still necessary, for every family and allowance, that such parts have a common response
(`mem_mentionSome_of_settleableFrom_cell`).  For access that never changes the corresponding statements are
`Settling.settleable_iff_no_obstruction` and `Settling.settleable_iff_of_card_le`, where the accessible tests are
finitely many and the same for every part.

Safety at the start is not enough: `Examples.SafeLater` is a family settled safely within two readings that the tests
safe at the start settle within no allowance.

A part of a settleable family is settleable within the same allowance (`SettleableSafely.mono`), in particular the cases
left by any outcome of any test (`SettleableSafely.cell`).  This is about what a reading excludes, not about what
performing a test does.  If tests change the case, two tests that are each safe in the only live case, and so admitted
one after the other, can together lose what was protected: each of them removes one of two elements, and some element is
to stay (`Limits.TestsChangeCase.none_left`).

If the response type is nonempty and no test that is safe throughout `Γ` splits `Γ`, then `Γ` is settleable within any
given allowance iff one response is acceptable throughout it (`settleableSafely_iff_of_inseparable`).  No such test
splits `Γ` when each test reads only whether the protected condition holds while it is performed, since a test that is
safe throughout `Γ` then reads the same in every case of `Γ`.
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

open _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Set X → Set ι} {n : ℕ} {Γ Δ : Set X}

/-! ## Access that grows as cases are excluded -/

theorem settleableFrom_cell_mono (ha : Antitone acc) (h : Δ ⊆ Γ) :
    SettleableFrom R t acc (cell t) Γ n Γ → SettleableFrom R t acc (cell t) Δ n Δ :=
  fun ⟨σ, hw, hs⟩ => ⟨σ, Tree.WithinFrom.mono (Q := (Set X)ᵒᵈ) (acc := acc) (next := cell t) (fun _ _ h => ha h)
    (fun _ _ _ _ h _ hx => ⟨h hx.1, hx.2⟩) h hw, settles_mono R t σ h hs⟩

theorem mem_mentionSome_of_settleableFrom_cell [Nonempty Y] (ha : Antitone acc)
    (h : SettleableFrom R t acc (cell t) Γ n Γ) (hΔ : Δ ⊆ Γ) (hs : Inseparable t (acc Δ) Δ) : Δ ∈ mentionSome R := by
  obtain rfl | ⟨x, hx⟩ := Δ.eq_empty_or_nonempty
  · exact ⟨Classical.arbitrary Y, fun _ h => h.elim⟩
  obtain ⟨σ, hw, hσ⟩ := h
  induction σ generalizing Γ n with
  | done y => exact ⟨y, fun z hz => hσ z (hΔ hz)⟩
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have hc : Δ ⊆ cell t Γ i (t i x) := fun z hz => ⟨hΔ hz, hs i (ha hΔ hw.1) z hz x hx⟩
      exact ih (t i x) hc (hw.2 _) (hσ _)

theorem settleableFrom_cell_iff [Nonempty Y] (ha : Antitone acc)
    (hn : Γ.encard ≤ n + 1 ∨ {i | ∃ x ∈ Γ, ∃ x' ∈ Γ, i ∈ acc {x, x'} ∧ t i x ≠ t i x'}.encard ≤ n) :
    SettleableFrom R t acc (cell t) Γ n Γ ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t (acc Δ) Δ → Δ ∈ mentionSome R := by
  refine ⟨fun h Δ hΔ _ hs => mem_mentionSome_of_settleableFrom_cell ha h hΔ hs, fun h => ?_⟩
  have drop {α : Type} {s s' : Set α} {m : ℕ} (hs : s' ⊂ s) (hm : s.encard ≤ m + 1) : s'.encard ≤ m :=
    Order.le_of_lt_add_one (((Set.finite_of_encard_le_coe (k := m + 1) (by exact_mod_cast hm)).subset
      hs.1).encard_lt_encard hs |>.trans_le hm)
  induction n generalizing Γ with
  | zero =>
    obtain rfl | hne := Γ.eq_empty_or_nonempty
    · exact ⟨.done (Classical.arbitrary Y), trivial, fun _ h => h.elim⟩
    obtain ⟨y, hy⟩ := h Γ subset_rfl hne fun i hi x hx x' hx' => by
      by_contra hxx'
      obtain hn | hn := hn
      · exact hxx' (by rw [Set.encard_le_one_iff.1 (by simpa using hn) x x' hx hx'])
      · have hi' : i ∈ (∅ : Set ι) := Set.encard_eq_zero.1 (le_antisymm (by simpa using hn) zero_le) ▸
          ⟨x, hx, x', hx', ha (Set.pair_subset hx hx') hi, hxx'⟩
        exact hi'
    exact ⟨.done y, trivial, hy⟩
  | succ n ih =>
    by_cases hm : Γ ∈ mentionSome R
    · obtain ⟨y, hy⟩ := hm
      exact ⟨.done y, trivial, hy⟩
    have hne : Γ.Nonempty := by
      by_contra he
      exact hm ⟨Classical.arbitrary Y, fun x hx => (he ⟨x, hx⟩).elim⟩
    have hs := mt (h Γ subset_rfl hne) hm
    simp only [Inseparable, not_forall] at hs
    obtain ⟨i, hi, x, hx, x', hx', hxx'⟩ := hs
    push_cast at hn
    have hc (o : O) : SettleableFrom R t acc (cell t) (cell t Γ i o) n (cell t Γ i o) := by
      refine ih (hn.imp (drop ⟨fun _ hz => hz.1, fun hsub => ?_⟩) (drop ⟨?_, fun hsub => ?_⟩))
        fun Δ hΔ => h Δ (hΔ.trans fun _ hz => hz.1)
      · exact hxx' ((hsub hx).2.trans (hsub hx').2.symm)
      · exact fun j ⟨a, ha, b, hb, hab⟩ => ⟨a, ha.1, b, hb.1, hab⟩
      · obtain ⟨a, ha, b, hb, -, hab⟩ := hsub ⟨x, hx, x', hx', ha (Set.pair_subset hx hx') hi, hxx'⟩
        exact hab (ha.2.trans hb.2.symm)
    obtain ⟨k, hk⟩ := settlesFrom_ask_iff.2 ⟨hi, hc⟩
    exact ⟨_, hk⟩

/-! ## Safe tests -/

/-- The tests that are safe at every case of `K`. -/
def safeAt (safe : ι → X → Prop) (K : Set X) : Set ι := {i | ∀ x ∈ K, safe i x}

/-- `Γ` is settleable within `n` readings, each by a test that is safe at every case then live. -/
abbrev SettleableSafely (R : X → Y → Prop) (t : ι → X → O) (safe : ι → X → Prop) (n : ℕ) (Γ : Set X) : Prop :=
  SettleableFrom R t (safeAt safe) (cell t) Γ n Γ

variable {safe : ι → X → Prop}

theorem safeAt_antitone : Antitone (safeAt safe) := fun _ _ h _ hi x hx => hi x (h hx)

theorem SettleableSafely.mono (h : Δ ⊆ Γ) : SettleableSafely R t safe n Γ → SettleableSafely R t safe n Δ :=
  settleableFrom_cell_mono safeAt_antitone h

theorem SettleableSafely.cell (h : SettleableSafely R t safe n Γ) (i : ι) (o : O) :
    SettleableSafely R t safe n (Settling.cell t Γ i o) := h.mono fun _ hx => hx.1

theorem SettleableSafely.mem_mentionSome [Nonempty Y] (h : SettleableSafely R t safe n Γ) (hΔ : Δ ⊆ Γ)
    (hs : Inseparable t (safeAt safe Δ) Δ) : Δ ∈ mentionSome R :=
  mem_mentionSome_of_settleableFrom_cell safeAt_antitone h hΔ hs

theorem settleableSafely_iff [Nonempty Y]
    (hn : Γ.encard ≤ n + 1 ∨ {i | ∃ x ∈ Γ, ∃ x' ∈ Γ, safe i x ∧ safe i x' ∧ t i x ≠ t i x'}.encard ≤ n) :
    SettleableSafely R t safe n Γ ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t (safeAt safe Δ) Δ → Δ ∈ mentionSome R :=
  settleableFrom_cell_iff safeAt_antitone (by simpa [safeAt, and_assoc] using hn)

theorem settleableSafely_iff_of_inseparable [Nonempty Y] (h : Inseparable t (safeAt safe Γ) Γ) :
    SettleableSafely R t safe n Γ ↔ Γ ∈ mentionSome R :=
  ⟨fun hs => hs.mem_mentionSome subset_rfl h, fun ⟨y, hy⟩ => ⟨.done y, trivial, hy⟩⟩

/-! ## A test that becomes safe -/

namespace Examples.SafeLater

/-- Test `false` tells case `0` from the others; test `true` tells case `1` from the others. -/
def read (i : Bool) (x : Fin 3) : Bool := if i then x = 1 else x = 0

/-- Test `false` is always safe; test `true` is unsafe in case `0` only. -/
def safeIn (i : Bool) (x : Fin 3) : Prop := i = true → x ≠ 0

theorem settleableSafely : SettleableSafely (fun x y : Fin 3 => x = y) read safeIn 2 Set.univ := by
  refine ⟨.ask false fun o => if o then .done 0 else .ask true fun p => .done (if p then 1 else 2),
    ⟨fun _ _ h => Bool.noConfusion h, ?_⟩, ?_⟩
  · rintro (_ | _)
    · exact ⟨fun x hx _ => by simpa [read] using hx.2, fun _ => trivial⟩
    · trivial
  · rintro (_ | _)
    · rintro _ x ⟨⟨-, h⟩, rfl⟩
      revert x
      decide
    · rintro x ⟨-, h⟩
      simpa [read] using h

theorem not_settleable (n : ℕ) :
    ¬ Settleable (fun x y : Fin 3 => x = y) read (safeAt safeIn Set.univ) n Set.univ := by
  refine not_settleable_of_obstruction _ _ _ (Δ := {1, 2}) (Set.subset_univ _) ⟨1, by simp⟩ ?_ ?_ n
  · rintro (_ | _) hi
    · rintro _ (rfl | rfl) _ (rfl | rfl) <;> rfl
    · exact absurd rfl (hi 0 trivial rfl)
  · rintro ⟨y, hy⟩
    exact absurd ((hy 1 (by simp)).trans (hy 2 (by simp)).symm) (by decide)

end Examples.SafeLater

/-! ## Tests that change the case -/

namespace Limits.TestsChangeCase

open Cascade.Inquiry.DisturbingTests.AdaptivePlans (after)

theorem none_left {O : Type} (r : Bool → Set Bool → O) :
    Tree.WithinFrom (safeAt fun i A => (A \ {i}).Nonempty) (cell r) {Set.univ}
        (.ask false fun _ => .ask true fun _ => .done ()) 2 ∧
      ¬ (after (fun i A => A \ {i}) [false, true] Set.univ).Nonempty := by
  refine ⟨⟨?_, fun o => ⟨?_, fun _ => trivial⟩⟩, ?_⟩
  · rintro _ rfl
    exact ⟨true, by simp⟩
  · rintro _ ⟨rfl, -⟩
    exact ⟨false, by simp⟩
  · rintro ⟨_ | _, h⟩ <;> simp at h

end Limits.TestsChangeCase

end Cascade.Settling.Remedies
