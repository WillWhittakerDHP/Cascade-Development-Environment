import CascadeMemory.Organization.Correspondence.Wholes
import Mathlib.Logic.Embedding.Basic

/-!
# Covering a whole by others under the pair law

With immediate membership, each covering whole other than `c` holds at most one member of `c`.  So wholes named in `R`,
with `c ∉ R`, can cover the contents `S` of `c` under the pair law exactly when there are at least as many names in `R`
as members in `S`.  No order on the names enters; `Containment.subsingleton_of_law` treats fibres faithful to an order.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Wholes
open _root_.Organization.Incidence

theorem pairLaw_cover_iff {M W : Type} {c : W} {R : Set W} (hc : c ∉ R) (S : Set M) :
    (∃ I : M → W → Prop, PairLaw I ∧ fib I c = S ∧ ∀ m ∈ S, ∃ r ∈ R, I m r) ↔ Nonempty (S ↪ R) := by
  constructor
  · rintro ⟨I, hI, rfl, h⟩
    choose r hr hm using h
    refine ⟨⟨fun m => ⟨r m m.2, hr m m.2⟩, fun a b hab => ?_⟩⟩
    by_contra hne
    have hab : r a a.2 = r b b.2 := congrArg Subtype.val hab
    exact hc (hI a b c _ (Subtype.coe_ne_coe.2 hne) a.2 b.2 (hm a a.2) (hab ▸ hm b b.2) ▸ hr a a.2)
  · rintro ⟨e⟩
    refine ⟨fun m w => ∃ h : m ∈ S, w = c ∨ w = e ⟨m, h⟩, ?_, ?_, fun m h => ⟨_, (e ⟨m, h⟩).2, h, .inr rfl⟩⟩
    · have key : ∀ a b w, a ≠ b → (∃ h : a ∈ S, w = c ∨ w = e ⟨a, h⟩) → (∃ h : b ∈ S, w = c ∨ w = e ⟨b, h⟩) →
          w = c := by
        rintro a b w hab ⟨ha, rfl | h⟩ ⟨hb, h' | h'⟩ <;> try first | rfl | exact h'
        exact absurd (congrArg Subtype.val (e.injective (Subtype.ext (h.symm.trans h')))) hab
      exact fun a b w w' hab h1 h2 h3 h4 => (key a b w hab h1 h2).trans (key a b w' hab h3 h4).symm
    · ext m; simp [fib]

end Cascade.Organization.Correspondence.Wholes
