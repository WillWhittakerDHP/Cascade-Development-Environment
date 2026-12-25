import CascadeMemory.Organization.Correspondence.JoinTranslation
import CascadeMemory.Organization.Containment.PairLaw
import CascadeMemory.Organization.Correspondence.Wholes

/-!
# The pair law in its several forms, and against extensionality

The pair law of an incidence, functionality of its pair relation, the pair law of its fibres, and "distinct wholes share
at most one member" are one condition (`pairLaw_tfae`).  It identifies wholes with equal contents when these have two
members; if no whole has two members it holds whatever the wholes, so it does not give extensionality there
(`pairLaw_injOn_and_silent`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Wholes
open _root_.Organization.Incidence

theorem pairLaw_tfae {M W : Type} (I : M → W → Prop) :
    [PairLaw I, JoinTranslation.PairFunctional I, Containment.PairLaw (fib I),
      ∀ u v, u ≠ v → (fib I u ∩ fib I v).Subsingleton].TFAE := by
  tfae_have 1 → 2 := fun h a b u v hu hv => h a b u v hu.1 hu.2.1 hu.2.2 hv.2.1 hv.2.2
  tfae_have 2 → 4 := fun h _ _ => JoinTranslation.shared_subsingleton I h
  tfae_have 4 → 3 := fun h u v a b hab ha hb ha' hb' => by_contra fun hn => hab (h u v hn ⟨ha, ha'⟩ ⟨hb, hb'⟩)
  tfae_have 3 → 1 := fun h a b u v => h u v a b
  tfae_finish

theorem pairLaw_injOn_and_silent {M W : Type} (I : M → W → Prop) :
    (PairLaw I → Set.InjOn (fib I) {w | (fib I w).Nontrivial}) ∧ ((∀ w, (fib I w).Subsingleton) → PairLaw I) := by
  refine ⟨?_, fun h a b u _ hab ha hb _ _ => (hab (h u ha hb)).elim⟩
  rintro h u ⟨a, ha, b, hb, hab⟩ v - huv
  exact h a b u v hab ha hb (huv ▸ ha : a ∈ fib I v) (huv ▸ hb : b ∈ fib I v)

end Cascade.Organization.Correspondence.Wholes
