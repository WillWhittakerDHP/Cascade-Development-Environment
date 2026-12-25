import CascadeMemory.Organization.Correspondence.RealizedWords

/-!
# Exact reach through two incidences in turn

`I` relates bearers to labels and `J` relates labels to further labels.  For reflexive reach, the lifted steps of an
incidence may join only labels whose bearers are joined, or join all such labels.  Each property holds for
`Relation.Comp I J` if it holds for `I` and, with the lifted steps, for `J` (`lifted_le_comp`, `le_lifted_comp`).
If `I` has both properties, each holds for the composite exactly when it holds for `J` (`lifted_le_comp_iff`,
`le_lifted_comp_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.CompositeReach

open _root_.Organization.Correspondence Relation RealizedWords

variable {X G H : Type} {I : X → G → Prop} {J : G → H → Prop} {R : X → X → Prop}

theorem transR_mono {S T : X → X → Prop} (h : S ≤ T) : transR I S ≤ transR I T :=
  fun _ _ ⟨a, b, ha, hb, s⟩ => ⟨a, b, ha, hb, h a b s⟩

theorem lifted_le_comp (hI : ReflTransGen (transR I R) ≤ transR I (ReflTransGen R))
    (hJ : ReflTransGen (transR J (transR I R)) ≤ transR J (ReflTransGen (transR I R))) :
    ReflTransGen (transR (Comp I J) R) ≤ transR (Comp I J) (ReflTransGen R) := by
  rw [transR_comp, transR_comp]
  exact hJ.trans (transR_mono hI)

theorem le_lifted_comp (hI : transR I (ReflTransGen R) ≤ ReflTransGen (transR I R))
    (hJ : transR J (ReflTransGen (transR I R)) ≤ ReflTransGen (transR J (transR I R))) :
    transR (Comp I J) (ReflTransGen R) ≤ ReflTransGen (transR (Comp I J) R) := by
  rw [transR_comp, transR_comp]
  exact (transR_mono hI).trans hJ

theorem lifted_le_comp_iff (hI : ReflTransGen (transR I R) = transR I (ReflTransGen R)) :
    ReflTransGen (transR (Comp I J) R) ≤ transR (Comp I J) (ReflTransGen R) ↔
      ReflTransGen (transR J (transR I R)) ≤ transR J (ReflTransGen (transR I R)) := by
  rw [transR_comp, transR_comp, hI]

theorem le_lifted_comp_iff (hI : ReflTransGen (transR I R) = transR I (ReflTransGen R)) :
    transR (Comp I J) (ReflTransGen R) ≤ ReflTransGen (transR (Comp I J) R) ↔
      transR J (ReflTransGen (transR I R)) ≤ ReflTransGen (transR J (transR I R)) := by
  rw [transR_comp, transR_comp, hI]

end Cascade.Organization.Correspondence.CompositeReach
