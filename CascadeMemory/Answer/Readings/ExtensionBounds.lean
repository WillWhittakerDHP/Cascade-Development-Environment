import CascadeMemory.Answer.Readings.ExistentialUniversalExtensions
import Mathlib.Data.Set.Lattice.Image

/-!
# The two extensions as adjoints and as bounds

`extE e P` and `extA e P` are the image and the kernel image of `P` along `e`, so they are the left and right
adjoints of precomposition with `e`.  A predicate `Q` on `E` extends `P` along `e` exactly when it lies between
them (`extends_iff_between`).  An extension exists exactly when `P` is constant on the fibres of `e`
(`Cascade.Sufficiency.recognizes_iff_factor`, over the whole domain), and then both are extensions
(`both_extend_of_constant`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.ExistentialUniversalExtensions

variable {O E : Type} (e : O → E) (P : O → Prop)

theorem extE_imp_iff (Q : E → Prop) : (∀ x, extE e P x → Q x) ↔ ∀ o, P o → Q (e o) :=
  ⟨fun h o ho => h _ ⟨o, rfl, ho⟩, fun h _ ⟨o, ho, hP⟩ => ho ▸ h o hP⟩

theorem imp_extA_iff (Q : E → Prop) : (∀ x, Q x → extA e P x) ↔ ∀ o, Q (e o) → P o :=
  ⟨fun h o hQ => h _ hQ o rfl, fun h _ hQ o ho => h o (ho ▸ hQ)⟩

theorem extends_iff_between (Q : E → Prop) :
    (∀ o, P o ↔ Q (e o)) ↔ ∀ x, (extE e P x → Q x) ∧ (Q x → extA e P x) :=
  ⟨fun h x => ⟨(extE_imp_iff e P Q).2 (fun o => (h o).1) x, (imp_extA_iff e P Q).2 (fun o => (h o).2) x⟩,
   fun h o => ⟨(extE_imp_iff e P Q).1 (fun x => (h x).1) o, (imp_extA_iff e P Q).1 (fun x => (h x).2) o⟩⟩

theorem both_extend_of_constant (hP : ∀ o o', e o = e o' → (P o ↔ P o')) (o : O) :
    (P o ↔ extE e P (e o)) ∧ (P o ↔ extA e P (e o)) :=
  ⟨⟨fun h => ⟨o, rfl, h⟩, fun ⟨o', he, h⟩ => (hP o' o he).1 h⟩,
   ⟨fun h o' he => (hP o' o he).2 h, fun h => h o rfl⟩⟩

theorem setOf_extE : {x | extE e P x} = e '' {o | P o} := by
  ext x; exact exists_congr fun _ => and_comm

theorem setOf_extA : {x | extA e P x} = Set.kernImage e {o | P o} := rfl

theorem of_unrealized {x : E} (hx : ¬ ∃ o, e o = x) : ¬ extE e P x ∧ extA e P x :=
  ⟨fun ⟨o, ho, _⟩ => hx ⟨o, ho⟩, fun o ho => (hx ⟨o, ho⟩).elim⟩

end Cascade.Answer.Readings.ExistentialUniversalExtensions
