import Cascade.Alternatives
import Inquiry.Revision
import Organization.Atoms

/-!
# Appending laws to an input with an organization

`Inquiry.lawsBelow` and `Cascade.Reference.callsBelow` are one function (`lawsBelow_eq_callsBelow`).  Appending laws
leaves the admitted interpretations the same when the constraints call only laws already present
(`admissible_appendLaws_of_lawsBelow`).  A call of a law that is not present holds nowhere, and holds everywhere once
suitable laws are appended (`fsem_law_absent`), so the bound on calls cannot be dropped.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

theorem lawsBelow_eq_callsBelow : _root_.Inquiry.lawsBelow = Reference.callsBelow := by
  funext n φ
  induction φ <;> simp only [_root_.Inquiry.lawsBelow, Reference.callsBelow, *]

theorem admissible_appendLaws_of_lawsBelow (I : Input) (M : List Law)
    (hc : ∀ c ∈ I.constraints, _root_.Inquiry.lawsBelow I.laws.length c = true) (W : World) :
    Admissible (_root_.Inquiry.appendLaws I M) W ↔ Admissible I W := by
  rw [lawsBelow_eq_callsBelow] at hc
  rw [Organization.Atoms.admissible_iff, Organization.Atoms.admissible_iff]
  exact Reference.admissibleA_appendLaws_iff I.org.atoms I.toA M hc W

theorem fsem_law_absent (L : List Law) {i : Nat} (hi : L.length ≤ i) (args : List Tm) :
    (∀ I W env, ¬ fsem I W L env (.law i args)) ∧ ∃ M, ∀ I W env, fsem I W (L ++ M) env (.law i args) := by
  refine ⟨fun I W env h => ?_, List.replicate (i + 1) ⟨args.length, .tt⟩, fun I W env => ?_⟩
  · obtain ⟨_, h, -⟩ := (Alternatives.fsem_law_iff I W L env i args).1 h
    rw [List.getElem?_eq_none hi] at h
    cases h
  · refine (Alternatives.fsem_law_iff I W _ env i args).2 ⟨⟨args.length, .tt⟩, ?_, by rw [fsem]; trivial⟩
    rw [List.getElem?_append_right hi, List.getElem?_replicate_of_lt (by omega)]

end Cascade.Inquiry.Revision
