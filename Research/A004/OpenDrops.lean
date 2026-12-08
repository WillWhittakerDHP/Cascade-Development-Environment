import Organization.Perspectives

/-!
# The open organization of possibilities drops bearers that are not single-valued

`Supply.openAllow` admits only single-valued signatures, so a bearer with no class (or two
classes) in some perspective is a constituent of no class of the open organization — even when
the supply is consistent with the bearers.  A second silent source of "in no class", beside the
inconsistent supply of `Supply.inconsistent_drops`.
-/

namespace Research.A004
open Organization.Perspectives Cascade.PriorArt.Harel

theorem open_drops_nonSingleValued {β P : Type} {Cl : P → Type} (S : Supply P Cl)
    (cls : (p : P) → β → Cl p → Prop) {d : β} (hd : ¬ SingleValued (sig cls d)) (p : P) (c : Cl p) :
    ¬ SetMeans (AllowOrg S.openAllow) (allowModel cls S.openAllow) (.cls p c) (.atom d) :=
  allow_disallowed_nowhere cls S.openAllow (fun h => hd h.1) p c

end Research.A004
