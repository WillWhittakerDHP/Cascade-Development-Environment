import Research.B1A06.ScopeConverse
import Research.B1A06F1.RelationalKeep
import Cascade.Answer.RelationalScope
import Cascade.Answer.SuppliedScope
import Research.B1A06.ScopeInstances

open B1A06.ScopeConverse (ofPoss_possOf_inj possOf possOf_has relationalFamCat)


/-!
# B1-A06 (formalizer-1) — the relational scope converse, unconditionally

`B1A06.ScopeConverse.relational_label_iff` (Research/B1A06/ScopeInstances.lean, lab/b1a06 @ 00b8867f)
assumes the report is not `notAnalysed`.  `B1A06F1.relational_scope_ne_notAnalysed` discharges that
hypothesis for every relational question.

The lab's checker builds only one level of local imports, so `ScopeInstances` (which itself imports
`ScopeConverse`) cannot be imported here.  The relational half of `ScopeInstances` (`possOf`,
`possOf_has`, `ofPoss_possOf_inj`, `relationalFamCat`) is therefore copied verbatim below, in the
namespace `B1A06F1.Copy`, on top of the imported `B1A06.ScopeConverse` (`FamCat`, `label_iff`), with the
same foundation imports as `ScopeInstances`.  The intended one-line combination against the original is

  `B1A06.ScopeConverse.relational_label_iff h (fun w => relational_scope_ne_notAnalysed _ a tags w)`.
-/

set_option linter.unusedSectionVars false

namespace B1A06F1.Copy
open Cascade Cascade.Answer Cascade.Support B1A06.ScopeConverse


/-- **The relational scope label is the location of the supports, with no `notAnalysed` hypothesis**:
for every answered relational question (default policy), the scope is `onlyWarranted`/`warranted` iff
the warranted premises contain a support, `restsOnAdded` iff the unadded premises contain none, and
`dependsOnUnclassified` iff only the unadded ones do. -/
theorem relational_label_iff_unconditional {a : RelationalAsk} {tags : List Status} {v : Verdict}
    {r : RelationalRoute} (h : Setting.relational.askWith Setting.relational.default a = .answered v r) :
    (((askRelationalScoped a tags).scope = .onlyWarranted ∨ (askRelationalScoped a tags).scope = .warranted) ↔
        relationalFamCat.SuppIn a (warrantedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .restsOnAdded b) ↔
        ¬ relationalFamCat.SuppIn a (unaddedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .dependsOnUnclassified b) ↔
        (¬ relationalFamCat.SuppIn a (warrantedSet tags) ∧ relationalFamCat.SuppIn a (unaddedSet tags))) :=
  label_iff relationalFamCat h
    (fun w => B1A06F1.relational_scope_ne_notAnalysed Setting.relational.default a tags w)

end B1A06F1.Copy
