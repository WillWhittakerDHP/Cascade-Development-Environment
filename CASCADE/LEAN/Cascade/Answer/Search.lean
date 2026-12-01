import Cascade.Answer.Setting

/-!
# Cascade.Answer.Search — the resource policy of the settings over interpreted organizations

The settings of questions over interpreted organizations (`Setting.polar`, `Setting.which`,
`Setting.request`, `Setting.standins`, `Setting.standinCandidates`, `Setting.orgs`) search: frontier
searches over a grounded organization, counted work, enumerations of stand-in alternatives.  They share
one resource policy, `SearchPolicy`; each reads the part it needs.

* `states` — the state allowance of every frontier search a route runs (the frontier states it holds
  after one variable step);
* `work` — the counted-work allowance of the direct request route, of the two searches of the polar
  relevance closure together, and of the polar reference search; each route receives it separately;
* `alternatives` — the most stand-in alternatives a stand-in route enumerates;
* `fallback` — whether the reference fallbacks of the polar, `which` and request settings are
  registered;
* `separated` — whether the certified-locality route of the polar setting is registered (its guard is
  a full search of the input; it is off by default).

Stopping at an allowance is a refusal (`Decline.resource`), never an answer.  The default policy keeps
the fallbacks; the strict policy removes them.
-/

namespace Cascade.Answer

/-- **The resource policy of the settings over interpreted organizations.** -/
structure SearchPolicy where
  /-- the state allowance of every frontier search a route runs -/
  states : Nat
  /-- the counted-work allowance, given separately to each route that counts work -/
  work : Nat
  /-- the most stand-in alternatives a stand-in route enumerates -/
  alternatives : Nat
  /-- whether the reference fallbacks are registered -/
  fallback : Bool
  /-- whether the certified-locality route is registered -/
  separated : Bool
  deriving Repr, DecidableEq

/-- The default: finite allowances, reference fallbacks registered, certified locality not. -/
def SearchPolicy.default : SearchPolicy := ⟨100000, 1000000000, 64, true, false⟩

/-- The strict policy: the same allowances, no reference fallback. -/
def SearchPolicy.strict : SearchPolicy := { SearchPolicy.default with fallback := false }

end Cascade.Answer
