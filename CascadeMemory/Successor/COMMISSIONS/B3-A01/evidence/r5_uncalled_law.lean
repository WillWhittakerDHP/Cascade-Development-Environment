/-
Probe r5_uncalled_law — Book II §3.3 (II:270) and Scope and limits (II:850), post-r4 wording:
  "`unclassifiedAlong gs` when some candidate bearers are in no class of a perspective that the
   question, its constraints or its definitional laws read"

Point checked: the marker reads the keys of EVERY definitional law of the input
(`relevantKeys` = presup ++ body ++ constraints ++ `lawKeys I.laws`, Cascade/Reference/Supplier.lean:257-258;
`lawKeys` flatMaps all laws, :157), not only the laws the question (or a constraint) calls.
If "its definitional laws" is read as "the laws the question calls" (as "its definitional laws" is
used of a formula in Book I §3.3), the text predicts `listed` here; the library gives `unclassifiedAlong`.
Same direction as r4 N1 (over-marking, never false certification).

Instance: the classification of tests/CellScope.lean (fuel: gas 0, electric 1; venting: atmospheric 2;
listed 10, 11, 12; 11 electric, in no venting class).  Question "is d0 (= 11) gas?" reads only fuel.
One law, arity 1, body "v0 is a constituent of atmospheric (blob 5)", called by nothing.

CONFIRMS (library reads uncalled laws; the narrow reading of "its definitional laws" is too narrow):
  every #guard passes — readPersps = [0, 1] and the marker is `unclassifiedAlong [(1, [11])]`.
REFUTES: the marker guard fails (e.g. the marker is `listed`).
The last #guard is a control: the same question with no law is `listed`.

Run: lake env lean <this file>
-/
import Cascade.AskScoped

open Cascade Organization.CellGen

namespace R5UncalledLaw

def cls : ℕ → ℕ → Bool
  | 0, b => b == 10 || b == 13
  | 1, b => b == 11
  | 2, b => b == 10
  | _, _ => false

def S : Spec := ⟨2, [0, 0, 1], [10, 11, 12], cls⟩

def atmLaw : Law := { arity := 1, body := .constituent 5 (.v 0) }

/-- one description with candidate 11; no reports, no constraints; one uncalled law -/
def IL : Input := ⟨1, [[some 11]], S.org, [], [], [], [atmLaw]⟩
/-- control: no law -/
def I0 : Input := ⟨1, [[some 11]], S.org, [], [], [], []⟩

def isGas : Question := ⟨.denotes (.d 0), .constituent 3 (.d 0)⟩

#guard S.readPersps IL isGas == [0, 1]
#guard S.cellScope IL isGas == .unclassifiedAlong [(1, [11])]
#guard S.cellScope I0 isGas == .listed

end R5UncalledLaw
