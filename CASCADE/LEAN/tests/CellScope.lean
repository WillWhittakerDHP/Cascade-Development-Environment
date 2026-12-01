import Cascade.AskScoped

/-!
# What an answer over a generated classification speaks of — the listing marker

Run with `lake env lean tests/CellScope.lean`.  A classification with two perspectives — fuel (classes
gas `0`, electric `1`) and venting (class atmospheric `2`) — lists the bearers `10`, `11`, `12`:
`10` is gas and atmospheric, `11` electric, `12` in no class.  The classification function also puts
`13` in gas, but `13` is not listed; `14` is neither listed nor classified.  Blob `0` is the root,
`1`–`2` the perspectives, `3`–`5` the classes; cells are numbered from `6`.

Every check is a `#guard` on `Cascade.askCellScoped`: the verdict, and the listing marker.
-/

open Cascade Cascade.Answer Organization.CellGen

namespace CellScopeTests

def cls : ℕ → ℕ → Bool
  | 0, b => b == 10 || b == 13
  | 1, b => b == 11
  | 2, b => b == 10
  | _, _ => false

def S : Spec := ⟨2, [0, 0, 1], [10, 11, 12], cls⟩
/-- The same classification, listing `13` as well. -/
def S' : Spec := ⟨2, [0, 0, 1], [10, 11, 12, 13], cls⟩

def gas : ℕ := 3
def atmospheric : ℕ := 5

/-- An input whose descriptions have the given candidate lists.  The listing marker reads the candidates of
every declared description (constraints, reports and quantifiers may reach any of them), so each check uses
only the descriptions it needs. -/
def Iw (cs : List (List (Option ℕ))) : Input := ⟨cs.length, cs, S.org, [], [], [], []⟩

def inGas (d : ℕ) : Question := ⟨.denotes (.d d), .constituent gas (.d d)⟩

def vs (o : Out PolarRoute Verdict × CellScope) : Option (Verdict × CellScope) :=
  match o.1 with
  | .answered v _ => some (v, o.2)
  | .refused _ => none

def yes : Verdict := .determined .yes
def no : Verdict := .determined .no

/- A listed bearer in the class: yes, and the answer speaks of the classification. -/
#guard vs (askCellScoped S (Iw [[some 10]]) (inGas 0)) == some (yes, .listed)

/- A listed bearer in no class: a determined negative about the supplied classification, marked as a
bearer the classification puts in no class of the fuel perspective read. -/
#guard vs (askCellScoped S (Iw [[some 12]]) (inGas 0)) == some (no, .unclassifiedAlong [(0, [12])])

/- Classified along one perspective and not along another: `11` is electric (fuel) and in no venting class.
"Is it atmospheric?" is a determined no, marked unclassified along venting; "is it gas?" is listed. -/
#guard vs (askCellScoped S (Iw [[some 11]]) ⟨.denotes (.d 0), .constituent atmospheric (.d 0)⟩) ==
  some (no, .unclassifiedAlong [(1, [11])])
#guard vs (askCellScoped S (Iw [[some 11]]) (inGas 0)) == some (no, .listed)

/- An unlisted bearer the classification puts in gas: the generated organization answers no, and the
marker says the bearer is not listed. -/
#guard vs (askCellScoped S (Iw [[some 13]]) (inGas 0)) == some (no, .unlisted [13])

/- An unlisted, unclassified bearer: the same negative, the same marker kind. -/
#guard vs (askCellScoped S (Iw [[some 14]]) (inGas 0)) == some (no, .unlisted [14])

/- Two holders of the empty signature — listed `12` and unlisted `14` — receive the same verdict; only the
marker tells them apart. -/
#guard (vs (askCellScoped S (Iw [[some 12]]) (inGas 0))).map Prod.fst ==
  (vs (askCellScoped S (Iw [[some 14]]) (inGas 0))).map Prod.fst

/- A description with a listed and an unlisted candidate: the reply is underdetermined, and its *no*
comes from the unlisted candidate, which the marker names — the classification itself puts `13` in gas. -/
#guard vs (askCellScoped S (Iw [[some 10, some 13]]) (inGas 0)) ==
  some (.underdetermined ⟨true, true, false⟩, .unlisted [13])

/- A changed listing: listing `13` turns the answer to yes, now marked listed. -/
#guard vs (askCellScoped S' (Iw [[some 13]]) (inGas 0)) == some (yes, .listed)

/- A composed question: gas and atmospheric. -/
#guard vs (askCellScoped S (Iw [[some 10]])
    ⟨.denotes (.d 0), .and (.constituent gas (.d 0)) (.constituent atmospheric (.d 0))⟩) == some (yes, .listed)

/- Membership is constituency here (no blob is partitioned). -/
#guard vs (askCellScoped S (Iw [[some 10]]) ⟨.denotes (.d 0), .member gas (.d 0)⟩) == some (yes, .listed)

/- Counting is not membership: "does some description denote a gas bearer?" is yes over four descriptions,
and the marker names every unlisted candidate. -/
#guard match vs (askCellScoped S (Iw [[some 10], [some 12], [some 13], [some 14]])
    ⟨.tt, .someQ .tt (.constituent gas (.v 0))⟩) with
  | some (v, .unlisted bs) => v == yes && bs.length == 2 && bs.contains 13 && bs.contains 14
  | _ => false

/- A question that reads a cell by number speaks of this listing's cells. -/
#guard (vs (askCellScoped S (Iw [[some 10]]) ⟨.denotes (.d 0), .constituent 6 (.d 0)⟩)).map Prod.snd ==
  some (.cellBlobs [6])

/- Malformed input (a candidate table of the wrong length) is refused by validation; the marker is still
computed, and claims nothing about a reply. -/
#guard match askCellScoped S ⟨5, [[some 10]], S.org, [], [], [], []⟩ (inGas 0) with
  | (.refused _, _) => true
  | _ => false

end CellScopeTests
