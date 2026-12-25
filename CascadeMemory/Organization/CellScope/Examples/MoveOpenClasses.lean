import Cascade.AskScoped
import CascadeMemory.Organization.CellScope.ListingStability

/-!
# Moving the open classes of one bearer into a perspective of their own

A record over one perspective, venting, with classes C0 atmospheric, C1 power-vented, C2 sealed, not exclusive:
bearer 20 is not in C0, and C1 and C2 are open for it; bearer 21 is not in C0, is in C1, and C2 is open for it.
Open memberships are encoded as `false`.

* `S0`, one perspective: class blobs C0 = 2, C1 = 3, C2 = 4.
* `SM`, with C1 and C2, the open classes of 20, in a perspective of their own: class blobs C0 = 3, C1 = 4, C2 = 5.
* `SR`, one perspective for each class: class blobs C0 = 4, C1 = 5, C2 = 6.

The guards show:

* (a) over `SM`, "is 20 sealed?" is marked `unclassifiedAlong`;
* (b) over `SM`, "is 21 sealed?" is answered *no* and marked `listed`, though the membership is open: 21 has a class,
  C1, in the perspective of C2, so `SplitCondition.SplitOK` fails there.  (b') An empty perspective added to `SM` leaves
  the marker as it is;
* (c) over `SR`, "is 21 sealed?" is marked `unclassifiedAlong`;
* (d) over `SM`, "is 20 atmospheric?" is marked `unclassifiedAlong`, though the record decides it negatively;
* (e) over `S0`, "is 21 sealed?" is marked `listed`.
-/

open Cascade Cascade.Answer Organization.CellGen
open Cascade.Organization.CellScope.Listing (single)

namespace Cascade.Organization.CellScope.Examples.MoveOpenClasses

def clsM : ℕ → ℕ → Bool
  | 1, b => b == 21     -- C1 power-vented: 21 decided in
  | _, _ => false       -- C0: nobody; C2: open for 20 and 21, encoded as not-in

def S0 : Spec := ⟨1, [0, 0, 0], [20, 21], clsM⟩
def SM : Spec := ⟨2, [0, 1, 1], [20, 21], clsM⟩
def SR : Spec := ⟨3, [0, 1, 2], [20, 21], clsM⟩

def inBlob (X : ℕ) : Question := ⟨.denotes (.d 0), .constituent X (.d 0)⟩

def vs (o : Out PolarRoute Verdict × CellScope) : Option (Verdict × CellScope) :=
  match o.1 with
  | .answered v _ => some (v, o.2)
  | .refused _ => none

def no : Verdict := .determined .no

-- (a)
#guard SM.cellScope (single SM 20) (inBlob 5) == .unclassifiedAlong [(1, [20])]
-- (b)
#guard SM.cellScope (single SM 21) (inBlob 5) == .listed
#guard vs (askCellScoped SM (single SM 21) (inBlob 5)) == some (no, .listed)
-- (b') C1 and C2 in perspective 2, perspective 1 empty
def SM' : Spec := ⟨3, [0, 2, 2], [20, 21], clsM⟩
#guard SM'.cellScope (single SM' 21) (inBlob 6) == .listed
-- (c)
#guard SR.cellScope (single SR 21) (inBlob 6) == .unclassifiedAlong [(2, [21])]
-- (d)
#guard SM.cellScope (single SM 20) (inBlob 3) == .unclassifiedAlong [(0, [20])]
-- (e)
#guard S0.cellScope (single S0 21) (inBlob 4) == .listed

end Cascade.Organization.CellScope.Examples.MoveOpenClasses
