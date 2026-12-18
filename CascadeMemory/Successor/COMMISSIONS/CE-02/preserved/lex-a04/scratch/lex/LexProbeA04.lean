import Cascade.Correspondence.Harel
import Cascade.Org
import COMMISSIONS.«B3-A04».harel.Config
import COMMISSIONS.«B3-A04».harel.CriticProbe

open Cascade.B3A04 (Cfg Y19)
open Cascade.B3A04.Critic (cond0 occ)


/-! Lexicographer probe (informal, not for publication).  `Y19`, the modes with `blob`, `Cfg`,
`cond0` and `occ` are B3-A04's own, imported from `harel/Config.lean` and `harel/CriticProbe.lean`
(the probe first carried verbatim copies of them).  Purpose: state, in release vocabulary
(`Cascade.Org`), what "uniqueness of atomic placement" is and what it is about under A04's two models. -/

namespace LexA04
open Cascade


/-- Occurrence `(w, aspect)` coded as a release "candidate bearer" (a `Nat`). -/
def code (p : Fin 2 × Bool) : Nat := 2 * p.1.val + (if p.2 then 1 else 0)

/-- Reading (b) in release vocabulary: the occurrences are the `Org`'s μ-elements. -/
def OrgOcc : Org := ⟨8, Y19, fun x => (occ x).map code⟩

/-- Reading (a) in release vocabulary: the one bearer (coded 0) put in μ of every atomic blob
its situation-0 condition `(B, E)` is "in". -/
def OrgBearer : Org := ⟨8, Y19, fun x => if x = 3 ∨ x = 5 then [0] else []⟩

/-- (b) is a well-formed organization, so `Org.atomic_disjoint` (uniqueness of atomic placement
of each μ-element) holds of it. -/
theorem occ_wellFormed : OrgOcc.wellFormed = true := by decide

/-- (a) is not well-formed: atomic disjointness fails. -/
theorem bearer_not_wellFormed : OrgBearer.wellFormed = false := by decide

/-- Uniqueness, applied: each occurrence sits at no more than one atomic blob. -/
theorem occ_unique_placement {x y : Fin 8} (hxy : x ≠ y) (hx : Y19.sub x = [])
    (hy : Y19.sub y = []) {b : Nat} (hb : b ∈ OrgOcc.μ x) : b ∉ OrgOcc.μ y :=
  Org.atomic_disjoint OrgOcc occ_wellFormed (x := x) (y := y) hxy hx hy hb

/-- …while the condition occurrences of ONE situation of the bearer are located at two
distinct atomic blobs (`B` = 3 and `E` = 5).  "The bearer is at several atoms" is true if
placement means "has an occurrence located at", false if it means "is a μ-element". -/
theorem one_situation_two_atoms :
    code (0, false) ∈ OrgOcc.μ (3 : Fin 8) ∧ code (0, true) ∈ OrgOcc.μ (5 : Fin 8) ∧ (3 : Fin 8) ≠ 5 := by decide

end LexA04
