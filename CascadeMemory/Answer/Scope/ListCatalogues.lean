import Cascade.AskScoped

/-!
# Premise catalogues read off two lists of a question

A question that carries two lists of premises has the catalogue that keeps the elements of the lists at the kept
positions.  For the `which`, request, listed-organizations and joint settings the lists are the constraints and then the
reports, as in the polar catalogue; for the two stand-in settings they are those of the world input of the gates, both
empty when there is none; for the presentation, leaf-claim and split settings they are the evidence of the
presentation: its known connections and then its excluded ones.

A question of the tree setting is a tree of local values and compatibilities, a path and a question at the node.  It
carries no list of premises beside its model, and has no catalogue here.
-/

set_option autoImplicit false

namespace Cascade.Answer.Scope.ListCatalogues
open Cascade Cascade.Answer

/-- The premises of `q` are the elements of `fst q` and then those of `snd q`; `set q` puts sublists in their place. -/
def ofLists {S : Setting} {α β : Type} (fst : S.Q → List α) (snd : S.Q → List β) (set : S.Q → List α → List β → S.Q)
    (hset : ∀ q, set q (fst q) (snd q) = q) : Catalogue S where
  size q := (fst q).length + (snd q).length
  keep q K := set q (keepFrom K 0 (fst q)) (keepFrom K (fst q).length (snd q))
  keep_all q := by simp only [keepFrom_all, hset]
  keep_congr q K K' h := by
    rw [keepFrom_congr 0 (fst q) fun i _ hi => h i (by omega), keepFrom_congr _ (snd q) fun i _ hi => h i (by omega)]

/-- Constraints, then reports. -/
def which : Catalogue Setting.which :=
  ofLists (·.I.constraints) (·.I.reports) (fun q c r => { q with I := { q.I with constraints := c, reports := r } })
    fun _ => rfl

/-- Constraints, then reports; the supplied meanings are the declared model. -/
def request : Catalogue Setting.request :=
  ofLists (·.I.constraints) (·.I.reports) (fun q c r => { q with I := { q.I with constraints := c, reports := r } })
    fun _ => rfl

/-- The constraints and then the reports of the world input, none without one.  The stand-ins, the endpoint lists and
the world condition of each alternative are the declared model. -/
def standins (n : Nat) : Catalogue (Setting.standins n) :=
  ofLists (fun q => (q.worlds.map (·.I.constraints)).getD []) (fun q => (q.worlds.map (·.I.reports)).getD [])
    (fun q c r => { q with worlds := q.worlds.map fun w =>
      { w with I := { w.I with constraints := c, reports := r } } })
    (by rintro ⟨_, _, _, _, _ | _⟩ <;> rfl)

/-- As for `standins`: the questions are the same, with the endpoint lists read as sets of candidates. -/
def standinCandidates (n : Nat) : Catalogue (Setting.standinCandidates n) :=
  { standins n with }

/-- Constraints, then reports; the listed organizations are the declared model. -/
def orgs : Catalogue Setting.orgs :=
  ofLists (·.I.constraints) (·.I.reports) (fun q c r => { q with I := { q.I with constraints := c, reports := r } })
    fun _ => rfl

/-- Constraints, then reports; the presentation, meanings and contracts are the declared model. -/
def joint : Catalogue Setting.joint :=
  ofLists (·.J.constraints) (·.J.reports) (fun q c r => { q with J := { q.J with constraints := c, reports := r } })
    fun _ => rfl

/-- Known connections, then excluded ones; referents, boundaries and the declared scope `possible` are the model. -/
def presentation : Catalogue Setting.presentation :=
  ofLists (·.P.known) (·.P.excluded) (fun q k e => { q with P := { q.P with known := k, excluded := e } }) fun _ => rfl

/-- As for `presentation`. -/
def leafClaim : Catalogue Setting.leafClaim :=
  ofLists (·.P.known) (·.P.excluded) (fun q k e => { q with P := { q.P with known := k, excluded := e } }) fun _ => rfl

/-- As for `presentation`, on the presentation `R` before the split. -/
def split : Catalogue Setting.split :=
  ofLists (·.R.known) (·.R.excluded) (fun q k e => { q with R := { q.R with known := k, excluded := e } }) fun _ => rfl

end Cascade.Answer.Scope.ListCatalogues
