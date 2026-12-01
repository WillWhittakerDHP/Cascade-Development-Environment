import Mathlib.Data.List.Find
import Combined.Provenance
import Ops.Direct
import Inquiry.Revision
import Inquiry.Countermodels
import Prep.Prepare
import Reduce.Prepare

/-!
# Ops.Region — ancestors versus constituents: two sections of one relation

The downward region of `Reduce` (`Reduce.region`, through `Org.constSet`) and the direct route's
upward per-bearer region (`Ops.regList`, through `Ops.regC`) are the two sections of one relation
`ConstituentOf` (`constSet_iff_regC`); they are equal as lists under the two organization checks
(`region_eq_regList`), hence both implementations build the same reduced edge list
(`es2_eq_reduceView`).  The region does not determine the candidate bearers
(`region_not_injective_bearer`); adding a candidate widens regions (`region_addCandidate`, strictly:
`region_addCandidate_strict`).
-/

namespace Ops.Region
open Cascade Prep Reduce Ops

section Regions
open Cascade.FinHigraph

/-- **Pointwise relational converse.**  Bearer `b` is in the downward constituent set of blob `a`
(`Org.constSet`, exact under `acyclicCheck`) iff blob `a` is in the upward region of
`b` computed by containment closure from `b`'s atomic seeds (`Ops.regC`, exact under the rank
certificate), with the unrestricted descent rule. -/
theorem constSet_iff_regC (O : Org) {h : Array Nat} (hc : O.H.acyclicCheck = true)
    (hr1 : ∀ p ∈ subPairs O, h.getD p.2 0 < h.getD p.1 0) (hr2 : ∀ a, a < O.n → h.getD a 0 ≤ O.n)
    (a : Fin O.n) (b : Nat) :
    b ∈ O.constSet a ↔ bget (regC O.n (tabC O).val (subPairs O) .all b).val a.val = true := by
  rw [Org.mem_constSet O hc, regC_get O hr1 hr2]
  constructor
  · intro hb; exact ⟨a.isLt, trivial, hb⟩
  · rintro ⟨_, _, hb⟩; exact hb

/-- **The two region implementations coincide (as lists).**  The region of a literal argument
in `Reduce` (`Reduce.region`: per allowed blob, scan its σ*-constituents for a candidate bearer)
equals the direct route's region (`Ops.regList`: per candidate bearer, close upward from its
atomic seeds), under both organization checks. -/
theorem region_eq_regList {I : Input} {sh : Ops.Shape} {h : Array Nat}
    (hc : I.org.H.acyclicCheck = true)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (d : Nat) :
    region I sh.dm (.d d) = regList I sh d := by
  unfold region regList ends
  simp only [List.filter_filter]
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem, Org.mem_constSet I.org hc,
    reg_iff hr1 hr2, Descent.allows_iff]
  constructor
  · rintro ⟨⟨b, hb, hbs⟩, ha⟩; exact ⟨b, hbs, ha, hb⟩
  · rintro ⟨b, hbs, ha, hb⟩; exact ⟨⟨b, hb, hbs⟩, ha⟩

/-- **Consumer**: the reduced view of `Reduce` (`reduceView`) and the direct route of `Ops`
(`es2`) retain the same edge list. -/
theorem es2_eq_reduceView {I : Input} {sh : Ops.Shape} {h : Array Nat}
    (hc : I.org.H.acyclicCheck = true)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) :
    es2 I sh = (reduceView I sh.edges sh.ℓ sh.dm (.d sh.x) (.d sh.y)).es := by
  simp only [es2, es1, reduceView]
  rw [region_eq_regList hc hr1 hr2, region_eq_regList hc hr1 hr2]

/-- A two-blob organization: atomic blob 0 holds bearers 0 and 1, atomic blob 1 holds bearer 2. -/
def H2 : FinHigraph 2 := ⟨fun _ => [], fun _ _ => 0, []⟩
def O2 : Org := ⟨2, H2, fun x => if x.val = 0 then [0, 1] else [2]⟩
/-- Description 0 has candidate bearer 0; description 1 has candidate bearer 1. -/
def I2 : Input := ⟨2, [[some 0], [some 1]], O2, [], [], [], []⟩

/-- **Information loss of the region.**  Two descriptions with different candidate bearers have
the same region (co-located bearers): the region cannot restore which bearer is meant, so a
question about the referent (an attribute gate of the endpoint, co-reference) needs the
per-bearer sections, which the direct route keeps (`Ops.route` uses `Reg b` per bearer). -/
theorem region_not_injective_bearer :
    region I2 .atomic (.d 0) = region I2 .atomic (.d 1) ∧ I2.bearers 0 ≠ I2.bearers 1 := by
  decide

/-- **Adding a candidate bearer widens a region** (revision invalidates a cone cached for the narrower
regions; narrowing reuse `Combined.tcone_narrow` only runs the other way). -/
theorem region_addCandidate (I : Input) (dm : Descent) (t : Tm) (d : Nat) (o : Option Nat)
    (a : Fin I.org.n) (ha : a ∈ region I dm t) : a ∈ region (Inquiry.addCandidate I d o) dm t := by
  cases t with
  | v k => exact ha
  | d i =>
    change a ∈ (ends I.org dm).filter
      (fun a => (I.org.constSet a).any (fun b => ((Inquiry.addCandidate I d o).bearers i).contains b))
    simp only [region, List.mem_filter, List.any_eq_true, List.contains_iff_mem] at ha ⊢
    obtain ⟨hend, b, hb, hbs⟩ := ha
    refine ⟨hend, b, hb, ?_⟩
    simp only [Input.bearers, List.mem_filterMap, id_eq] at hbs ⊢
    obtain ⟨x, hx, rfl⟩ := hbs
    exact ⟨_, Inquiry.candOf_addCandidate_sup I d i o _ hx, rfl⟩

/-- Strictly: adding candidate bearer 2 to description 0 adds blob 1 to its region. -/
theorem region_addCandidate_strict :
    (region I2 .atomic (.d 0)).map Fin.val = [0] ∧
      (region (Inquiry.addCandidate I2 0 (some 2)) .atomic (.d 0)).map Fin.val = [0, 1] := by
  decide

end Regions

end Ops.Region
