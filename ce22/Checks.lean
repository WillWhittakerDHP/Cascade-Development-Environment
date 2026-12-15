import Combined.PublicClass

/-!
# CE-22 checks: which T-declarations are the Ops declarations restated

Part A answers research question `ems42gcz`: for the fields of `Ready` that the cone stage does not
touch, the T-preparation and the Ops preparation produce definitionally equal values (`rfl`).
`isoBH` is definitionally `isoB`.

Part B: the T-view's semantic objects are definitionally the Ops objects computed on a different
edge list, i.e. the copy is an instantiation and not a new definition.

Part C: the remaining es2-dependent fields are not equal in general — `cone` and `tcone` differ on
the release's own control `Combined.diamond99`.
-/

namespace CE22.Checks
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph Combined Combined.Public

variable (I : Input) (sh : Shape) (CT : Nat)

/-! ## A. Fields untouched by the cone stage: `rdTOf` and `rdOf` agree by `rfl` -/

example : (rdTOf I sh CT).hgt = (rdOf I sh CT).hgt := rfl
example : (rdTOf I sh CT).K = (rdOf I sh CT).K := rfl
example : (rdTOf I sh CT).es0 = (rdOf I sh CT).es0 := rfl
example : (rdTOf I sh CT).es1 = (rdOf I sh CT).es1 := rfl
example : (rdTOf I sh CT).cbx = (rdOf I sh CT).cbx := rfl
example : (rdTOf I sh CT).cby = (rdOf I sh CT).cby := rfl
example : (rdTOf I sh CT).regs = (rdOf I sh CT).regs := rfl
example : (rdTOf I sh CT).Sx = (rdOf I sh CT).Sx := rfl
example : (rdTOf I sh CT).Ty = (rdOf I sh CT).Ty := rfl
example : (rdTOf I sh CT).ld = (rdOf I sh CT).ld := rfl
example : (rdTOf I sh CT).SL = (rdOf I sh CT).SL := rfl
example : (rdTOf I sh CT).ax = (rdOf I sh CT).ax := rfl
example : (rdTOf I sh CT).ay = (rdOf I sh CT).ay := rfl
example : (rdTOf I sh CT).chs = (rdOf I sh CT).chs := rfl
example : (rdTOf I sh CT).feas = (rdOf I sh CT).feas := rfl
example : (rdTOf I sh CT).consOK = (rdOf I sh CT).consOK := rfl
example : (rdTOf I sh CT).rankOK = (rdOf I sh CT).rankOK := rfl

/-- `isoBH` is `Ops.isoB` (the let-binding is transparent to the kernel). -/
theorem isoBH_eq_isoB (T : Array (List (Option Nat))) : isoBH I T = isoB I T := rfl

/-- Hence the T-lemma for a shared field is literally the Ops lemma (example: `rdT_Sx_get`). -/
example (s : Nat) : bget (rdTOf I sh CT).Sx s = true ↔ ∃ a ∈ regList I sh sh.x, a.val = s :=
  rd_Sx_get I sh CT s

example : (rdTOf I sh CT).feas = true ↔ Feasible I (known I) := rd_feas I sh CT

/-! ## B. The T-view objects are the Ops recipe on another edge list -/

/-- `UT` is the `Uof` recipe applied to `es2T` (definitional). -/
example : UT I sh = nub ((es2T I sh).flatMap (fun e => gateVars I e.gate)) := rfl
example : gdsT I sh = (es2T I sh).flatMap (fun e => e.gate.descs) := rfl
/-- `routeT` is the release's own generic route `routeGCap` at `(es2T, cgT)`. -/
example (b c m : Nat) : routeT I sh b c m = routeGCap I sh (es2T I sh) (cgT I sh) b c m := rfl
/-- and `Ops.route` is the same generic route at `(es2, cgOf)` — by a theorem, not `rfl`
(uncapped vs capped reach, `Combined.route_cap`). -/
example (b c m : Nat) : route I sh b c m = routeGCap I sh (es2 I sh) (cgOf I sh) b c m :=
  route_cap I sh b c m

/-! ## C. The es2-dependent fields genuinely differ: `tcone` prunes what `cone` keeps -/

example : cone 4 diamond99 [0] [3] 2 ≠ tcone 4 diamond99 [0] [3] 2 := by decide

end CE22.Checks
