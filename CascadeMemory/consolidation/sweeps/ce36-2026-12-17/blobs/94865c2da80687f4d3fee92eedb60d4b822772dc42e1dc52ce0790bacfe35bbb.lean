import Ops.Class

/-!
# Ops.Direct — the reduced view evaluated directly, and the exact answer field

For a task in the class (`ClassOK`), the reduction composes the `Reduce` operations

  admitted-edge filter → context settlement (`Reduce.ctxEdges`) → candidate regions (`regC`,
  per candidate bearer) → route cone (`Reduce.cone`)

and the gates of the reduced edges are compiled over the `g` unsettled bearer-level variables.
The answer of one choice (argument referents `rx`, `ry`, mask `m`) is `ansAt`, computed by bitmap
reachability over the compiled reduced edges (`route`).

* `linkSem_iff_route` — in every admissible world, the **supplied** link relation
  (`Prep.LinkSem`) holds iff the reduced route holds under that world's mask: settlement, regions
  and cone are transported step by step, each by its own theorem (`gwalk_ctx_iff`,
  `gwalk_cone_iff`, `regC_get`).
* `possible_iff` — an answer is possible for the **request itself** iff the premises are
  feasible and some allowed choice and mask produce it.
* `evalPoss_correct` — the two direct plans compute exactly the request's semantic answer:
  `valuation` scans all `2^g` masks; `extremes` (applicable when the occurrences are unate) uses
  the two extreme masks only (`Ops.cg_mono`).
-/

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## Duplicate-free lists of variables -/

def nub {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc k => if k ∈ acc then acc else acc ++ [k]) []

theorem mem_foldl_nub {α : Type} [DecidableEq α] (k : α) :
    ∀ (l acc : List α), k ∈ l.foldl (fun acc k => if k ∈ acc then acc else acc ++ [k]) acc ↔
      k ∈ acc ∨ k ∈ l
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons]
    rw [mem_foldl_nub k l]
    by_cases ha : a ∈ acc
    · simp only [ha, ite_true, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl ha
        · exact Or.inr h
    · simp only [ha, ite_false, List.mem_append, List.mem_singleton, List.mem_cons]
      tauto

theorem mem_nub {α : Type} [DecidableEq α] (l : List α) (k : α) : k ∈ nub l ↔ k ∈ l := by
  unfold nub; rw [mem_foldl_nub]; simp

theorem length_foldl_nub {α : Type} [DecidableEq α] :
    ∀ (l acc : List α), (l.foldl (fun acc k => if k ∈ acc then acc else acc ++ [k]) acc).length ≤
      acc.length + l.length
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have := length_foldl_nub l (if a ∈ acc then acc else acc ++ [a])
    have h2 : (if a ∈ acc then acc else acc ++ [a]).length ≤ acc.length + 1 := by split <;> simp
    omega

theorem length_nub_le {α : Type} [DecidableEq α] (l : List α) : (nub l).length ≤ l.length := by
  unfold nub; have := length_foldl_nub l []; simpa using this

/-! ## The shape of a supported request -/

/-- The atoms of a presupposition that is a conjunction of `denotes` atoms (and `tt`). -/
def presupAtoms : Fml → Option (List Nat)
  | .tt => some []
  | .denotes (.d i) => some [i]
  | .and p q =>
    match presupAtoms p, presupAtoms q with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _ => none

theorem presupAtoms_sem (I : Input) (W : World) (L : List Law) (env : List Nat) :
    ∀ (φ : Fml) (ds : List Nat), presupAtoms φ = some ds →
      (fsem I W L env φ ↔ ∀ i ∈ ds, W.ref i ≠ none) := by
  intro φ
  induction φ with
  | tt => intro ds h; simp only [presupAtoms, Option.some.injEq] at h; subst h; rw [fsem]; simp
  | denotes t =>
    intro ds h
    cases t with
    | d i =>
      simp only [presupAtoms, Option.some.injEq] at h; subst h
      rw [fsem]; simp [Tm.eval]
    | v k => simp [presupAtoms] at h
  | and p q ihp ihq =>
    intro ds h
    simp only [presupAtoms] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      rw [fsem_and, ihp a ha, ihq b hb]
      simp only [List.mem_append]
      constructor
      · rintro ⟨h1, h2⟩ i (hi | hi)
        · exact h1 i hi
        · exact h2 i hi
      · intro h'; exact ⟨fun i hi => h' i (Or.inl hi), fun i hi => h' i (Or.inr hi)⟩
    · cases h
  | _ => intro ds h; simp [presupAtoms] at h

/-- The data of a supported request. -/
structure Shape where
  φ : Fml
  ds : List Nat
  x : Nat
  y : Nat
  name : Nat
  edges : List GEdge
  ℓ : Nat
  dm : Descent

/-! ## Search and lookup -/

def findC {α : Type} (p : α → Bool) : List α → Costed (Option α)
  | [] => ⟨none, 1⟩
  | a :: l => if p a then ⟨some a, 1⟩ else let r := findC p l; ⟨r.val, r.work + 1⟩

@[simp] theorem findC_val {α : Type} (p : α → Bool) : ∀ l : List α, (findC p l).val = l.find? p
  | [] => rfl
  | a :: l => by
    simp only [findC, List.find?_cons]
    cases p a <;> simp [findC_val p l]

theorem findC_work_le {α : Type} (p : α → Bool) : ∀ l : List α, (findC p l).work ≤ l.length + 1
  | [] => by simp [findC]
  | a :: l => by
    simp only [findC, List.length_cons]
    split
    · simp
    · have := findC_work_le p l; simp only [work_mk]; omega

def lookupC (S : Catalogue) (n : Nat) : Costed (Option Supply) :=
  let r := findC (fun p => p.1 == n) S
  ⟨r.val.map Prod.snd, r.work + 1⟩

@[simp] theorem lookupC_val (S : Catalogue) (n : Nat) : (lookupC S n).val = lookup S n := by
  simp [lookupC, lookup]

theorem lookupC_work_le (S : Catalogue) (n : Nat) : (lookupC S n).work ≤ S.length + 2 := by
  simp only [lookupC, work_mk]; have := findC_work_le (fun p : Nat × Supply => p.1 == n) S; omega

/-! ## The request's shape -/

def presupAtomsC : Fml → Costed (Option (List Nat))
  | .tt => ⟨some [], 1⟩
  | .denotes t => match t with
    | .d i => ⟨some [i], 1⟩
    | .v _ => ⟨none, 1⟩
  | .and p q =>
    let a := presupAtomsC p
    let b := presupAtomsC q
    ⟨match a.val, b.val with
      | some u, some v => some (u ++ v)
      | _, _ => none,
     a.work + b.work + (a.val.map List.length).getD 0 + 1⟩
  | _ => ⟨none, 1⟩

theorem presupAtomsC_val : ∀ φ : Fml, (presupAtomsC φ).val = presupAtoms φ := by
  intro φ
  induction φ with
  | tt => rfl
  | denotes t => cases t <;> rfl
  | and p q ihp ihq => simp only [presupAtomsC, ihp, ihq]; rfl
  | _ => rfl

theorem presupAtoms_length : ∀ (φ : Fml) (ds : List Nat), presupAtoms φ = some ds → ds.length ≤ φ.size := by
  intro φ
  induction φ with
  | tt => intro ds h; simp only [presupAtoms, Option.some.injEq] at h; subst h; simp
  | denotes t =>
    intro ds h; cases t with
    | d i => simp only [presupAtoms, Option.some.injEq] at h; subst h; simp [Fml.size]
    | v k => simp [presupAtoms] at h
  | and p q ihp ihq =>
    intro ds h
    simp only [presupAtoms] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      have := ihp a ha; have := ihq b hb
      simp only [List.length_append, Fml.size]; omega
    · cases h
  | _ => intro ds h; simp [presupAtoms] at h

theorem presupAtomsC_work_le : ∀ φ : Fml, (presupAtomsC φ).work ≤ φ.size * (φ.size + 1) := by
  intro φ
  induction φ with
  | tt => simp [presupAtomsC, Fml.size]
  | denotes t => cases t <;> simp [presupAtomsC, Fml.size]
  | and p q ihp ihq =>
    simp only [presupAtomsC, work_mk, Fml.size]
    have hl : ((presupAtomsC p).val.map List.length).getD 0 ≤ p.size := by
      rw [presupAtomsC_val]
      cases h : presupAtoms p with
      | none => simp
      | some a => simpa using presupAtoms_length p a h
    have e : (p.size + q.size + 1) * (p.size + q.size + 1 + 1) =
        p.size * (p.size + 1) + q.size * (q.size + 1) + (2 * p.size * q.size + 2 * p.size +
          2 * q.size + 2) := by ring
    rw [e]; omega
  | _ => simp only [presupAtomsC, Fml.size]; apply Nat.succ_le_of_lt; positivity

/-- Counted shape recognition. -/
def shapeC (S : Catalogue) (r : Request) : Costed (Option Shape) :=
  match r.presup, r.body with
  | .base φ, .slot n [.d x, .d y] =>
    let pa := presupAtomsC φ
    let lk := lookupC S n
    match pa.val, lk.val with
    | some ds, some (.link edges ℓ dm) =>
      let bad := anyC (fun i => ⟨!(i == x || i == y), 1⟩) ds
      ⟨if !bad.val then some ⟨φ, ds, x, y, n, edges, ℓ, dm⟩ else none,
       pa.work + lk.work + bad.work + 1⟩
    | _, _ => ⟨none, pa.work + lk.work + 1⟩
  | _, _ => ⟨none, 1⟩

/-- Recognize the shape (no semantic claim): the value of the counted recognition. -/
def shapeOf (S : Catalogue) (r : Request) : Option Shape := (shapeC S r).val

theorem shapeOf_spec {S : Catalogue} {r : Request} {sh : Shape} (h : shapeOf S r = some sh) :
    r.presup = .base sh.φ ∧ presupAtoms sh.φ = some sh.ds ∧ (∀ i ∈ sh.ds, i = sh.x ∨ i = sh.y) ∧
      r.body = .slot sh.name [.d sh.x, .d sh.y] ∧ lookup S sh.name = some (.link sh.edges sh.ℓ sh.dm) := by
  unfold shapeOf shapeC at h
  split at h
  · rename_i φ n x y hp hb
    simp only [presupAtomsC_val, lookupC_val] at h
    split at h
    · rename_i ds edges ℓ dm ha hl
      simp only [anyC_val] at h
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨hp, ha, fun i hi => ?_, hb, hl⟩
        simp only [Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hall
        have := hall i hi
        simp only [Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at this
        exact this
      · cases h
    · cases h
  · cases h

/-! ## The reduced view of a task -/

section View
variable (I : Input) (sh : Shape)

/-- Region of one bearer. -/
def Reg (b : Nat) : BM := (regC I.org.n (tabC I.org).val (subPairs I.org) sh.dm b).val

/-- Candidate region of a description: blobs in the region of one of its candidate bearers. -/
def regList (d : Nat) : List (Fin I.org.n) :=
  (List.finRange I.org.n).filter (fun a => (Cascade.Input.bearers I d).any (fun b => bget (Reg I sh b) a.val))

/-- Admitted edges after context settlement. -/
def es1 : List GEdge := ctxEdges (known I) (sh.dm.edgesOf I.org sh.edges)

/-- Reduced edges: `Reduce.cone` between the two candidate regions. -/
def es2 : List GEdge := cone I.org.n (es1 I sh) (regList I sh sh.x) (regList I sh sh.y) sh.ℓ

/-- Descriptions mentioned by the gates of the reduced edges. -/
def gds : List Nat := (es2 I sh).flatMap (fun e => e.gate.descs)

def SLof : List ((Nat × Nat) × Bool) := settledList I (known I)

/-- The unsettled bearer-level variables of a gate. -/
def gateVars (g : Gate) : List (Nat × Nat) :=
  g.atoms.filterMap (fun t => match fb I t.2.1 with
    | some b => if (stLookup (SLof I) (t.1, b)).isNone then some (t.1, b) else none
    | none => none)

/-- The variables of the gates of the reduced edges, without duplicates. -/
def Uof : List (Nat × Nat) := nub ((es2 I sh).flatMap (fun e => gateVars I e.gate))

def cgOf (g : Gate) : CGate := compile (fb I) (SLof I) (Uof I sh) g

/-- Reduced edges with compiled gates. -/
def ces : List (GEdge × CGate) := (es2 I sh).map (fun e => (e, cgOf I sh e.gate))

def onM (m : Nat) : GEdge × CGate → Costed Bool := fun p => cgEvalC m p.2

/-- Blobs reached from the region of `b` by `1 … ℓ` active reduced edges under mask `m`. -/
def reach (b m : Nat) : BM :=
  (reachWithinC I.org.n (fun p : GEdge × CGate => p.1.src) (fun p => p.1.dst) (onM m) (ces I sh)
    sh.ℓ (Reg I sh b)).val

def route (b c m : Nat) : Bool := (bMeetC I.org.n (reach I sh b m) (Reg I sh c)).val

def routeOpt (rx ry : Option Nat) (m : Nat) : Bool :=
  match rx, ry with
  | some b, some c => route I sh b c m
  | _, _ => false

def presupOK (rx ry : Option Nat) : Bool :=
  sh.ds.all (fun i => if i = sh.x then rx.isSome else if i = sh.y then ry.isSome else true)

/-- The answer of one choice. -/
def ansAt (rx ry : Option Nat) (m : Nat) : Ans :=
  if presupOK sh rx ry then (if routeOpt I sh rx ry m then .yes else .no) else .inapplicable

/-- The variable occurrences of the compiled gates of the reduced edges. -/
def occ : List (Nat × Bool) := (ces I sh).flatMap (fun p => cgOcc true p.2)

end View

/-- **The supported class.**  `Ops.classB` (in `Ops.Certified`) checks it **soundly**: if `classB`
passes, `ClassOK` holds at the returned rank array (`classB_sound`).  No completeness theorem is
provided: `classB` may reject an input in the class. -/
structure ClassOK (S : Catalogue) (I : Input) (r : Request) (sh : Shape) (h : Array Nat) : Prop where
  shape : shapeOf S r = some sh
  cons : ∀ c ∈ I.constraints, litConj c = true
  rank1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0
  rank2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n
  fixed : ∀ e ∈ es2 I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true
  iso : Isolated I (known I) (gds I sh)

/-! ## Transport along the reduction -/

section Transport
variable {I : Input} {sh : Shape} {h : Array Nat}

theorem cb_of_ref {W : World} (hW : Admissible I W) {d b : Nat} (hb : W.ref d = some b) :
    b ∈ Cascade.Input.bearers I d := by
  simp only [Cascade.Input.bearers, List.mem_filterMap, id_eq]
  exact ⟨some b, hb ▸ hW.dom d, rfl⟩

theorem mem_regList (d : Nat) (a : Fin I.org.n) :
    a ∈ regList I sh d ↔ ∃ b ∈ Cascade.Input.bearers I d, bget (Reg I sh b) a.val = true := by
  simp [regList, List.any_eq_true]

-- REUSE whole-goal probe: Ops.reg_iff
set_option maxHeartbeats 80000 in
#time example (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (b : Nat) (a : Fin I.org.n) :
    bget (Reg I sh b) a.val = true ↔ sh.dm.Allows I.org a ∧ ConstituentOf I.org.H I.org.μ a b := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Ops.reg_iff
theorem reg_iff (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (b : Nat) (a : Fin I.org.n) :
    bget (Reg I sh b) a.val = true ↔ sh.dm.Allows I.org a ∧ ConstituentOf I.org.H I.org.μ a b := by
  unfold Reg
  rw [regC_get I.org hr1 hr2]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨a.isLt, h1, h2⟩

theorem gwalk_cwalk_ces {W : World} {n : Nat} {es : List GEdge} {cg : GEdge → CGate} {m : Nat}
    (hg : ∀ e ∈ es, e.gate.Holds W → cgEval m (cg e) = true) {k : Nat} {a z : Fin n}
    (hw : GWalk W n es k a z) :
    CWalk (StepRel n (fun p : GEdge × CGate => p.1.src) (fun p => p.1.dst) (fun p => cgEvalC m p.2)
      (es.map (fun e => (e, cg e)))) k a.val z.val := by
  induction hw with
  | nil a => exact CWalk.nil _
  | @cons k a m' z e he hs hd hgt _ ih =>
    refine CWalk.cons ⟨m'.isLt, (e, cg e), List.mem_map.mpr ⟨e, he, rfl⟩, ?_, hs, hd⟩ ih
    simpa using hg e he hgt

theorem cwalk_gwalk_ces {W : World} {n : Nat} {es : List GEdge} {cg : GEdge → CGate} {m : Nat}
    (hg : ∀ e ∈ es, cgEval m (cg e) = true → e.gate.Holds W) {k a b : Nat}
    (hw : CWalk (StepRel n (fun p : GEdge × CGate => p.1.src) (fun p => p.1.dst)
      (fun p => cgEvalC m p.2) (es.map (fun e => (e, cg e)))) k a b) :
    ∀ ha : a < n, ∃ hb : b < n, GWalk W n es k ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction hw with
  | nil a => intro ha; exact ⟨ha, GWalk.nil _⟩
  | @cons k a m' b hst _ ih =>
    intro ha
    obtain ⟨hm, p, hp, hon, hs, hd⟩ := hst
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hb, hw'⟩ := ih hm
    exact ⟨hb, GWalk.cons e he hs hd (hg e he (by simpa using hon)) hw'⟩

/-- **The supplied link relation equals the reduced route** in an admissible world, for any mask
under which the compiled gates of the reduced edges agree with the world. -/
theorem linkSem_iff_route {W : World} (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat)
    (hg : ∀ e ∈ es2 I sh, (e.gate.Holds W ↔ cgEval m (cgOf I sh e.gate) = true)) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧ route I sh b c m = true := by
  have hK := known_sound hW
  constructor
  · rintro ⟨b, c, hb, hc, a, z, ha, hz, hcb, hcc, k, hk1, hk2, hw⟩
    refine ⟨b, c, hb, hc, ?_⟩
    have hRa := (reg_iff hr1 hr2 b a).mpr ⟨ha, hcb⟩
    have hRz := (reg_iff hr1 hr2 c z).mpr ⟨hz, hcc⟩
    have haS : a ∈ regList I sh sh.x := (mem_regList _ a).mpr ⟨b, cb_of_ref hW hb, hRa⟩
    have hzT : z ∈ regList I sh sh.y := (mem_regList _ z).mpr ⟨c, cb_of_ref hW hc, hRz⟩
    have hw1 : GWalk W I.org.n (es1 I sh) k a z := (gwalk_ctx_iff hK).mpr hw
    have hw2 : GWalk W I.org.n (es2 I sh) k a z := (gwalk_cone_iff haS hzT hk2).mpr hw1
    have hcw := gwalk_cwalk_ces (cg := fun e => cgOf I sh e.gate) (m := m)
      (fun e he hh => (hg e he).mp hh) hw2
    unfold route
    rw [bMeetC_val]
    refine ⟨z.val, z.isLt, ?_, hRz⟩
    unfold reach
    rw [reachWithinC_get]
    exact ⟨k, hk1, hk2, a.val, hRa, hcw⟩
  · rintro ⟨b, c, hb, hc, hroute⟩
    unfold route at hroute
    rw [bMeetC_val] at hroute
    obtain ⟨i, hi, hreach, hRi⟩ := hroute
    unfold reach at hreach
    rw [reachWithinC_get] at hreach
    obtain ⟨k, hk1, hk2, s, hRs, hcw⟩ := hreach
    have hs : s < I.org.n := by
      have := bget_lt hRs; unfold Reg at this; rwa [regC_size] at this
    obtain ⟨_, hw2⟩ := cwalk_gwalk_ces (W := W) (cg := fun e => cgOf I sh e.gate) (m := m)
      (fun e he hh => (hg e he).mpr hh) hcw hs
    have hRs' := (reg_iff hr1 hr2 b ⟨s, hs⟩).mp hRs
    have hRi' := (reg_iff hr1 hr2 c ⟨i, hi⟩).mp hRi
    have haS : (⟨s, hs⟩ : Fin I.org.n) ∈ regList I sh sh.x :=
      (mem_regList _ _).mpr ⟨b, cb_of_ref hW hb, hRs⟩
    have hzT : (⟨i, hi⟩ : Fin I.org.n) ∈ regList I sh sh.y :=
      (mem_regList _ _).mpr ⟨c, cb_of_ref hW hc, hRi⟩
    have hw1 := (gwalk_cone_iff haS hzT hk2).mp hw2
    have hw0 := (gwalk_ctx_iff hK).mp hw1
    exact ⟨b, c, hb, hc, ⟨s, hs⟩, ⟨i, hi⟩, hRs'.1, hRi'.1, hRs'.2, hRi'.2, k, hk1, hk2, hw0⟩

/-! ### Masks of worlds and gate agreement -/

/-- The mask an interpretation induces on the variables. -/
def maskW (U : List (Nat × Nat)) (W : World) : Nat :=
  maskOfFn (fun i => W.val (U.getD i (0, 0)).1 (U.getD i (0, 0)).2) U.length

theorem maskW_bit (U : List (Nat × Nat)) (W : World) {k : Nat × Nat} (hk : k ∈ U) :
    (maskW U W).testBit (U.idxOf k) = W.val k.1 k.2 := by
  have hlt := List.idxOf_lt_length_of_mem hk
  unfold maskW
  rw [maskOfFn_testBit _ _ _ hlt]
  have : U.getD (U.idxOf k) (0, 0) = k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]
  rw [this]

theorem maskW_lt (U : List (Nat × Nat)) (W : World) : maskW U W < 2 ^ U.length := maskOfFn_lt _ _

theorem mem_Uof {e : GEdge} (he : e ∈ es2 I sh) {a d : Nat} {v : Bool}
    (hat : (a, d, v) ∈ e.gate.atoms) {b : Nat} (hfb : fb I d = some b)
    (hst : stLookup (SLof I) (a, b) = none) : (a, b) ∈ Uof I sh := by
  unfold Uof
  rw [mem_nub]
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  unfold gateVars
  refine List.mem_filterMap.mpr ⟨(a, d, v), hat, ?_⟩
  simp [hfb, hst]

theorem Uof_fbs : ∀ k ∈ Uof I sh, k.2 ∈ FBS I (known I) (gds I sh) := by
  intro k hk
  unfold Uof at hk
  rw [mem_nub] at hk
  obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp hk
  unfold gateVars at hk
  obtain ⟨⟨a, d, v⟩, hat, hk⟩ := List.mem_filterMap.mp hk
  simp only at hk
  split at hk
  · rename_i b hfb
    split at hk
    · simp only [Option.some.injEq] at hk
      subst hk
      refine List.mem_filterMap.mpr ⟨d, List.mem_append_right _ ?_, hfb⟩
      exact List.mem_flatMap.mpr ⟨e, he, Gate.mem_descs_of_atom hat⟩
    · cases hk
  · cases hk

/-- Gate agreement for an admissible world and its own mask. -/
theorem agree_world (hfix : ∀ e ∈ es2 I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    {W : World} (hW : Admissible I W) :
    ∀ e ∈ es2 I sh, (e.gate.Holds W ↔ cgEval (maskW (Uof I sh) W) (cgOf I sh e.gate) = true) := by
  intro e he
  apply compile_correct
  intro a d v hat
  obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.mp (hfix e he d (Gate.mem_descs_of_atom hat))
  refine ⟨b, hfb, ref_of_fb hW hfb, fun w hw => stLookup_sound hW hw, fun hst => ?_⟩
  have hu := mem_Uof he hat hfb hst
  exact ⟨hu, (maskW_bit _ W hu).symm⟩

-- REUSE whole-goal probe: Ops.agree_mk
set_option maxHeartbeats 80000 in
#time example (hfix : ∀ e ∈ es2 I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    (hF : Feasible I (known I)) {rx ry : Option Nat}
    (hx : rx ∈ allowed I (known I) sh.x) (hy : ry ∈ allowed I (known I) sh.y)
    (hxy : sh.x = sh.y → rx = ry) (m : Nat) :
    ∀ e ∈ es2 I sh, (e.gate.Holds (mkWorld I (known I) (settledList I (known I)) (Uof I sh) sh.x sh.y rx ry m)
      ↔ cgEval m (cgOf I sh e.gate) = true) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Ops.agree_mk
/-- Gate agreement for a witness world. -/
theorem agree_mk (hfix : ∀ e ∈ es2 I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    (hF : Feasible I (known I)) {rx ry : Option Nat}
    (hx : rx ∈ allowed I (known I) sh.x) (hy : ry ∈ allowed I (known I) sh.y)
    (hxy : sh.x = sh.y → rx = ry) (m : Nat) :
    ∀ e ∈ es2 I sh, (e.gate.Holds (mkWorld I (known I) (settledList I (known I)) (Uof I sh) sh.x sh.y rx ry m)
      ↔ cgEval m (cgOf I sh e.gate) = true) := by
  intro e he
  apply compile_correct
  intro a d v hat
  obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.mp (hfix e he d (Gate.mem_descs_of_atom hat))
  refine ⟨b, hfb, mkWorld_ref_fixed hF hx hy hxy hfb, fun w hw => mkWorld_val_settled hw,
    fun hst => ?_⟩
  have hu := mem_Uof he hat hfb hst
  exact ⟨hu, mkWorld_val_var hst hu⟩

end Transport

/-! ## The exact answer field of the request -/

theorem presupOK_iff {sh : Shape} {W : World} (hds : ∀ i ∈ sh.ds, i = sh.x ∨ i = sh.y) :
    (∀ i ∈ sh.ds, W.ref i ≠ none) ↔ presupOK sh (W.ref sh.x) (W.ref sh.y) = true := by
  unfold presupOK
  rw [List.all_eq_true]
  apply forall_congr'; intro i; apply imp_congr_right; intro hi
  rcases hds i hi with rfl | rfl
  · simp [Option.isSome_iff_ne_none]
  · by_cases hxy : sh.y = sh.x
    · simp [hxy, Option.isSome_iff_ne_none]
    · simp [hxy, Option.isSome_iff_ne_none]

section Answer
variable {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}

/-- **One admissible world's answer to the request is the answer of its own choice.** -/
theorem rAnswer_eq_ansAt (hc : ClassOK S I r sh h) (σ : SlotInterp) (hσ : ExtendsAt σ S I)
    {W : World} (hW : Admissible I W) (m : Nat)
    (hg : ∀ e ∈ es2 I sh, (e.gate.Holds W ↔ cgEval m (cgOf I sh e.gate) = true)) :
    rAnswerOf σ I r W = ansAt I sh (W.ref sh.x) (W.ref sh.y) m := by
  obtain ⟨hp, ha, hds, hb, hl⟩ := shapeOf_spec hc.shape
  have hpre : rsem σ I W I.laws [] r.presup ↔ presupOK sh (W.ref sh.x) (W.ref sh.y) = true := by
    rw [hp, rsem, presupAtoms_sem I W I.laws [] sh.φ sh.ds ha]
    exact presupOK_iff hds
  have hbody : rsem σ I W I.laws [] r.body ↔ routeOpt I sh (W.ref sh.x) (W.ref sh.y) m = true := by
    rw [hb, rsem]
    simp only [List.map_cons, List.map_nil, Tm.eval]
    rw [hσ _ _ hl W]
    show LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔ _
    rw [linkSem_iff_route hW hc.rank1 hc.rank2 m hg]
    unfold routeOpt
    cases hx : W.ref sh.x <;> cases hy : W.ref sh.y <;> simp
  unfold rAnswerOf ansAt
  by_cases h1 : presupOK sh (W.ref sh.x) (W.ref sh.y) = true
  · rw [if_pos (hpre.mpr h1), if_pos h1]
    by_cases h2 : routeOpt I sh (W.ref sh.x) (W.ref sh.y) m = true
    · rw [if_pos (hbody.mpr h2), if_pos h2]
    · rw [if_neg (fun h' => h2 (hbody.mp h')), if_neg h2]
  · rw [if_neg (fun h' => h1 (hpre.mp h')), if_neg h1]

-- REUSE whole-goal probe: Ops.possible_iff
set_option maxHeartbeats 80000 in
#time example (hc : ClassOK S I r sh h) (σ : SlotInterp) (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (Uof I sh).length ∧ ansAt I sh rx ry m = a := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Ops.possible_iff
/-- **The possible answers of the request**, as finite choices. -/
theorem possible_iff (hc : ClassOK S I r sh h) (σ : SlotInterp) (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (Uof I sh).length ∧ ansAt I sh rx ry m = a := by
  constructor
  · rintro ⟨W, hW, hans⟩
    refine ⟨feasible_of_world hW, W.ref sh.x, ref_mem_allowed hW _, W.ref sh.y,
      ref_mem_allowed hW _, fun e => by rw [e], maskW (Uof I sh) W, maskW_lt _ _, ?_⟩
    rw [← rAnswer_eq_ansAt hc σ hσ hW _ (agree_world hc.fixed hW), hans]
  · rintro ⟨hF, rx, hx, ry, hy, hxy, m, _, hans⟩
    set W := mkWorld I (known I) (settledList I (known I)) (Uof I sh) sh.x sh.y rx ry m
    have hW : Admissible I W := mkWorld_admissible hc.cons hF hc.iso Uof_fbs hx hy hxy
    refine ⟨W, hW, ?_⟩
    rw [rAnswer_eq_ansAt hc σ hσ hW m (agree_mk hc.fixed hF hx hy hxy m)]
    rw [mkWorld_ref_x, mkWorld_ref_y hxy]
    exact hans

end Answer

/-! ## The two direct plans -/

/-- Direct solving plans over the reduced view. -/
inductive DPlan where
  /-- scan every mask of the `g` unsettled variables. -/
  | valuation
  /-- the all-enabling and all-disabling masks only (requires unate occurrences). -/
  | extremes
  deriving Repr, DecidableEq, Inhabited

section Plans
variable (I : Input) (sh : Shape)

def choices : List (Option Nat × Option Nat) :=
  if sh.x = sh.y then (allowed I (known I) sh.x).map (fun r => (r, r))
  else (allowed I (known I) sh.x).flatMap (fun rx => (allowed I (known I) sh.y).map (fun ry => (rx, ry)))

/-- `∃ m < N, p m` without a list. -/
def anyNat (p : Nat → Bool) (N : Nat) : Bool := (anyNatC (fun m => ⟨p m, 0⟩) N).val

def yesTest : DPlan → Option Nat × Option Nat → Bool
  | .valuation, c => anyNat (fun m => routeOpt I sh c.1 c.2 m) (2 ^ (Uof I sh).length)
  | .extremes, c => routeOpt I sh c.1 c.2 (maskTop (occ I sh) (Uof I sh).length)

def noTest : DPlan → Option Nat × Option Nat → Bool
  | .valuation, c => anyNat (fun m => !routeOpt I sh c.1 c.2 m) (2 ^ (Uof I sh).length)
  | .extremes, c => !routeOpt I sh c.1 c.2 (maskBot (occ I sh) (Uof I sh).length)

/-- **The direct evaluator**: the possible answers of the request. -/
def evalPoss (p : DPlan) (feas : Bool) : Poss :=
  if feas then
    ⟨(choices I sh).any (fun c => presupOK sh c.1 c.2 && yesTest I sh p c),
     (choices I sh).any (fun c => presupOK sh c.1 c.2 && noTest I sh p c),
     (choices I sh).any (fun c => !presupOK sh c.1 c.2)⟩
  else ⟨false, false, false⟩

end Plans

theorem anyNat_iff (p : Nat → Bool) (N : Nat) : anyNat p N = true ↔ ∃ m, m < N ∧ p m = true := by
  unfold anyNat; rw [anyNatC_val]

theorem mem_choices {I : Input} {sh : Shape} (c : Option Nat × Option Nat) :
    c ∈ choices I sh ↔ c.1 ∈ allowed I (known I) sh.x ∧ c.2 ∈ allowed I (known I) sh.y ∧
      (sh.x = sh.y → c.1 = c.2) := by
  unfold choices
  split
  · rename_i hxy
    simp only [List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨hr, hxy ▸ hr, fun _ => rfl⟩
    · rintro ⟨h1, _, h3⟩; exact ⟨c.1, h1, Prod.ext rfl (h3 hxy)⟩
  · rename_i hxy
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨rx, hx, ry, hy, rfl⟩; exact ⟨hx, hy, fun h => absurd h hxy⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨c.1, h1, c.2, h2, rfl⟩

/-! ### Monotone extremes -/

section Extremes
variable {I : Input} {sh : Shape}

theorem compile_occ_lt (fb' : Nat → Option Nat) (SL : List ((Nat × Nat) × Bool)) (U : List (Nat × Nat)) :
    ∀ g : Gate, (∀ a d v, (a, d, v) ∈ g.atoms → ∀ b, fb' d = some b → stLookup SL (a, b) = none →
      (a, b) ∈ U) → ∀ pol, ∀ o ∈ cgOcc pol (compile fb' SL U g), o.1 < U.length
  | .always, _, _, o, ho => by simp [compile, cgOcc] at ho
  | .attr a d v, hU, pol, o, ho => by
    simp only [compile] at ho
    split at ho
    · simp [cgOcc] at ho
    · rename_i b hb
      split at ho
      · simp [cgOcc] at ho
      · rename_i hst
        have hu := hU a d v (by simp [Gate.atoms]) b hb hst
        have := List.idxOf_lt_length_of_mem hu
        split at ho <;> simp only [cgOcc, List.mem_singleton] at ho <;> subst ho <;> exact this
  | .not g, hU, pol, o, ho => compile_occ_lt fb' SL U g hU (!pol) o (by simpa [compile, cgOcc] using ho)
  | .and g k, hU, pol, o, ho => by
    simp only [compile, cgOcc, List.mem_append] at ho
    rcases ho with ho | ho
    · exact compile_occ_lt fb' SL U g (fun a d v h => hU a d v (by simp [Gate.atoms, h])) pol o ho
    · exact compile_occ_lt fb' SL U k (fun a d v h => hU a d v (by simp [Gate.atoms, h])) pol o ho
  | .or g k, hU, pol, o, ho => by
    simp only [compile, cgOcc, List.mem_append] at ho
    rcases ho with ho | ho
    · exact compile_occ_lt fb' SL U g (fun a d v h => hU a d v (by simp [Gate.atoms, h])) pol o ho
    · exact compile_occ_lt fb' SL U k (fun a d v h => hU a d v (by simp [Gate.atoms, h])) pol o ho

theorem occ_lt : ∀ o ∈ occ I sh, o.1 < (Uof I sh).length := by
  intro o ho
  unfold occ at ho
  obtain ⟨p, hp, ho⟩ := List.mem_flatMap.mp ho
  unfold ces at hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact compile_occ_lt _ _ _ e.gate (fun a d v hat b hb hst => mem_Uof he hat hb hst) true o ho

theorem route_mono {m m' : Nat} (hle : MaskLE (occ I sh) m m') {b c : Nat}
    (h : route I sh b c m = true) : route I sh b c m' = true := by
  unfold route at h ⊢
  rw [bMeetC_val] at h ⊢
  obtain ⟨i, hi, hr, hc⟩ := h
  refine ⟨i, hi, ?_, hc⟩
  unfold reach at hr ⊢
  rw [reachWithinC_get] at hr ⊢
  obtain ⟨k, hk1, hk2, s, hs, hw⟩ := hr
  refine ⟨k, hk1, hk2, s, hs, CWalk.mono (fun a z hst => ?_) hw⟩
  obtain ⟨hz, p, hp, hon, h1, h2⟩ := hst
  refine ⟨hz, p, hp, ?_, h1, h2⟩
  simp only [onM, cgEvalC_val] at hon ⊢
  exact (cg_mono hle true p.2 (fun o ho => List.mem_flatMap.mpr ⟨p, hp, ho⟩)).1 rfl hon

theorem routeOpt_mono {m m' : Nat} (hle : MaskLE (occ I sh) m m') {rx ry : Option Nat}
    (h : routeOpt I sh rx ry m = true) : routeOpt I sh rx ry m' = true := by
  unfold routeOpt at h ⊢
  cases rx <;> cases ry <;> simp_all [route_mono hle]

theorem extremes_yes (hu : Unate (occ I sh)) (rx ry : Option Nat) :
    (∃ m, m < 2 ^ (Uof I sh).length ∧ routeOpt I sh rx ry m = true) ↔
      routeOpt I sh rx ry (maskTop (occ I sh) (Uof I sh).length) = true :=
  ⟨fun ⟨m, _, hm⟩ => routeOpt_mono (maskLE_top hu occ_lt m) hm,
   fun h => ⟨_, maskOfFn_lt _ _, h⟩⟩

theorem extremes_no (hu : Unate (occ I sh)) (rx ry : Option Nat) :
    (∃ m, m < 2 ^ (Uof I sh).length ∧ routeOpt I sh rx ry m = false) ↔
      routeOpt I sh rx ry (maskBot (occ I sh) (Uof I sh).length) = false := by
  constructor
  · rintro ⟨m, _, hm⟩
    cases e : routeOpt I sh rx ry (maskBot (occ I sh) (Uof I sh).length)
    · rfl
    · have := routeOpt_mono (maskLE_bot hu occ_lt m) e; rw [hm] at this; cases this
  · intro h; exact ⟨_, maskOfFn_lt _ _, h⟩

end Extremes

/-- Applicability of a direct plan. -/
def DPlan.OK (I : Input) (sh : Shape) : DPlan → Prop
  | .valuation => True
  | .extremes => Unate (occ I sh)

open Classical in
/-- **Exactness of the direct evaluator**: for every applicable plan, the evaluator's verdict is
the semantic answer of the request under the same admitted premises. -/
theorem evalPoss_correct {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}
    (hc : ClassOK S I r sh h) (p : DPlan) (hp : p.OK I sh) (feas : Bool)
    (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (evalPoss I sh p feas) = rSemanticAnswer σ I r := by
  unfold rSemanticAnswer
  congr 1
  have key : ∀ a, RPossible σ I r a ↔ feas = true ∧ ∃ c ∈ choices I sh, ∃ m,
      m < 2 ^ (Uof I sh).length ∧ ansAt I sh c.1 c.2 m = a := by
    intro a
    rw [possible_iff hc σ hσ a, hfeas]
    constructor
    · rintro ⟨hF, rx, hx, ry, hy, hxy, m, hm, ha⟩
      exact ⟨hF, (rx, ry), (mem_choices _).mpr ⟨hx, hy, hxy⟩, m, hm, ha⟩
    · rintro ⟨hF, c, hc', m, hm, ha⟩
      obtain ⟨hx, hy, hxy⟩ := (mem_choices c).mp hc'
      exact ⟨hF, c.1, hx, c.2, hy, hxy, m, hm, ha⟩
  have hyes : ∀ c : Option Nat × Option Nat, (yesTest I sh p c = true ↔
      ∃ m, m < 2 ^ (Uof I sh).length ∧ routeOpt I sh c.1 c.2 m = true) := by
    intro c
    cases p with
    | valuation => simp only [yesTest]; rw [anyNat_iff]
    | extremes => simp only [yesTest]; exact (extremes_yes hp c.1 c.2).symm
  have hno : ∀ c : Option Nat × Option Nat, (noTest I sh p c = true ↔
      ∃ m, m < 2 ^ (Uof I sh).length ∧ routeOpt I sh c.1 c.2 m = false) := by
    intro c
    cases p with
    | valuation => simp only [noTest]; rw [anyNat_iff]; simp
    | extremes => simp only [noTest, Bool.not_eq_true']; exact (extremes_no hp c.1 c.2).symm
  have hpos : 0 < 2 ^ (Uof I sh).length := Nat.two_pow_pos _
  unfold evalPoss
  cases hf : feas
  · have : ∀ a, ¬ RPossible σ I r a := fun a h' => by rw [key, hf] at h'; exact absurd h'.1 (by simp)
    simp [this]
  · simp only [ite_true]
    congr 1
    · apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, key]
      simp only [hf, true_and, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨c, hc', h1, h2⟩
        obtain ⟨m, hm, hr⟩ := (hyes c).mp h2
        exact ⟨c, hc', m, hm, by simp [ansAt, h1, hr]⟩
      · rintro ⟨c, hc', m, hm, ha⟩
        unfold ansAt at ha
        split at ha
        · rename_i h1
          split at ha
          · rename_i h2; exact ⟨c, hc', h1, (hyes c).mpr ⟨m, hm, h2⟩⟩
          · cases ha
        · cases ha
    · apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, key]
      simp only [hf, true_and, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨c, hc', h1, h2⟩
        obtain ⟨m, hm, hr⟩ := (hno c).mp h2
        exact ⟨c, hc', m, hm, by simp [ansAt, h1, hr]⟩
      · rintro ⟨c, hc', m, hm, ha⟩
        unfold ansAt at ha
        split at ha
        · rename_i h1
          split at ha
          · cases ha
          · rename_i h2
            exact ⟨c, hc', h1, (hno c).mpr ⟨m, hm, by simpa using h2⟩⟩
        · cases ha
    · apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, key]
      simp only [hf, true_and, List.any_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨c, hc', h1⟩
        exact ⟨c, hc', 0, hpos, by simp [ansAt, h1]⟩
      · rintro ⟨c, hc', m, _, ha⟩
        unfold ansAt at ha
        split at ha
        · split at ha <;> cases ha
        · rename_i h1; exact ⟨c, hc', by simpa using h1⟩

end Ops
