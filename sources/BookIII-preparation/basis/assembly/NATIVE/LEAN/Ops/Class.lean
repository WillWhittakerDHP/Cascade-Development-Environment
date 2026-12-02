import Ops.Gates

/-!
# Ops.Class — the supported class: premises that are literals, gates over fixed descriptions

The certified path (`Ops.Certified`) answers polar requests `presup ⟹ slot n [x, y]` with a
gated link supply, for inputs in which

* every world-restricting constraint is a conjunction of attribute literals (`litConj`), so the
  constraints and the reports mean **exactly** their literals (`lits_iff`; `known` from
  `Reduce.Context`);
* every description a gate of the reduced view mentions is *fixed* — it has exactly one candidate
  referent and that candidate refers (`fb`);
* every literal description that is not fixed is *isolated*: its candidate bearers are disjoint
  from the fixed bearers and from every other such description's (`Isolated`).  Partial and
  unresolved reference of the request's own arguments is allowed (they need not be literal at
  all), as is partial reference of an isolated literal description.

Under these conditions the admissible interpretations are exactly described by finite choices:
the two arguments' referents among their *allowed* candidates (`allowed`), and a value for each
of the `g` unsettled bearer-level variables (`mkWorld` constructs a witness for every choice,
`mkWorld_admissible`).  A remote inconsistency is not lost: `Feasible` quantifies over **all**
declared descriptions and all literal descriptions, whether or not they occur in the request.
-/

namespace Ops
open Cascade Prep Reduce Costed Cascade.FinHigraph

/-! ## 1. Literal constraints and reports mean exactly their literals -/

/-- A conjunction of attribute literals about literal descriptions. -/
def litConj : Fml → Bool
  | .tt => true
  | .and p q => litConj p && litConj q
  | .attrIs _ (.d _) _ => true
  | .not (.attrIs _ (.d _) _) => true
  | _ => false

theorem litConj_not {p : Fml} (h : litConj (.not p) = true) : ∃ a i v, p = .attrIs a (.d i) v := by
  cases p
  all_goals try (simp [litConj] at h; done)
  case attrIs a t v =>
    cases t with
    | d i => exact ⟨a, i, v, rfl⟩
    | v k => simp [litConj] at h

theorem litConj_exact (I : Input) (W : World) (L : List Law) (env : List Nat) :
    ∀ c : Fml, litConj c = true → (fsem I W L env c ↔ ∀ l ∈ litsOfFml c, l.Holds W) := by
  intro c
  induction c with
  | tt => intro _; rw [fsem]; simp [litsOfFml]
  | ff => intro h; simp [litConj] at h
  | not p _ =>
    intro h
    obtain ⟨a, i, v, rfl⟩ := litConj_not h
    rw [fsem_not, fsem]
    simp [litsOfFml, litOfAtom, Lit.Holds, Tm.eval]
  | and p q ihp ihq =>
    intro h
    simp only [litConj, Bool.and_eq_true] at h
    rw [fsem_and, ihp h.1, ihq h.2]
    simp only [litsOfFml, List.mem_append]
    constructor
    · rintro ⟨h1, h2⟩ l (hl | hl)
      · exact h1 l hl
      · exact h2 l hl
    · intro h'; exact ⟨fun l hl => h' l (Or.inl hl), fun l hl => h' l (Or.inr hl)⟩
  | or p q _ _ => intro h; simp [litConj] at h
  | denotes t => intro h; simp [litConj] at h
  | exists_ b => intro h; simp [litConj] at h
  | refIs t b => intro h; simp [litConj] at h
  | coref t u => intro h; simp [litConj] at h
  | attrIs a t v =>
    intro h
    cases t with
    | d i => rw [fsem]; simp [litsOfFml, litOfAtom, Lit.Holds, Tm.eval]
    | v k => simp [litConj] at h
  | constituent X t => intro h; simp [litConj] at h
  | member X t => intro h; simp [litConj] at h
  | inComponent X c t => intro h; simp [litConj] at h
  | reaches t Y ℓ => intro h; simp [litConj] at h
  | law i args => intro h; simp [litConj] at h
  | allQ κ p _ _ => intro h; simp [litConj] at h
  | someQ κ p _ _ => intro h; simp [litConj] at h

theorem report_exact (I : Input) (W : World) (r : Report) :
    reportHolds W r (I.policyOf r.source) ↔ ∀ l ∈ litsOfReport I r, l.Holds W := by
  unfold litsOfReport
  rcases hp : I.policyOf r.source with _ | _ | _
  · simp [reportHolds]
  · simp only [reportHolds, List.mem_singleton, forall_eq, Lit.Holds, Bool.false_eq_true]
    constructor
    · rintro h ⟨b, hb, hv⟩
      have := h b hb; rw [this] at hv
      cases hc : r.claim <;> simp [hc] at hv
    · intro h b hb
      cases hv : W.val r.attr b <;> cases hc : r.claim
      all_goals first | rfl | exact absurd ⟨b, hb, by simp [hv, hc]⟩ h
  · simp [reportHolds, Lit.Holds]

/-- **Under literal constraints, the admitted premises are exactly the admitted literals.** -/
theorem lits_iff (I : Input) (W : World) (hc : ∀ c ∈ I.constraints, litConj c = true) :
    ((∀ c ∈ I.constraints, fsem I W I.laws [] c) ∧
      (∀ r ∈ I.reports, reportHolds W r (I.policyOf r.source))) ↔ ∀ l ∈ known I, l.Holds W := by
  simp only [known, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨h1, h2⟩ l (⟨c, hcm, hl⟩ | ⟨r, hr, hl⟩)
    · exact ((litConj_exact I W I.laws [] c (hc c hcm)).mp (h1 c hcm)) l hl
    · exact ((report_exact I W r).mp (h2 r hr)) l hl
  · intro h
    exact ⟨fun c hcm => (litConj_exact I W I.laws [] c (hc c hcm)).mpr
        (fun l hl => h l (Or.inl ⟨c, hcm, hl⟩)),
      fun r hr => (report_exact I W r).mpr (fun l hl => h l (Or.inr ⟨r, hr, hl⟩))⟩

/-! ## 2. Fixed descriptions -/

def fixedOf : List (Option Nat) → Option Nat
  | [some b] => some b
  | _ => none

theorem fixedOf_eq {cs : List (Option Nat)} {b : Nat} (h : fixedOf cs = some b) : cs = [some b] := by
  unfold fixedOf at h
  split at h
  · cases h; rfl
  · cases h

/-- The fixed bearer of a description: its single referring candidate, if it has exactly one. -/
def fb (I : Input) (d : Nat) : Option Nat := fixedOf (I.candOf d)

theorem ref_of_fb {I : Input} {W : World} (hW : Admissible I W) {d b : Nat} (h : fb I d = some b) :
    W.ref d = some b := by
  have := hW.dom d
  rw [fixedOf_eq h] at this
  simpa using this

/-! ## 3. Literals at bearer level -/

/-- The value a literal requires of its bearer's attribute when its description refers. -/
def req (l : Lit) : Bool := if l.pos then l.v else !l.v

theorem lit_holds_some {W : World} {l : Lit} {b : Nat} (hr : W.ref l.d = some b) :
    l.Holds W ↔ W.val l.a b = req l := by
  unfold Lit.Holds req
  cases hp : l.pos
  · simp only [hr, Option.some.injEq, exists_eq_left', Bool.false_eq_true, ite_false]
    cases W.val l.a b <;> cases l.v <;> simp
  · simp [hr]

theorem lit_holds_none {W : World} {l : Lit} (hr : W.ref l.d = none) :
    l.Holds W ↔ l.pos = false := by
  unfold Lit.Holds
  cases l.pos <;> simp [hr]

section Analysis
variable (I : Input) (K : List Lit)

def litDs : List Nat := K.map Lit.d

/-- Settled bearer-level variables: literals about fixed descriptions. -/
def settledList : List ((Nat × Nat) × Bool) :=
  K.filterMap (fun l => (fb I l.d).map (fun b => ((l.a, b), req l)))

def SLConsistent (SL : List ((Nat × Nat) × Bool)) : Prop :=
  ∀ p ∈ SL, ∀ q ∈ SL, p.1 = q.1 → p.2 = q.2

/-- Are a description's own literals jointly satisfiable at a referent? -/
def satAt (d : Nat) : Option Nat → Bool
  | none => K.all (fun l => l.d != d || !l.pos)
  | some _ => K.all (fun l1 => K.all (fun l2 =>
      l1.d != d || l2.d != d || l1.a != l2.a || req l1 == req l2))

/-- A literal description that is not fixed. -/
def isFreeLit (d : Nat) : Bool := (fb I d).isNone && (litDs K).contains d

/-- **Allowed referents**: for a free literal description, the candidates at which its own
literals are satisfiable; otherwise all candidates. -/
def allowed (d : Nat) : List (Option Nat) :=
  if isFreeLit I K d then (I.candOf d).filter (satAt K d) else I.candOf d

/-- **Global feasibility** (every declared and every literal description has an allowed referent,
and the settled values do not conflict). -/
def Feasible : Prop :=
  (∀ d, d < I.nDesc → allowed I K d ≠ []) ∧ (∀ d ∈ litDs K, allowed I K d ≠ []) ∧
    SLConsistent (settledList I K)

/-- Fixed bearers of literal and gate descriptions. -/
def FBS (gds : List Nat) : List Nat := (litDs K ++ gds).filterMap (fb I)

/-- **Isolation** of free literal descriptions. -/
def Isolated (gds : List Nat) : Prop :=
  ∀ d, isFreeLit I K d = true →
    (∀ b ∈ Cascade.Input.bearers I d, b ∉ FBS I K gds) ∧
    ∀ d', isFreeLit I K d' = true → d' ≠ d → ∀ b ∈ Cascade.Input.bearers I d, b ∉ Cascade.Input.bearers I d'

/-- The value of an isolated bearer's attribute: the one its own description's literals need. -/
def isoVal (a b : Nat) : Bool :=
  match K.find? (fun l => isFreeLit I K l.d && (Cascade.Input.bearers I l.d).contains b && l.a == a) with
  | some l => req l
  | none => false

/-- **The witness world** of a choice: argument referents `rx`, `ry` and a mask `m` for the
variables `U`; every other description gets its first allowed referent. -/
def mkWorld (SL : List ((Nat × Nat) × Bool)) (U : List (Nat × Nat)) (x y : Nat)
    (rx ry : Option Nat) (m : Nat) : World where
  ref d := if d = x then rx else if d = y then ry else (allowed I K d).headD none
  ex _ := true
  val a b :=
    match stLookup SL (a, b) with
    | some w => w
    | none => if (a, b) ∈ U then m.testBit (U.idxOf (a, b)) else isoVal I K a b

end Analysis

theorem allowed_sub {I : Input} {K : List Lit} {d : Nat} {r : Option Nat}
    (h : r ∈ allowed I K d) : r ∈ I.candOf d := by
  unfold allowed at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem allowed_fixed {I : Input} {K : List Lit} {d b : Nat} (h : fb I d = some b) :
    allowed I K d = [some b] := by
  have hn : isFreeLit I K d = false := by simp [isFreeLit, h]
  unfold allowed; rw [hn]; simp only [Bool.false_eq_true, ite_false]
  exact fixedOf_eq h

theorem candOf_ge {I : Input} {d : Nat} (h : ¬ d < I.nDesc) : I.candOf d = [none] := by
  simp [Input.candOf, h]

theorem allowed_ne_nil {I : Input} {K : List Lit} (hF : Feasible I K) (d : Nat) :
    allowed I K d ≠ [] := by
  by_cases h1 : d < I.nDesc
  · exact hF.1 d h1
  · by_cases h2 : d ∈ litDs K
    · exact hF.2.1 d h2
    · have hn : isFreeLit I K d = false := by
        simp only [isFreeLit, Bool.and_eq_false_iff]
        right; simpa using h2
      unfold allowed; rw [hn, candOf_ge h1]; simp

theorem stLookup_some {SL : List ((Nat × Nat) × Bool)} {k : Nat × Nat} {w : Bool}
    (h : stLookup SL k = some w) : ∃ p ∈ SL, p.1 = k ∧ p.2 = w := by
  unfold stLookup at h
  cases hf : SL.find? (fun p => p.1 == k) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    exact ⟨p, h1, h2, h⟩

theorem stLookup_none_of_mem {SL : List ((Nat × Nat) × Bool)} {p : (Nat × Nat) × Bool}
    (hp : p ∈ SL) : stLookup SL p.1 ≠ none := by
  unfold stLookup
  cases hf : SL.find? (fun q => q.1 == p.1) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf p hp)
  | some q => simp

theorem mem_settledList {I : Input} {K : List Lit} {p : (Nat × Nat) × Bool} :
    p ∈ settledList I K ↔ ∃ l ∈ K, ∃ b, fb I l.d = some b ∧ p = ((l.a, b), req l) := by
  simp only [settledList, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨l, hl, b, hb, rfl⟩; exact ⟨l, hl, b, hb, rfl⟩
  · rintro ⟨l, hl, b, hb, rfl⟩; exact ⟨l, hl, b, hb, rfl⟩

/-- In an admissible world every settled value is right. -/
theorem stLookup_sound {I : Input} {W : World} (hW : Admissible I W) {a b : Nat} {w : Bool}
    (h : stLookup (settledList I (known I)) (a, b) = some w) : W.val a b = w := by
  obtain ⟨p, hp, hk, hw⟩ := stLookup_some h
  obtain ⟨l, hl, b', hb', rfl⟩ := mem_settledList.mp hp
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  subst hw
  exact (lit_holds_some (ref_of_fb hW hb')).mp (known_sound hW l hl)

/-! ## 4. Every admissible world chooses allowed referents and is feasible -/

theorem satAt_of_world {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) (d : Nat) :
    satAt K d (W.ref d) = true := by
  cases hr : W.ref d with
  | none =>
    simp only [satAt, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
    intro l hl
    by_cases hd : l.d = d
    · right; subst hd; exact (lit_holds_none hr).mp (hK l hl)
    · left; exact hd
  | some b =>
    simp only [satAt, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    intro l1 h1 l2 h2
    by_cases hd1 : l1.d = d
    · by_cases hd2 : l2.d = d
      · by_cases ha : l1.a = l2.a
        · right
          have e1 := (lit_holds_some (hd1 ▸ hr)).mp (hK l1 h1)
          have e2 := (lit_holds_some (hd2 ▸ hr)).mp (hK l2 h2)
          rw [ha] at e1; rw [← e1, ← e2]
        · left; right; exact ha
      · left; left; right; exact hd2
    · left; left; left; exact hd1

theorem ref_mem_allowed {I : Input} {W : World} (hW : Admissible I W) (d : Nat) :
    W.ref d ∈ allowed I (known I) d := by
  unfold allowed
  split
  · exact List.mem_filter.mpr ⟨hW.dom d, satAt_of_world (known_sound hW) d⟩
  · exact hW.dom d

theorem feasible_of_world {I : Input} {W : World} (hW : Admissible I W) : Feasible I (known I) := by
  refine ⟨fun d _ h => ?_, fun d _ h => ?_, ?_⟩
  · have := ref_mem_allowed hW d; rw [h] at this; cases this
  · have := ref_mem_allowed hW d; rw [h] at this; cases this
  · intro p hp q hq hpq
    obtain ⟨l1, h1, b1, hb1, rfl⟩ := mem_settledList.mp hp
    obtain ⟨l2, h2, b2, hb2, rfl⟩ := mem_settledList.mp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨ha, hb⟩ := hpq
    subst hb
    have e1 := (lit_holds_some (ref_of_fb hW hb1)).mp (known_sound hW l1 h1)
    have e2 := (lit_holds_some (ref_of_fb hW hb2)).mp (known_sound hW l2 h2)
    simp only
    rw [← e1, ← e2, ha]

/-! ## 5. The witness world is admissible -/

section Witness
variable {I : Input} {K : List Lit} {U : List (Nat × Nat)} {x y : Nat} {rx ry : Option Nat}
  {m : Nat} {gds : List Nat}

theorem mkWorld_ref_mem (hF : Feasible I K) (hx : rx ∈ allowed I K x) (hy : ry ∈ allowed I K y)
    (hxy : x = y → rx = ry) (d : Nat) :
    (mkWorld I K (settledList I K) U x y rx ry m).ref d ∈ allowed I K d := by
  simp only [mkWorld]
  by_cases h1 : d = x
  · subst h1; simp [hx]
  · by_cases h2 : d = y
    · subst h2; simp [h1, hy]
    · simp only [h1, h2, ite_false]
      cases ha : allowed I K d with
      | nil => exact absurd ha (allowed_ne_nil hF d)
      | cons r rs => simp

theorem mkWorld_ref_x : (mkWorld I K (settledList I K) U x y rx ry m).ref x = rx := by
  simp [mkWorld]

theorem mkWorld_ref_y (hxy : x = y → rx = ry) :
    (mkWorld I K (settledList I K) U x y rx ry m).ref y = ry := by
  by_cases h : y = x
  · subst h; simp [mkWorld, hxy rfl]
  · simp [mkWorld, h]

theorem mkWorld_ref_fixed (hF : Feasible I K) (hx : rx ∈ allowed I K x) (hy : ry ∈ allowed I K y)
    (hxy : x = y → rx = ry) {d b : Nat} (h : fb I d = some b) :
    (mkWorld I K (settledList I K) U x y rx ry m).ref d = some b := by
  have := mkWorld_ref_mem (U := U) (m := m) hF hx hy hxy d
  rw [allowed_fixed h] at this
  simpa using this

theorem mkWorld_val_settled {a b : Nat} {w : Bool} (h : stLookup (settledList I K) (a, b) = some w) :
    (mkWorld I K (settledList I K) U x y rx ry m).val a b = w := by
  simp [mkWorld, h]

theorem mkWorld_val_var {a b : Nat} (h : stLookup (settledList I K) (a, b) = none)
    (hu : (a, b) ∈ U) :
    (mkWorld I K (settledList I K) U x y rx ry m).val a b = m.testBit (U.idxOf (a, b)) := by
  simp [mkWorld, h, hu]

/-- Every admitted literal holds in the witness world. -/
theorem mkWorld_lits (hF : Feasible I K) (hiso : Isolated I K gds)
    (hU : ∀ k ∈ U, k.2 ∈ FBS I K gds)
    (hx : rx ∈ allowed I K x) (hy : ry ∈ allowed I K y) (hxy : x = y → rx = ry) :
    ∀ l ∈ K, l.Holds (mkWorld I K (settledList I K) U x y rx ry m) := by
  intro l hl
  set W := mkWorld I K (settledList I K) U x y rx ry m with hWdef
  cases hfb : fb I l.d with
  | some b =>
    have hr : W.ref l.d = some b := mkWorld_ref_fixed hF hx hy hxy hfb
    rw [lit_holds_some hr]
    have hp : ((l.a, b), req l) ∈ settledList I K := mem_settledList.mpr ⟨l, hl, b, hfb, rfl⟩
    have hne := stLookup_none_of_mem hp
    simp only at hne
    cases hs : stLookup (settledList I K) (l.a, b) with
    | none => exact absurd hs hne
    | some w =>
      rw [mkWorld_val_settled hs]
      obtain ⟨q, hq, hqk, hqw⟩ := stLookup_some hs
      rw [← hqw]
      exact hF.2.2 q hq _ hp hqk
  | none =>
    have hfree : isFreeLit I K l.d = true := by
      simp [isFreeLit, hfb, litDs, List.contains_iff_mem]
      exact ⟨l, hl, rfl⟩
    have hmem := mkWorld_ref_mem (U := U) (m := m) hF hx hy hxy l.d
    unfold allowed at hmem
    rw [hfree] at hmem
    simp only [ite_true, List.mem_filter] at hmem
    obtain ⟨hcand, hsat⟩ := hmem
    cases hr : W.ref l.d with
    | none =>
      rw [lit_holds_none hr]
      rw [hr] at hsat
      simp only [satAt, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true'] at hsat
      rcases hsat l hl with h | h
      · exact absurd rfl h
      · exact h
    | some b =>
      rw [lit_holds_some hr]
      have hbcb : b ∈ Cascade.Input.bearers I l.d := by
        simp only [Cascade.Input.bearers, List.mem_filterMap, id_eq]; exact ⟨some b, hr ▸ hcand, rfl⟩
      have hnot : b ∉ FBS I K gds := (hiso l.d hfree).1 b hbcb
      have hst : stLookup (settledList I K) (l.a, b) = none := by
        cases hs : stLookup (settledList I K) (l.a, b) with
        | none => rfl
        | some w =>
          obtain ⟨q, hq, hqk, _⟩ := stLookup_some hs
          obtain ⟨l', hl', b', hb', rfl⟩ := mem_settledList.mp hq
          simp only [Prod.mk.injEq] at hqk
          obtain ⟨_, rfl⟩ := hqk
          exact absurd (List.mem_filterMap.mpr ⟨l'.d, List.mem_append_left _
            (List.mem_map.mpr ⟨l', hl', rfl⟩), hb'⟩) hnot
      have hnu : (l.a, b) ∉ U := fun hu => hnot (hU _ hu)
      have hv : W.val l.a b = isoVal I K l.a b := by simp [hWdef, mkWorld, hst, hnu]
      rw [hv]
      unfold isoVal
      cases hf : K.find? (fun l' => isFreeLit I K l'.d && (Cascade.Input.bearers I l'.d).contains b && l'.a == l.a) with
      | none =>
        rw [List.find?_eq_none] at hf
        exact absurd (by simp [hfree, hbcb]) (hf l hl)
      | some l' =>
        simp only
        have h1 := List.mem_of_find?_eq_some hf
        have h2 := List.find?_some hf
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h2
        obtain ⟨⟨hf', hb'⟩, ha'⟩ := h2
        have hdd : l'.d = l.d := by
          by_contra hne
          exact (hiso l.d hfree).2 l'.d hf' hne b hbcb hb'
        rw [hr] at hsat
        simp only [satAt, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
          beq_iff_eq] at hsat
        rcases hsat l' h1 l hl with ((h | h) | h) | h
        · exact absurd hdd h
        · exact absurd rfl h
        · exact absurd ha' h
        · exact h

/-- **The witness world is admissible.** -/
theorem mkWorld_admissible (hc : ∀ c ∈ I.constraints, litConj c = true)
    (hF : Feasible I (known I)) (hiso : Isolated I (known I) gds)
    (hU : ∀ k ∈ U, k.2 ∈ FBS I (known I) gds)
    (hx : rx ∈ allowed I (known I) x) (hy : ry ∈ allowed I (known I) y)
    (hxy : x = y → rx = ry) :
    Admissible I (mkWorld I (known I) (settledList I (known I)) U x y rx ry m) := by
  have hl := mkWorld_lits (m := m) hF hiso hU hx hy hxy
  have hb := (lits_iff I (mkWorld I (known I) (settledList I (known I)) U x y rx ry m) hc).mpr hl
  exact ⟨fun d => allowed_sub (mkWorld_ref_mem hF hx hy hxy d), fun _ _ _ _ => rfl, hb.1, hb.2⟩

end Witness

end Ops
