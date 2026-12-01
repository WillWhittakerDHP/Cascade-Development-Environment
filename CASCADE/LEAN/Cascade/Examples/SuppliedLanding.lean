import Organization.Supplier
import Organization.CellGen
import Organization.Indispensable
import Cascade.Ask

/-!
# Cascade.Examples.SuppliedLanding — where an occurrence lands, over cell organizations that vary

One inference asked over a declared family of suppliers of the structural relations (Book I §15.2),
whose members are, at the question's keys, the supplies of cell organizations (Book II §3.2).

**The case.**  Portions `0 = p₁`, `1 = p₂`, `2 = p₃` of a region, `3 = q` outside it, `4 = u` a
portion of the region's open interior.  Two perspectives classify the same portions: the *supply*
class (whole `3`) and the *body* class (whole `4`), the two class blobs of the cell organization
`Organization.CellGen.Spec.org` of a two-perspective classification (`cellOrg`; root `0`,
perspectives `1`, `2`).  Two outside observers each record one relation occurrence: source `0`
reports that the place where it lands (description `0`) is supply-connected (attribute `0`); source
`1` reports that the place where it lands (description `1`) is of body class (attribute `1`).  The
nine premises (`Premises`):

* `lic` — licensing: the occurrence does not land on `q` (a constraint);
* `ident` — identification: the two records are of one occurrence (`coref d0 d1`, a constraint);
* `recA`, `recB` — the two records, under the `strict` policy (`record` when deleted);
* `asmA`, `asmB` — the assembly of each record with the classification at the landing:
  supply-connected iff in the supply class, of body class iff in the body class (constraints);
* `perspA` — `p₃` is not in the supply class; `lawA` — the open interior is outside the supply
  class (at the interior portion `u`); `perspB` — `p₁` is not of body class.  These are laws on
  classifications (Book II §3.6): not constraints of the reference input but restrictions of the
  family of suppliers, declared as an interval (`family`) whose possible entries are the supply and
  body classes the laws allow, with nothing known.

No premise names where the occurrence lands.

**The inference** (`landing_determined`): over the family, "does the occurrence land on `p₂`?" is
determined *yes*.  The unbudgeted evaluator and the route of the setting return it (`landing_run`,
`landing_route`); whatever the public entry `Cascade.ask` answers is it (`landing_ask_sound`), and
it answers (an executed check).  The family realizes exactly the classifications of the listed
cell organizations of the admissible classifications (`cells_family`), so the setting of listed
organizations has the same verdict for every selection of premises (`orgs_eq`, `orgs_landing`,
`orgs_ask_sound`), and so does the polar setting at the base organization (`polar_landing`).
Read as situations, the admissible pairs (supplier, interpretation) translate soundly into the
two-perspective family of `Organization.Indispensable`, keeping the landing (`toSit_mem`,
`landing_via_indispensable`).

**Deleting premises** (`verdict`): for every selection of the nine premises the verdict is *determined yes*
when all are present and *underdetermined* (yes and no) otherwise; each single deletion leaves the
landing open (`drop_each`, `drop_lic` … `drop_perspB`).

**Discrimination.**

| reading | verdict | theorem |
|---|---|---|
| the union of the members (the upper end), one fixed supplier | the family's, for every selection of premises | `union_agrees` |
| the intersection of the members (the lower end) | *no admissible situation* | `intersection_differs` |
| one fixed member | *yes* iff `p₂` is in both classes, else *no admissible situation* | `fixed_member`, `member_of_determined` |
| answers possible at every member | none | `members_meet_empty` |
| the two perspectives asked apart | each *underdetermined* | `perspectives_apart` |
| facts about one perspective's vocabulary in place of the other | never determined | `A_indispensable`, `B_indispensable` |
| facts about both classes in place of the three laws | determined | `laws_replaceable` |
| the combination fact in place of the three laws | *yes* | `combination_same`, `combListed_landing` |
| … and the union of that family's members (the family is not an interval) | *underdetermined* | `combination_union_differs`, `combination_not_interval` |
| perspectives as orthogonal components (product presentation) | refused as malformed | `product_refused` |

**What survives.**  The inference uses organization — two overlapping classifications as one cell
organization, a landing identified across two records, and laws on classifications as the declared
family — and it is a determined answer over a family of structures none of which is supplied.  It
does **not** show that the variation of the suppliers is needed: here the single upper-end supplier
gives the same verdict for every selection of premises (`union_agrees`), because the records and
assemblies force the landing into both classes and the laws only bound the classes from above.  Once
the three laws are replaced by the combination fact, the family is not an interval
(`combination_not_interval`) and its union no longer gives its verdict
(`combination_union_differs`).  A determined verdict over any family is the verdict of each member
that admits a situation (`member_of_determined`), so what a family adds to a determined answer is
that every such member agrees, not an answer no member gives.  An illustrative inference, not a
general theorem.
-/

namespace Cascade.Examples.SuppliedLanding
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer

/-! ## The case -/

/-- The portions: `0 = p₁`, `1 = p₂`, `2 = p₃`, `3 = q` (outside), `4 = u` (an interior portion). -/
def portions : List Nat := [0, 1, 2, 3, 4]

/-- The candidate referents of each description: the portions. -/
def cands : List (Option Nat) := portions.map some

/-- The supply class is whole `3`, the body class whole `4`. -/
abbrev supplyClass : Key := .constituent 3
abbrev bodyClass : Key := .constituent 4

/-- Licensing: the occurrence does not land on `q`. -/
def licF : Fml := .not (.refIs (.d 0) 3)
/-- Identification: the two records are of one occurrence. -/
def identF : Fml := .coref (.d 0) (.d 1)
/-- Assembly of `A`'s record: the landing is supply-connected iff it is in the supply class. -/
def asmAF : Fml :=
  .or (.and (.attrIs 0 (.d 0) true) (.constituent 3 (.d 0)))
    (.and (.attrIs 0 (.d 0) false) (.not (.constituent 3 (.d 0))))
/-- Assembly of `B`'s record: the landing is of body class (attribute) iff it is in the body class. -/
def asmBF : Fml :=
  .or (.and (.attrIs 1 (.d 1) true) (.constituent 4 (.d 1)))
    (.and (.attrIs 1 (.d 1) false) (.not (.constituent 4 (.d 1))))

/-- `A`'s record: source `0` reports that the landing (description `0`) is supply-connected. -/
def reportA : Report := ⟨0, 0, 0, true⟩
/-- `B`'s record: source `1` reports that the landing (description `1`) is of body class. -/
def reportB : Report := ⟨1, 1, 1, true⟩

/-- "Does the occurrence land on `p₂`?" -/
def qLand : Question := ⟨.tt, .refIs (.d 0) 1⟩

/-- The nine premises, each present or deleted. -/
structure Premises where
  lic : Bool
  ident : Bool
  recA : Bool
  asmA : Bool
  perspA : Bool
  lawA : Bool
  recB : Bool
  asmB : Bool
  perspB : Bool
  deriving DecidableEq, Repr

/-- All premises present. -/
def Premises.full : Premises := ⟨true, true, true, true, true, true, true, true, true⟩

/-- Whether every premise is present. -/
def Premises.all (P : Premises) : Bool :=
  P.lic && P.ident && P.recA && P.asmA && P.perspA && P.lawA && P.recB && P.asmB && P.perspB

theorem Premises.eq_full_of_all {P : Premises} (h : P.all = true) : P = Premises.full := by
  rcases P with ⟨_ | _, _ | _, _ | _, _ | _, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
    first | rfl | (simp [Premises.all] at h)

/-- A list with `x` when `b` holds. -/
def opt {α : Type} (b : Bool) (x : α) : List α := if b then [x] else []

theorem mem_opt {α : Type} {b : Bool} {x y : α} : y ∈ opt b x ↔ b = true ∧ y = x := by
  cases b <;> simp [opt]

/-- The policy of a record: `strict` when present, `record` when deleted. -/
def pol (b : Bool) : Policy := if b then .strict else .record

/-- **The reference input**: two descriptions with the portions as candidates, the two records under
their policies, and the constraints that are present. -/
def input (P : Premises) : InputA :=
  ⟨2, [cands, cands], [reportA, reportB], [(0, pol P.recA), (1, pol P.recB)],
    opt P.lic licF ++ opt P.ident identF ++ opt P.asmA asmAF ++ opt P.asmB asmBF, []⟩

/-- The portions the laws allow in the supply class. -/
def supplyRange (P : Premises) : List Nat := [0, 1, 3] ++ opt (!P.perspA) 2 ++ opt (!P.lawA) 4

/-- The portions the laws allow in the body class. -/
def bodyRange (P : Premises) : List Nat := [1, 2, 3, 4] ++ opt (!P.perspB) 0

/-- The entries of a classification: the supply class `S`, the body class `B`. -/
def classEntries (S B : List Nat) : List (Key × Nat) :=
  S.map (fun b => (supplyClass, b)) ++ B.map (fun b => (bodyClass, b))

/-- **The declared family**: every supplier whose supply and body classes lie within what the laws
allow; nothing is known.  Wholes `0 … 4`: root, two perspectives, two classes. -/
def family (P : Premises) : SupplierFamily :=
  .interval ⟨5, [], classEntries (supplyRange P) (bodyRange P)⟩

theorem supplyRange_portions (P : Premises) : ∀ b ∈ supplyRange P, b ∈ portions := by
  intro b hb
  rcases P with ⟨_, _, _, _, _ | _, _ | _, _, _, _⟩ <;> simp [supplyRange, opt] at hb <;>
    simp [portions] <;> omega

theorem bodyRange_portions (P : Premises) : ∀ b ∈ bodyRange P, b ∈ portions := by
  intro b hb
  rcases P with ⟨_, _, _, _, _, _, _, _, _ | _⟩ <;> simp [bodyRange, opt] at hb <;>
    simp [portions] <;> omega

/-- The atom table of a classification. -/
def tbl (S B : List Nat) : AtomTable := ⟨5, classEntries S B⟩

/-! ## Reading tables, families and inputs -/

theorem mem_classEntries {S B : List Nat} {k : Key} {b : Nat} :
    (k, b) ∈ classEntries S B ↔ (k = supplyClass ∧ b ∈ S) ∨ (k = bodyClass ∧ b ∈ B) := by
  simp only [classEntries, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨b', hb, rfl, rfl⟩ | ⟨b', hb, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hb⟩
    · exact Or.inr ⟨rfl, hb⟩
  · rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩)
    · exact Or.inl ⟨b, hb, rfl, rfl⟩
    · exact Or.inr ⟨b, hb, rfl, rfl⟩

theorem tbl_supply (S B : List Nat) (b : Nat) : (tbl S B).toAtoms.constituent 3 b ↔ b ∈ S := by
  show (Key.constituent 3, b) ∈ classEntries S B ↔ _
  rw [mem_classEntries]; simp

theorem tbl_body (S B : List Nat) (b : Nat) : (tbl S B).toAtoms.constituent 4 b ↔ b ∈ B := by
  show (Key.constituent 4, b) ∈ classEntries S B ↔ _
  rw [mem_classEntries]; simp

/-- Membership in the family: the supplier holds only at entries the laws allow. -/
theorem mem_family {P : Premises} {A : Atoms} :
    A ∈ (family P).denote ↔ ∀ k b, A.holds k b → (k, b) ∈ classEntries (supplyRange P) (bodyRange P) := by
  simp [family, SupplierFamily.denote, AtomInterval.family]

/-- A member's supply class lies in the supply range, its body class in the body range. -/
theorem family_supply {P : Premises} {A : Atoms} (hA : A ∈ (family P).denote) {b : Nat}
    (h : A.constituent 3 b) : b ∈ supplyRange P := by
  have := (mem_family.1 hA) supplyClass b h
  rw [mem_classEntries] at this
  rcases this with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · cases h

theorem family_body {P : Premises} {A : Atoms} (hA : A ∈ (family P).denote) {b : Nat}
    (h : A.constituent 4 b) : b ∈ bodyRange P := by
  have := (mem_family.1 hA) bodyClass b h
  rw [mem_classEntries] at this
  rcases this with ⟨h, -⟩ | ⟨-, h⟩
  · cases h
  · exact h

/-- The table of a classification within the ranges is a member. -/
theorem tbl_mem {P : Premises} {S B : List Nat} (hS : ∀ b ∈ S, b ∈ supplyRange P)
    (hB : ∀ b ∈ B, b ∈ bodyRange P) : (tbl S B).toAtoms ∈ (family P).denote := by
  rw [mem_family]
  intro k b h
  simp only [tbl, AtomTable.toAtoms, Atoms.holds_ofHolds] at h
  rw [mem_classEntries] at h ⊢
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, hS b h⟩
  · exact Or.inr ⟨rfl, hB b h⟩

theorem policyOf_zero (P : Premises) : (input P).policyOf 0 = pol P.recA := by
  simp [InputA.policyOf, input]

theorem policyOf_one (P : Premises) : (input P).policyOf 1 = pol P.recB := by
  simp [InputA.policyOf, input]

theorem mem_constraints {P : Premises} {c : Fml} (h : c ∈ (input P).constraints) :
    (P.lic = true ∧ c = licF) ∨ (P.ident = true ∧ c = identF) ∨ (P.asmA = true ∧ c = asmAF) ∨
      (P.asmB = true ∧ c = asmBF) := by
  simp only [input, List.mem_append, mem_opt] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem candOf_input (P : Premises) (d : Nat) :
    (input P).candOf d = if d < 2 then cands else [none] := by
  unfold InputA.candOf
  by_cases h : d < 2
  · rw [ite_eq_left (show d < (input P).nDesc from h), ite_eq_left h]
    rcases d with _ | _ | d
    · rfl
    · rfl
    · omega
  · rw [ite_eq_right (show ¬ d < (input P).nDesc from h), ite_eq_right h]

/-! ## The meaning of the premises in one situation -/

section Meaning
variable {A : Atoms} {W : World}

theorem fsem_lic : fsemA A 2 W [] [] licF ↔ W.ref 0 ≠ some 3 := by
  simp only [licF, fsemA, Tm.eval]

theorem fsem_ident : fsemA A 2 W [] [] identF ↔ ∃ b, W.ref 0 = some b ∧ W.ref 1 = some b := by
  simp only [identF, fsemA, Tm.eval]

theorem fsem_asmA : fsemA A 2 W [] [] asmAF ↔
    ((∃ b, W.ref 0 = some b ∧ W.val 0 b = true) ∧ ∃ b, W.ref 0 = some b ∧ A.constituent 3 b) ∨
      ((∃ b, W.ref 0 = some b ∧ W.val 0 b = false) ∧ ¬ ∃ b, W.ref 0 = some b ∧ A.constituent 3 b) := by
  simp only [asmAF, fsemA, Tm.eval]

theorem fsem_asmB : fsemA A 2 W [] [] asmBF ↔
    ((∃ b, W.ref 1 = some b ∧ W.val 1 b = true) ∧ ∃ b, W.ref 1 = some b ∧ A.constituent 4 b) ∨
      ((∃ b, W.ref 1 = some b ∧ W.val 1 b = false) ∧ ¬ ∃ b, W.ref 1 = some b ∧ A.constituent 4 b) := by
  simp only [asmBF, fsemA, Tm.eval]

/-- In an admissible situation, each present premise holds. -/
theorem premises_hold {P : Premises} (hW : AdmissibleA A (input P) W) :
    (W.ref 0 ∈ cands) ∧ (W.ref 1 ∈ cands) ∧
    (P.lic = true → W.ref 0 ≠ some 3) ∧
    (P.ident = true → ∃ b, W.ref 0 = some b ∧ W.ref 1 = some b) ∧
    (P.recA = true → ∃ b, W.ref 0 = some b ∧ W.val 0 b = true) ∧
    (P.recB = true → ∃ b, W.ref 1 = some b ∧ W.val 1 b = true) ∧
    (P.asmA = true → fsemA A 2 W [] [] asmAF) ∧ (P.asmB = true → fsemA A 2 W [] [] asmBF) := by
  have h0 := hW.dom 0; have h1 := hW.dom 1
  rw [candOf_input, ite_eq_left (by omega)] at h0 h1
  refine ⟨h0, h1, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact fsem_lic.1 (hW.cons licF (by simp [input, opt, h]))
  · exact fsem_ident.1 (hW.cons identF (by simp [input, opt, h]))
  · have := hW.rep reportA (by simp [input])
    rw [show reportA.source = 0 from rfl, policyOf_zero, pol, ite_eq_left h] at this
    exact this
  · have := hW.rep reportB (by simp [input])
    rw [show reportB.source = 1 from rfl, policyOf_one, pol, ite_eq_left h] at this
    exact this
  · exact hW.cons asmAF (by simp [input, opt, h])
  · exact hW.cons asmBF (by simp [input, opt, h])

end Meaning

/-! ## Situations -/

/-- The situation in which description `0` denotes `r0`, description `1` denotes `r1`, every bearer
exists, and attributes `0` and `1` have the values `v0`, `v1` everywhere. -/
def world (r0 r1 : Nat) (v0 v1 : Bool) : World :=
  ⟨fun d => if d = 0 then some r0 else if d = 1 then some r1 else none, fun _ => true,
    fun a _ => if a = 0 then v0 else v1⟩

/-- Such a situation is admissible as soon as its referents are portions and each present premise
holds in it. -/
theorem world_admissible {P : Premises} {A : Atoms} {r0 r1 : Nat} {v0 v1 : Bool}
    (h0 : r0 ∈ portions) (h1 : r1 ∈ portions)
    (hlic : P.lic = true → r0 ≠ 3) (hident : P.ident = true → r0 = r1)
    (hrA : P.recA = true → v0 = true) (hrB : P.recB = true → v1 = true)
    (haA : P.asmA = true → (v0 = true ↔ A.constituent 3 r0))
    (haB : P.asmB = true → (v1 = true ↔ A.constituent 4 r1)) :
    AdmissibleA A (input P) (world r0 r1 v0 v1) where
  dom d := by
    rw [candOf_input]
    rcases d with _ | _ | d
    · simp [world, cands, List.mem_map]; exact h0
    · simp [world, cands, List.mem_map]; exact h1
    · rw [ite_eq_right (by omega)]; simp [world]
  exist _ _ _ _ := rfl
  cons c hc := by
    show fsemA A 2 (world r0 r1 v0 v1) [] [] c
    rcases mem_constraints hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [fsem_lic]; simp [world]; exact hlic h
    · rw [fsem_ident]; exact ⟨r0, by simp [world], by simp [world, hident h]⟩
    · rw [fsem_asmA]
      have e := haA h
      cases hv : v0
      · right
        refine ⟨⟨r0, by simp [world], by simp [world]⟩, ?_⟩
        rintro ⟨b, hb, hc⟩
        simp [world] at hb; subst hb
        rw [hv] at e; exact absurd (e.2 hc) (by simp)
      · left
        rw [hv] at e
        exact ⟨⟨r0, by simp [world], by simp [world]⟩, r0, by simp [world], e.1 rfl⟩
    · rw [fsem_asmB]
      have e := haB h
      cases hv : v1
      · right
        refine ⟨⟨r1, by simp [world], by simp [world]⟩, ?_⟩
        rintro ⟨b, hb, hc⟩
        simp [world] at hb; subst hb
        rw [hv] at e; exact absurd (e.2 hc) (by simp)
      · left
        rw [hv] at e
        exact ⟨⟨r1, by simp [world], by simp [world]⟩, r1, by simp [world], e.1 rfl⟩
  rep r hr := by
    simp only [input, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [show reportA.source = 0 from rfl, policyOf_zero]
      cases h : P.recA
      · simp [pol, reportHolds]
      · simp only [pol, ite_true, reportHolds]
        exact ⟨r0, by simp [world, reportA], by simp [world, reportA, hrA h]⟩
    · rw [show reportB.source = 1 from rfl, policyOf_one]
      cases h : P.recB
      · simp [pol, reportHolds]
      · simp only [pol, ite_true, reportHolds]
        exact ⟨r1, by simp [world, reportB], by simp [world, reportB, hrB h]⟩

theorem answer_world (A : Atoms) (P : Premises) (r0 r1 : Nat) (v0 v1 : Bool) :
    answerOfA A (input P) qLand (world r0 r1 v0 v1) = if r0 = 1 then .yes else .no := by
  unfold answerOfA
  have hp : fsemA A (input P).nDesc (world r0 r1 v0 v1) (input P).laws [] qLand.presup := by
    simp [qLand, fsemA]
  rw [ite_eq_left hp]
  simp [qLand, fsemA, Tm.eval, world]

/-- The answer to "does it land on `p₂`?" in one situation. -/
theorem answerOf_qLand (A : Atoms) (P : Premises) (W : World) :
    answerOfA A (input P) qLand W = if W.ref 0 = some 1 then .yes else .no := by
  unfold answerOfA
  have hp : fsemA A (input P).nDesc W (input P).laws [] qLand.presup := by simp [qLand, fsemA]
  rw [ite_eq_left hp]
  by_cases h : W.ref 0 = some 1
  · rw [ite_eq_left (by simp only [qLand, fsemA, Tm.eval]; exact h), ite_eq_left h]
  · rw [ite_eq_right (by simp only [qLand, fsemA, Tm.eval]; exact h), ite_eq_right h]

theorem not_inapplicable (A : Atoms) (P : Premises) :
    ¬ PossibleAnsA A (input P) qLand .inapplicable := by
  rintro ⟨W, -, h⟩
  rw [answerOf_qLand] at h
  split at h <;> cases h

/-! ## Verdicts from possible answers -/

theorem verdict_of {A : Atoms} {I : InputA} {q : Question} (p : Poss)
    (h : ∀ a, p.has a = true ↔ PossibleAnsA A I q a) : semanticAnswerA A I q = Verdict.ofPoss p :=
  ofPoss_eq_of_has fun a => by rw [possSemA_has, h a]

theorem verdictOver_of {𝒜 : Set Atoms} {I : InputA} {q : Question} (p : Poss)
    (h : ∀ a, p.has a = true ↔ PossibleAnsOver 𝒜 I q a) :
    semanticAnswerOver 𝒜 I q = Verdict.ofPoss p :=
  ofPoss_eq_of_has fun a => by rw [possSemOver_has, h a]

/-! ## The inference -/

/-- With every premise present, an admissible situation lands where both records' assemblies put it:
on a portion other than `q` that is in both classes. -/
theorem landing_in_both {A : Atoms} {W : World} (hW : AdmissibleA A (input .full) W) :
    ∃ b, W.ref 0 = some b ∧ b ∈ portions ∧ b ≠ 3 ∧ A.constituent 3 b ∧ A.constituent 4 b := by
  obtain ⟨h0, -, hlic, hid, hrA, hrB, haA, haB⟩ := premises_hold hW
  obtain ⟨b, hb0, hb1⟩ := hid rfl
  have hbS : A.constituent 3 b := by
    obtain ⟨b', hb', hv⟩ := hrA rfl
    rcases fsem_asmA.1 (haA rfl) with ⟨-, b'', hb'', hc⟩ | ⟨⟨b'', hb'', hv'⟩, -⟩
    · obtain rfl := Option.some.inj (hb0.symm.trans hb''); exact hc
    · obtain rfl := Option.some.inj (hb'.symm.trans hb''); rw [hv] at hv'; cases hv'
  have hbB : A.constituent 4 b := by
    obtain ⟨b', hb', hv⟩ := hrB rfl
    rcases fsem_asmB.1 (haB rfl) with ⟨-, b'', hb'', hc⟩ | ⟨⟨b'', hb'', hv'⟩, -⟩
    · obtain rfl := Option.some.inj (hb1.symm.trans hb''); exact hc
    · obtain rfl := Option.some.inj (hb'.symm.trans hb''); rw [hv] at hv'; cases hv'
  have hbP : b ∈ portions := by
    rw [hb0] at h0; simpa [cands] using h0
  exact ⟨b, hb0, hbP, fun h => hlic rfl (by rw [hb0, h]), hbS, hbB⟩

/-- **The landing is `p₂`** in every admissible situation over a supplier whose classes, at the
portions, are within what the perspectives' laws allow; and `p₂` is in both classes. -/
theorem lands_on_p2 {A : Atoms} (hS : ∀ b ∈ portions, A.constituent 3 b → b ∈ supplyRange .full)
    (hB : ∀ b ∈ portions, A.constituent 4 b → b ∈ bodyRange .full) {W : World}
    (hW : AdmissibleA A (input .full) W) :
    W.ref 0 = some 1 ∧ A.constituent 3 1 ∧ A.constituent 4 1 := by
  obtain ⟨b, hb0, hbP, hb3, hbS, hbB⟩ := landing_in_both hW
  have h1 := hS b hbP hbS
  have h2 := hB b hbP hbB
  simp [supplyRange, bodyRange, Premises.full, opt] at h1 h2
  obtain rfl : b = 1 := by omega
  exact ⟨hb0, hbS, hbB⟩

theorem only_yes {A : Atoms} (hS : ∀ b ∈ portions, A.constituent 3 b → b ∈ supplyRange .full)
    (hB : ∀ b ∈ portions, A.constituent 4 b → b ∈ bodyRange .full) {a : Ans}
    (h : PossibleAnsA A (input .full) qLand a) : a = .yes := by
  obtain ⟨W, hW, rfl⟩ := h
  rw [answerOf_qLand, ite_eq_left (lands_on_p2 hS hB hW).1]

/-- **The upper end of the family**: the table of every entry the laws allow. -/
def upper (P : Premises) : AtomTable := tbl (supplyRange P) (bodyRange P)

theorem upper_mem (P : Premises) : (upper P).toAtoms ∈ (family P).denote :=
  tbl_mem (fun _ h => h) (fun _ h => h)

/-- The upper end is the union of the members. -/
theorem upper_is_union (P : Premises) (k : Key) (b : Nat) :
    (upper P).toAtoms.holds k b ↔ ∃ A ∈ (family P).denote, A.holds k b := by
  constructor
  · exact fun h => ⟨_, upper_mem P, h⟩
  · rintro ⟨A, hA, h⟩
    have := (mem_family.1 hA) k b h
    simpa [upper, tbl, AtomTable.toAtoms] using this

theorem yes_upper (P : Premises) : PossibleAnsA (upper P).toAtoms (input P) qLand .yes :=
  ⟨world 1 1 true true,
    world_admissible (by decide) (by decide) (fun _ => by decide) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => by simp [upper, tbl_supply, supplyRange])
      (fun _ => by simp [upper, tbl_body, bodyRange]),
    by rw [answer_world]; rfl⟩

/-- **Every deletion admits another landing**: with any premise deleted, the upper end admits a
situation that does not land on `p₂`. -/
theorem no_upper (P : Premises) (h : P.all = false) :
    PossibleAnsA (upper P).toAtoms (input P) qLand .no := by
  have hS : ∀ b, (upper P).toAtoms.constituent 3 b ↔ b ∈ supplyRange P := tbl_supply _ _
  have hB : ∀ b, (upper P).toAtoms.constituent 4 b ↔ b ∈ bodyRange P := tbl_body _ _
  have no : ∀ r0 r1 v0 v1, AdmissibleA (upper P).toAtoms (input P) (world r0 r1 v0 v1) → r0 ≠ 1 →
      PossibleAnsA (upper P).toAtoms (input P) qLand .no :=
    fun r0 r1 v0 v1 hW hr => ⟨_, hW, by rw [answer_world, ite_eq_right hr]⟩
  cases hlic : P.lic
  · -- licensing deleted: the occurrence lands on `q`
    refine no 3 3 true true (world_admissible (by decide) (by decide) (fun h => by simp_all)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ?_) (fun _ => ?_)) (by decide)
    · simp [hS, supplyRange]
    · simp [hB, bodyRange]
  cases hid : P.ident
  · -- identification deleted: `A`'s record lands on `p₁`, `B`'s on `p₃`
    refine no 0 2 true true (world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun h => by simp_all) (fun _ => rfl) (fun _ => rfl) (fun _ => ?_) (fun _ => ?_)) (by decide)
    · simp [hS, supplyRange]
    · simp [hB, bodyRange]
  cases hpA : P.perspA
  · -- `p₃ ∉ supply` deleted: it lands on `p₃`
    refine no 2 2 true true (world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ?_) (fun _ => ?_)) (by decide)
    · simp [hS, supplyRange, hpA, opt]
    · simp [hB, bodyRange]
  cases hlA : P.lawA
  · -- the interior law deleted: it lands on the interior portion `u`
    refine no 4 4 true true (world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ?_) (fun _ => ?_)) (by decide)
    · simp [hS, supplyRange, hlA, opt]
    · simp [hB, bodyRange]
  cases hpB : P.perspB
  · -- `p₁ ∉ body` deleted: it lands on `p₁`
    refine no 0 0 true true (world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ?_) (fun _ => ?_)) (by decide)
    · simp [hS, supplyRange]
    · simp [hB, bodyRange, hpB, opt]
  cases haA : P.asmA
  · -- `A`'s assembly deleted: it lands on `p₃`, outside the supply class
    refine no 2 2 true true (world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => by simp_all) (fun _ => ?_)) (by decide)
    simp [hB, bodyRange]
  cases haB : P.asmB
  · -- `B`'s assembly deleted: it lands on `p₁`, outside the body class
    refine no 0 0 true true (world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ?_) (fun h => by simp_all)) (by decide)
    simp [hS, supplyRange]
  cases hrA : P.recA
  · -- `A`'s record deleted: it lands on `p₃`, which is not supply-connected
    refine no 2 2 false true (world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun h => by simp_all) (fun _ => rfl) (fun _ => ?_) (fun _ => ?_)) (by decide)
    · simp [hS, supplyRange, hpA, hlA, opt]
    · simp [hB, bodyRange]
  cases hrB : P.recB
  · -- `B`'s record deleted: it lands on `p₁`, which is not of body class
    refine no 0 0 true false (world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun h => by simp_all) (fun _ => ?_) (fun _ => ?_)) (by decide)
    · simp [hS, supplyRange]
    · simp [hB, bodyRange, hpB, opt]
  simp [Premises.all, hlic, hid, hpA, hlA, hpB, haA, haB, hrA, hrB] at h

/-- **Every selection of premises**: with all nine present the occurrence
is determined to land on `p₂`; with any of them deleted both answers occur. -/
theorem verdict (P : Premises) :
    semanticAnswerOver (family P).denote (input P) qLand =
      if P.all then .determined .yes else .underdetermined ⟨true, true, false⟩ := by
  have hyes : PossibleAnsOver (family P).denote (input P) qLand .yes := ⟨_, upper_mem P, yes_upper P⟩
  have hinap : ¬ PossibleAnsOver (family P).denote (input P) qLand .inapplicable :=
    fun ⟨A, _, h⟩ => not_inapplicable A P h
  cases hP : P.all
  · rw [ite_eq_right Bool.false_ne_true, verdictOver_of ⟨true, true, false⟩]
    · rfl
    intro a
    cases a
    · simpa [Poss.has] using hyes
    · simp only [Poss.has, true_iff]; exact ⟨_, upper_mem P, no_upper P hP⟩
    · simpa [Poss.has] using hinap
  · rw [ite_eq_left rfl, verdictOver_of ⟨true, false, false⟩]
    · rfl
    obtain rfl := Premises.eq_full_of_all hP
    intro a
    cases a
    · simpa [Poss.has] using hyes
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨A, hA, h⟩
      cases only_yes (fun b _ h => family_supply hA h) (fun b _ h => family_body hA h) h
    · simpa [Poss.has] using hinap

/-- **The inference**: over the family of suppliers the perspectives' laws admit, the occurrence is
determined to land on `p₂`. -/
theorem landing_determined :
    semanticAnswerOver (family .full).denote (input .full) qLand = .determined .yes := by
  rw [verdict]; rfl

/-- One premise deleted. -/
def Premises.drop (P : Premises) : Fin 9 → Premises
  | 0 => { P with lic := false }
  | 1 => { P with ident := false }
  | 2 => { P with recA := false }
  | 3 => { P with asmA := false }
  | 4 => { P with perspA := false }
  | 5 => { P with lawA := false }
  | 6 => { P with recB := false }
  | 7 => { P with asmB := false }
  | 8 => { P with perspB := false }

/-- The premises leave the landing open: both answers occur. -/
def LandingOpen (P : Premises) : Prop :=
  semanticAnswerOver (family P).denote (input P) qLand = .underdetermined ⟨true, true, false⟩

/-- **Each premise is necessary**: deleting any one of the nine leaves the landing open. -/
theorem drop_each (i : Fin 9) : LandingOpen (Premises.full.drop i) := by
  unfold LandingOpen; rw [verdict]; fin_cases i <;> rfl

theorem drop_lic : LandingOpen { Premises.full with lic := false } := drop_each 0
theorem drop_ident : LandingOpen { Premises.full with ident := false } := drop_each 1
theorem drop_recA : LandingOpen { Premises.full with recA := false } := drop_each 2
theorem drop_asmA : LandingOpen { Premises.full with asmA := false } := drop_each 3
theorem drop_perspA : LandingOpen { Premises.full with perspA := false } := drop_each 4
theorem drop_lawA : LandingOpen { Premises.full with lawA := false } := drop_each 5
theorem drop_recB : LandingOpen { Premises.full with recB := false } := drop_each 6
theorem drop_asmB : LandingOpen { Premises.full with asmB := false } := drop_each 7
theorem drop_perspB : LandingOpen { Premises.full with perspB := false } := drop_each 8

/-! ## The evaluator and the public entry -/

/-- The question of the setting of supplied structural relations. -/
def landingAsk (P : Premises) : SuppliedAsk := ⟨input P, family P, qLand⟩

theorem landing_valid : validateSupplied (landingAsk .full) = none := by decide

/-- Seven open entries are relevant: the supply class may hold `p₁`, `p₂`, `q`; the body class
`p₂`, `p₃`, `q`, `u`.  The evaluator runs `2⁷` member tables. -/
theorem landing_relevantOpen :
    ((⟨5, [], classEntries (supplyRange .full) (bodyRange .full)⟩ : AtomInterval).relevantOpen
      (input .full) qLand).length = 7 := by decide

/-- **The evaluator over the declared family** returns the verdict. -/
theorem landing_run :
    runFamily (input .full) (family .full) (.polar qLand) none 16 =
      some (.verdict (.determined .yes)) := by
  have h := (validateSupplied_eq_none_iff _).1 landing_valid
  rw [runFamily_eq_semanticAnswerOver (input .full) (family .full) qLand 16 h.1 h.2.1 h.2.2
    (fun V hV => by cases hV; decide), landing_determined]

/-- **The route** of the setting, without a state budget, answers it. -/
theorem landing_route :
    suppliedExec none 16 (landingAsk .full) = .answer (.determined .yes) := by
  rw [supplied_answers 16 _ landing_valid (fun V hV => by cases hV; decide)]
  exact congrArg _ landing_determined

/-- **Whatever the public entry answers is the verdict**: an answer of `Cascade.ask` to this
question is *determined yes*. -/
theorem landing_ask_sound {v : Verdict} {r : SuppliedRoute}
    (h : ask (.supplied (landingAsk .full)) = .supplied (.answered v r)) : v = .determined .yes := by
  rw [ask_sound_supplied h]; exact landing_determined

/-- The reply of the public entry in the supplied setting. -/
def suppliedReply : Reply → Option (Out SuppliedRoute Verdict)
  | .supplied o => some o
  | _ => none

/- The public entry answers, by the route `supplied/evaluator` (executed). -/
#guard suppliedReply (ask (.supplied (landingAsk .full))) == some (.answered (.determined .yes) .evaluator)

/-! ## The members as cell organizations -/

/-- The two-perspective classification of the portions with supply class `S` and body class `B`:
perspective `0` has the one class `0` (supply), perspective `1` the one class `1` (body). -/
def spec (S B : List Nat) : Organization.CellGen.Spec :=
  ⟨2, [0, 1], portions, fun k b => if k = 0 then S.contains b else B.contains b⟩

/-- **Its cell organization** (`Organization.CellGen.Spec.org`): root `0`, perspectives `1` and `2`,
the supply class `3` and the body class `4`, and below the classes one cell for each combination a
portion realizes.  A portion in both classes lies in a cell below both. -/
def cellOrg (S B : List Nat) : Org := (spec S B).org

theorem cellOrg_class (S B : List Nat) {k : Nat} (hk : k < 2) (b : Nat) :
    (cellOrg S B).atoms.constituent (3 + k) b ↔ b ∈ portions ∧ (spec S B).cls k b = true := by
  have hk' : k < (spec S B).K := hk
  have e : ∀ h : 3 + k < (cellOrg S B).n, (⟨3 + k, h⟩ : Fin (cellOrg S B).n) = (spec S B).clsF hk' :=
    fun _ => Fin.ext (by simp [Organization.CellGen.Spec.clsF, Organization.CellGen.Spec.clsB, spec])
  constructor
  · rintro ⟨h, hc⟩
    rw [e h] at hc
    exact ((spec S B).const_cls_iff hk' b).1 hc
  · intro hb
    have hlt : 3 + k < (cellOrg S B).n := by
      have := (spec S B).clsB_lt hk'
      simp only [Organization.CellGen.Spec.clsB, spec] at this
      exact (by simpa [cellOrg, Organization.CellGen.Spec.org, spec] using (show 1 + 2 + k < (spec S B).n from this) : _)
    refine ⟨hlt, ?_⟩
    rw [e hlt]
    exact ((spec S B).const_cls_iff hk' b).2 hb

/-- The supply class of the cell organization is `S`, at the portions. -/
theorem cellOrg_supply (S B : List Nat) (b : Nat) :
    (cellOrg S B).atoms.constituent 3 b ↔ b ∈ portions ∧ b ∈ S := by
  have := cellOrg_class S B (k := 0) (by decide) b
  simpa [spec] using this

/-- The body class of the cell organization is `B`, at the portions. -/
theorem cellOrg_body (S B : List Nat) (b : Nat) :
    (cellOrg S B).atoms.constituent 4 b ↔ b ∈ portions ∧ b ∈ B := by
  have := cellOrg_class S B (k := 1) (by decide) b
  simpa [spec] using this

/-- Every cell organization of a classification is well formed (`Organization.CellGen.Spec.org_wellFormed`). -/
theorem cellOrg_wellFormed (S B : List Nat) : (cellOrg S B).wellFormed = true :=
  (spec S B).org_wellFormed

/-- The classifications the laws admit: a supply class within the supply range and a body class
within the body range. -/
def classifications (P : Premises) : List (List Nat × List Nat) :=
  (Language.subsets (supplyRange P)).flatMap fun S => (Language.subsets (bodyRange P)).map fun B => (S, B)

/-- **The listed cell organizations** of the admissible classifications. -/
def cellOrgs (P : Premises) : List Org := (classifications P).map fun c => cellOrg c.1 c.2

theorem mem_classifications {P : Premises} {S B : List Nat} :
    (S, B) ∈ classifications P ↔
      S ∈ Language.subsets (supplyRange P) ∧ B ∈ Language.subsets (bodyRange P) := by
  simp [classifications]

/-- Two suppliers classify the portions alike. -/
def SameClasses (A A' : Atoms) : Prop :=
  ∀ b ∈ portions, (A.constituent 3 b ↔ A'.constituent 3 b) ∧ (A.constituent 4 b ↔ A'.constituent 4 b)

theorem candBearers_portions (P : Premises) {b : Nat} (hb : b ∈ (input P).candBearers) :
    b ∈ portions := by
  simp only [InputA.candBearers, List.mem_flatMap, List.mem_range, List.mem_filterMap, id_eq] at hb
  obtain ⟨d, hd, o, ho, rfl⟩ := hb
  rw [candOf_input, ite_eq_left (show d < 2 from hd)] at ho
  simpa [cands] using ho

/-- The keys the constraints read are the two classes. -/
theorem relevantKeys_classes (P : Premises) {q : Question} (hq : q.presup.keys = [] ∧ q.body.keys = []) :
    ∀ k ∈ relevantKeys (input P) q, k = supplyClass ∨ k = bodyClass := by
  intro k hk
  simp only [relevantKeys, hq.1, hq.2, lawKeys, List.append_nil, List.nil_append, List.mem_append,
    List.mem_flatMap] at hk
  rcases hk with ⟨c, hc, hk⟩ | hk
  · rcases mem_constraints hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [licF, identF, asmAF, asmBF, Fml.keys] at hk <;> simp [hk]
  · simp [input] at hk

/-- **Suppliers that classify the portions alike give a question that reads no structural relation
the same possible answers** (Book I's locality, `Cascade.Reference.possibleAnsA_congr`). -/
theorem possible_sameClasses {A A' : Atoms} (h : SameClasses A A') (P : Premises) {q : Question}
    (hq : q.presup.keys = [] ∧ q.body.keys = []) (a : Ans) :
    PossibleAnsA A (input P) q a ↔ PossibleAnsA A' (input P) q a := by
  apply possibleAnsA_congr
  intro k hk b hb
  have hbP := candBearers_portions P hb
  rcases relevantKeys_classes P hq k hk with rfl | rfl
  · exact (h b hbP).1
  · exact (h b hbP).2

/-- Two families that realize the same classifications of the portions have the same verdict. -/
theorem over_sameClasses {𝒜 𝒜' : Set Atoms} (h1 : ∀ A ∈ 𝒜, ∃ A' ∈ 𝒜', SameClasses A A')
    (h2 : ∀ A' ∈ 𝒜', ∃ A ∈ 𝒜, SameClasses A A') (P : Premises) {q : Question}
    (hq : q.presup.keys = [] ∧ q.body.keys = []) :
    semanticAnswerOver 𝒜 (input P) q = semanticAnswerOver 𝒜' (input P) q := by
  apply semanticAnswerOver_congr
  intro a
  constructor
  · rintro ⟨A, hA, hp⟩
    obtain ⟨A', hA', hs⟩ := h1 A hA
    exact ⟨A', hA', (possible_sameClasses hs P hq a).1 hp⟩
  · rintro ⟨A', hA', hp⟩
    obtain ⟨A, hA, hs⟩ := h2 A' hA'
    exact ⟨A, hA, (possible_sameClasses hs P hq a).2 hp⟩

open Classical in
/-- **The declared family realizes exactly the classifications of the listed cell organizations.** -/
theorem cells_family (P : Premises) :
    (∀ A ∈ {A | ∃ O ∈ cellOrgs P, A = O.atoms}, ∃ A' ∈ (family P).denote, SameClasses A A') ∧
      (∀ A' ∈ (family P).denote, ∃ A ∈ {A | ∃ O ∈ cellOrgs P, A = O.atoms}, SameClasses A A') := by
  constructor
  · rintro _ ⟨O, hO, rfl⟩
    simp only [cellOrgs, List.mem_map] at hO
    obtain ⟨⟨S, B⟩, hc, rfl⟩ := hO
    obtain ⟨hS, hB⟩ := mem_classifications.1 hc
    refine ⟨(tbl S B).toAtoms,
      tbl_mem (fun b h => (Language.sublist_of_mem_subsets hS).subset h)
        (fun b h => (Language.sublist_of_mem_subsets hB).subset h), fun b hb => ?_⟩
    rw [cellOrg_supply, cellOrg_body, tbl_supply, tbl_body]
    exact ⟨⟨fun h => h.2, fun h => ⟨hb, h⟩⟩, ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩⟩
  · intro A' hA'
    let S := (supplyRange P).filter fun b => decide (A'.constituent 3 b)
    let B := (bodyRange P).filter fun b => decide (A'.constituent 4 b)
    have hc : (S, B) ∈ classifications P :=
      mem_classifications.2 ⟨Language.mem_subsets List.filter_sublist,
        Language.mem_subsets List.filter_sublist⟩
    refine ⟨(cellOrg S B).atoms, ⟨cellOrg S B, List.mem_map.2 ⟨(S, B), hc, rfl⟩, rfl⟩, fun b hb => ?_⟩
    rw [cellOrg_supply, cellOrg_body]
    simp only [S, B, List.mem_filter, decide_eq_true_eq]
    exact ⟨⟨fun h => h.2.2, fun h => ⟨hb, family_supply hA' h, h⟩⟩,
      ⟨fun h => h.2.2, fun h => ⟨hb, family_body hA' h, h⟩⟩⟩

/-! ## The higraph settings -/

/-- The input of the higraph settings: the same descriptions, records and constraints, with an
interpreted organization. -/
def inputOrg (P : Premises) (O : Org) : Input :=
  ⟨2, [cands, cands], O, [reportA, reportB], [(0, pol P.recA), (1, pol P.recB)], (input P).constraints, []⟩

theorem inputOrg_toA (P : Premises) (O : Org) : (inputOrg P O).toA = input P := rfl

/-- The base classification: supply class `{p₁, p₂}`, body class `{p₂, p₃}`. -/
def baseOrg : Org := cellOrg [0, 1] [1, 2]

/-- **Listed organizations give the family's verdict**, for every selection of premises: the verdict
over the listed cell organizations of the admissible classifications (`Cascade.Alternatives`) is the
verdict over the declared family of suppliers. -/
theorem orgs_eq (P : Premises) (O : Org) :
    Alternatives.semanticAnswerF (inputOrg P O) (cellOrgs P) qLand =
      semanticAnswerOver (family P).denote (input P) qLand := by
  rw [Organization.Supplier.alternatives_eq_over, inputOrg_toA]
  exact over_sameClasses (cells_family P).1 (cells_family P).2 P ⟨rfl, rfl⟩

theorem orgs_landing :
    Alternatives.semanticAnswerF (inputOrg .full baseOrg) (cellOrgs .full) qLand = .determined .yes := by
  rw [orgs_eq]; exact landing_determined

/-- The question of the setting of listed organizations: the cell organizations of the `2⁷`
admissible classifications, with the five wholes they share as ports. -/
def orgsAsk (P : Premises) : OrgsAsk := ⟨inputOrg P baseOrg, cellOrgs P, 5, qLand⟩

/-- Whatever the public entry answers over the listed organizations is *determined yes*. -/
theorem orgs_ask_sound {v : Verdict} {r : OrgsRoute}
    (h : ask (.orgs (orgsAsk .full)) = .orgs (.answered v r)) : v = .determined .yes :=
  (ask_sound_orgs h).trans orgs_landing

/-! ## Discrimination -/

/-- **One fixed supplier with `p₂` in both classes** (and its classes within the ranges) gives the
family's verdict. -/
theorem fixed_yes {A : Atoms} (hS : ∀ b ∈ portions, A.constituent 3 b → b ∈ supplyRange .full)
    (hB : ∀ b ∈ portions, A.constituent 4 b → b ∈ bodyRange .full) (h3 : A.constituent 3 1)
    (h4 : A.constituent 4 1) : semanticAnswerA A (input .full) qLand = .determined .yes := by
  rw [verdict_of ⟨true, false, false⟩]
  · rfl
  intro a
  cases a
  · simp only [Poss.has, true_iff]
    exact ⟨world 1 1 true true, world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨fun _ => h3, fun _ => rfl⟩)
      (fun _ => ⟨fun _ => h4, fun _ => rfl⟩), by rw [answer_world]; rfl⟩
  · simp only [Poss.has, Bool.false_eq_true, false_iff]
    intro h; cases only_yes hS hB h
  · simp only [Poss.has, Bool.false_eq_true, false_iff]; exact not_inapplicable _ _

/-- **A fixed supplier without `p₂` in both classes admits no situation.** -/
theorem fixed_none {A : Atoms} (hS : ∀ b ∈ portions, A.constituent 3 b → b ∈ supplyRange .full)
    (hB : ∀ b ∈ portions, A.constituent 4 b → b ∈ bodyRange .full)
    (h : ¬ (A.constituent 3 1 ∧ A.constituent 4 1)) :
    semanticAnswerA A (input .full) qLand = .noAdmissible := by
  rw [verdict_of ⟨false, false, false⟩]
  · rfl
  intro a
  have : ¬ PossibleAnsA A (input .full) qLand a := by
    rintro ⟨W, hW, -⟩
    obtain ⟨-, h1, h2⟩ := lands_on_p2 hS hB hW
    exact h ⟨h1, h2⟩
  cases a <;> simpa [Poss.has] using this

/-- **A determined verdict over a family of suppliers is the verdict of every member that admits a
situation** — so a determined verdict is always some fixed supplier's, and the family's content is
that every member admitting a situation agrees. -/
theorem member_of_determined {𝒜 : Set Atoms} {I : InputA} {q : Question} {a : Ans}
    (h : semanticAnswerOver 𝒜 I q = .determined a) {A : Atoms} (hA : A ∈ 𝒜)
    (hW : ∃ W, AdmissibleA A I W) : semanticAnswerA A I q = .determined a := by
  have hf := (Verdict.ofPoss_determined_iff _ _).1 h
  unfold semanticAnswerA
  rw [Verdict.ofPoss_determined_iff]
  intro b
  rw [possSemA_has]
  constructor
  · intro hb
    exact (hf b).1 ((possSemOver_has _ _ _ _).2 ⟨A, hA, hb⟩)
  · rintro rfl
    obtain ⟨W, hW⟩ := hW
    have : PossibleAnsA A I q (answerOfA A I q W) := ⟨W, hW, rfl⟩
    have e := (hf _).1 ((possSemOver_has _ _ _ _).2 ⟨A, hA, this⟩)
    rwa [e] at this

/-- **One fixed member**: its verdict is *yes* exactly when `p₂` occupies the cell below both
classes, and *no admissible situation* otherwise. -/
theorem fixed_member {A : Atoms} (hA : A ∈ (family .full).denote) :
    (semanticAnswerA A (input .full) qLand = .determined .yes ↔ A.constituent 3 1 ∧ A.constituent 4 1) ∧
      (semanticAnswerA A (input .full) qLand = .determined .yes ∨
        semanticAnswerA A (input .full) qLand = .noAdmissible) := by
  have hS : ∀ b ∈ portions, A.constituent 3 b → b ∈ supplyRange .full := fun _ _ h => family_supply hA h
  have hB : ∀ b ∈ portions, A.constituent 4 b → b ∈ bodyRange .full := fun _ _ h => family_body hA h
  by_cases h : A.constituent 3 1 ∧ A.constituent 4 1
  · exact ⟨⟨fun _ => h, fun _ => fixed_yes hS hB h.1 h.2⟩, Or.inl (fixed_yes hS hB h.1 h.2)⟩
  · rw [fixed_none hS hB h]
    exact ⟨⟨fun e => (by cases e), fun e => absurd e h⟩, Or.inr rfl⟩

/-- **The single interpreted organization** of the base classification, through the polar setting:
*determined yes*, the family's verdict. -/
theorem polar_landing : semanticAnswer (inputOrg .full baseOrg) qLand = .determined .yes := by
  rw [Organization.Atoms.semanticAnswer_eq]
  show semanticAnswerA baseOrg.atoms (input .full) qLand = _
  refine fixed_yes (fun b _ h => ?_) (fun b _ h => ?_) ((cellOrg_supply _ _ _).2 (by decide))
    ((cellOrg_body _ _ _).2 (by decide))
  · have := ((cellOrg_supply _ _ _).1 h).2
    simp at this; simp [supplyRange, Premises.full, opt]; omega
  · have := ((cellOrg_body _ _ _).1 h).2
    simp at this; simp [bodyRange, Premises.full, opt]; omega

/-- Whatever the public entry answers about the base organization is *determined yes*. -/
theorem polar_ask_sound {v : Verdict} {r : PolarRoute}
    (h : ask (.polar ⟨inputOrg .full baseOrg, qLand⟩) = .polar (.answered v r)) : v = .determined .yes :=
  (ask_sound_polar h).trans polar_landing

/-- **The union of the members** — the upper end, one fixed supplier — **gives the family's verdict
for every selection of premises.**  For this inference the variation of the suppliers can be
replaced by the most permissive one. -/
theorem union_agrees (P : Premises) :
    semanticAnswerA (upper P).toAtoms (input P) qLand =
      semanticAnswerOver (family P).denote (input P) qLand := by
  rw [verdict]
  cases hP : P.all
  · rw [ite_eq_right Bool.false_ne_true, verdict_of ⟨true, true, false⟩]
    · rfl
    intro a
    cases a
    · simp only [Poss.has, true_iff]; exact yes_upper P
    · simp only [Poss.has, true_iff]; exact no_upper P hP
    · simp only [Poss.has, Bool.false_eq_true, false_iff]; exact not_inapplicable _ P
  · rw [ite_eq_left rfl]
    obtain rfl := Premises.eq_full_of_all hP
    exact fixed_yes (fun _ _ h => family_supply (upper_mem _) h)
      (fun _ _ h => family_body (upper_mem _) h) ((tbl_supply _ _ _).2 (by decide))
      ((tbl_body _ _ _).2 (by decide))

/-- The lower end of the family: the known entries, none. -/
def lower : AtomTable := tbl [] []

/-- The lower end is the intersection of the members. -/
theorem lower_is_intersection (P : Premises) (k : Key) (b : Nat) :
    lower.toAtoms.holds k b ↔ ∀ A ∈ (family P).denote, A.holds k b := by
  constructor
  · intro h; simp [lower, tbl, classEntries, AtomTable.toAtoms] at h
  · intro h; exact h _ (tbl_mem (by simp) (by simp))

/-- **The intersection of the members** admits no situation: it puts no portion in either class. -/
theorem intersection_differs :
    semanticAnswerA lower.toAtoms (input .full) qLand = .noAdmissible :=
  fixed_none (fun _ _ h => by simp [lower, tbl_supply] at h) (fun _ _ h => by simp [lower, tbl_body] at h)
    (fun h => by simp [lower, tbl_supply] at h)

/-- **The meet of the members' answers is empty**: no answer is possible at every member (the lower
end admits nothing), while the family's answers, their join, are `{yes}`. -/
theorem members_meet_empty (a : Ans) :
    ¬ ∀ A ∈ (family .full).denote, PossibleAnsA A (input .full) qLand a := by
  intro h
  obtain ⟨W, hW, -⟩ := h _ (tbl_mem (P := .full) (S := []) (B := []) (by simp) (by simp))
  obtain ⟨-, h1, -⟩ := lands_on_p2 (fun _ _ h => by simp [tbl_supply] at h)
    (fun _ _ h => by simp [tbl_body] at h) hW
  simp [tbl_supply] at h1

/-! ### The perspectives asked apart -/

/-- Perspective `A`'s inquiry: the identification and all of `B`'s information deleted. -/
def sideA : Premises := { Premises.full with ident := false, recB := false, asmB := false, perspB := false }

/-- Perspective `B`'s inquiry: the identification and all of `A`'s information deleted. -/
def sideB : Premises :=
  { Premises.full with ident := false, recA := false, asmA := false, perspA := false, lawA := false }

/-- "Does the occurrence `B` recorded land on `p₂`?" -/
def qLand1 : Question := ⟨.tt, .refIs (.d 1) 1⟩

theorem answer_world1 (A : Atoms) (P : Premises) (r0 r1 : Nat) (v0 v1 : Bool) :
    answerOfA A (input P) qLand1 (world r0 r1 v0 v1) = if r1 = 1 then .yes else .no := by
  unfold answerOfA
  have hp : fsemA A (input P).nDesc (world r0 r1 v0 v1) (input P).laws [] qLand1.presup := by
    simp [qLand1, fsemA]
  rw [ite_eq_left hp]
  simp [qLand1, fsemA, Tm.eval, world]

/-- **Each perspective asked apart leaves its landing open** — the possible answers of each are
*yes* and *no*, so joining or meeting them gives both — while the two together, with the landing
identified, determine it. -/
theorem perspectives_apart :
    LandingOpen sideA ∧
      semanticAnswerOver (family sideB).denote (input sideB) qLand1 = .underdetermined ⟨true, true, false⟩ ∧
      semanticAnswerOver (family .full).denote (input .full) qLand = .determined .yes := by
  refine ⟨by unfold LandingOpen; rw [verdict]; rfl, ?_, landing_determined⟩
  rw [verdictOver_of ⟨true, true, false⟩]
  · rfl
  have hS : ∀ b, (upper sideB).toAtoms.constituent 3 b ↔ b ∈ supplyRange sideB := tbl_supply _ _
  have hB : ∀ b, (upper sideB).toAtoms.constituent 4 b ↔ b ∈ bodyRange sideB := tbl_body _ _
  intro a
  cases a
  · simp only [Poss.has, true_iff]
    refine ⟨_, upper_mem sideB, world 1 1 true true, world_admissible (by decide) (by decide)
      (fun _ => by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => by cases h)
      (fun _ => by simp [hB, bodyRange]), by rw [answer_world1]; rfl⟩
  · simp only [Poss.has, true_iff]
    refine ⟨_, upper_mem sideB, world 2 2 true true, world_admissible (by decide) (by decide)
      (fun _ => by decide) (fun h => by cases h) (fun _ => rfl) (fun _ => rfl) (fun h => by cases h)
      (fun _ => by simp [hB, bodyRange]), by rw [answer_world1]; rfl⟩
  · simp only [Poss.has, Bool.false_eq_true, false_iff]
    rintro ⟨A, -, W, -, h⟩
    unfold answerOfA at h
    rw [ite_eq_left (by simp [qLand1, fsemA])] at h
    split at h <;> cases h

/-! ### One combination fact in place of the perspectives' laws -/

/-- **The combination fact**: every portion in both classes is `p₂` or `q`.  In a cell
organization it says which cells lie below both class blobs
(`Organization.CellGen.Spec.below_both_iff`); it belongs to neither perspective alone. -/
def Combination (A : Atoms) : Prop :=
  ∀ b ∈ portions, A.constituent 3 b → A.constituent 4 b → b = 1 ∨ b = 3

/-- The family with the three laws replaced by the combination fact: every supplier of the two
classes over the portions whose combinations satisfy it. -/
def combFamily : Set Atoms :=
  {A | (∀ k b, A.holds k b → (k, b) ∈ classEntries portions portions) ∧ Combination A}

/-- The family entails the combination fact. -/
theorem combination_entailed : ∀ A ∈ (family .full).denote, Combination A := by
  intro A hA b _ h3 h4
  have h1 := family_supply hA h3
  have h2 := family_body hA h4
  simp [supplyRange, bodyRange, Premises.full, opt] at h1 h2
  omega

/-- The combination fact is strictly weaker than the three laws: it admits `p₃` in the supply
class. -/
theorem combination_weaker :
    (tbl [2] []).toAtoms ∈ combFamily ∧ (tbl [2] []).toAtoms ∉ (family .full).denote := by
  refine ⟨⟨fun k b h => ?_, fun b _ _ h4 => by simp [tbl_body] at h4⟩, fun h => ?_⟩
  · simp only [tbl, AtomTable.toAtoms, Atoms.holds_ofHolds, mem_classEntries] at h ⊢
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · left; simp at h; subst h; simp [portions]
    · simp at h
  · have := family_supply h ((tbl_supply [2] [] 2).2 (by simp))
    simp [supplyRange, Premises.full, opt] at this

/-- **The combination fact replaces the perspectives' three laws**: over its family the occurrence
is determined to land on `p₂`. -/
theorem combination_same :
    semanticAnswerOver combFamily (input .full) qLand = .determined .yes := by
  rw [verdictOver_of ⟨true, false, false⟩]
  · rfl
  intro a
  cases a
  · simp only [Poss.has, true_iff]
    refine ⟨_, ⟨fun k b h => ?_, combination_entailed _ (upper_mem _)⟩, yes_upper .full⟩
    have := (mem_family.1 (upper_mem .full)) k b h
    rw [mem_classEntries] at this ⊢
    rcases this with ⟨e, hb⟩ | ⟨e, hb⟩
    · exact Or.inl ⟨e, supplyRange_portions _ _ hb⟩
    · exact Or.inr ⟨e, bodyRange_portions _ _ hb⟩
  · simp only [Poss.has, Bool.false_eq_true, false_iff]
    rintro ⟨A, ⟨-, hc⟩, W, hW, h⟩
    obtain ⟨b, hb0, hbP, hb3, hS, hB⟩ := landing_in_both hW
    rcases hc b hbP hS hB with rfl | rfl
    · rw [answerOf_qLand, ite_eq_left hb0] at h; cases h
    · exact hb3 rfl
  · simp only [Poss.has, Bool.false_eq_true, false_iff]
    rintro ⟨A, -, h⟩; exact not_inapplicable A _ h

/-- The union of the combination family's members: every class entry over the portions. -/
def combUpper : AtomTable := tbl portions portions

theorem combUpper_is_union (k : Key) (b : Nat) :
    combUpper.toAtoms.holds k b ↔ ∃ A ∈ combFamily, A.holds k b := by
  constructor
  · intro h
    simp only [combUpper, tbl, AtomTable.toAtoms, Atoms.holds_ofHolds, mem_classEntries] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine ⟨(tbl [b] []).toAtoms, ⟨fun k' b' h' => ?_, fun b' _ _ h4 => by simp [tbl_body] at h4⟩,
        (tbl_supply _ _ _).2 (by simp)⟩
      simp only [tbl, AtomTable.toAtoms, Atoms.holds_ofHolds, mem_classEntries] at h' ⊢
      rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · simp at h'; subst h'; exact Or.inl ⟨rfl, h⟩
      · simp at h'
    · refine ⟨(tbl [] [b]).toAtoms, ⟨fun k' b' h' => ?_, fun b' _ h3 _ => by simp [tbl_supply] at h3⟩,
        (tbl_body _ _ _).2 (by simp)⟩
      simp only [tbl, AtomTable.toAtoms, Atoms.holds_ofHolds, mem_classEntries] at h' ⊢
      rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · simp at h'
      · simp at h'; subst h'; exact Or.inr ⟨rfl, h⟩
  · rintro ⟨A, ⟨hA, -⟩, h⟩
    simpa [combUpper, tbl, AtomTable.toAtoms] using hA k b h

/-- **…but the union of that family's members leaves the landing open**: reading the combination
family by its union admits a landing on `p₁`. -/
theorem combination_union_differs :
    semanticAnswerA combUpper.toAtoms (input .full) qLand = .underdetermined ⟨true, true, false⟩ := by
  rw [verdict_of ⟨true, true, false⟩]
  · rfl
  have hS : ∀ b, combUpper.toAtoms.constituent 3 b ↔ b ∈ portions := tbl_supply _ _
  have hB : ∀ b, combUpper.toAtoms.constituent 4 b ↔ b ∈ portions := tbl_body _ _
  intro a
  cases a
  · simp only [Poss.has, true_iff]
    exact ⟨world 1 1 true true, world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [hS, portions])
      (fun _ => by simp [hB, portions]), by rw [answer_world]; rfl⟩
  · simp only [Poss.has, true_iff]
    exact ⟨world 0 0 true true, world_admissible (by decide) (by decide) (fun _ => by decide)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [hS, portions])
      (fun _ => by simp [hB, portions]), by rw [answer_world]; rfl⟩
  · simp only [Poss.has, Bool.false_eq_true, false_iff]; exact not_inapplicable _ _

/-- A table of the portions satisfying the combination fact is a member of its family. -/
theorem tbl_mem_comb {S B : List Nat} (hS : ∀ b ∈ S, b ∈ portions) (hB : ∀ b ∈ B, b ∈ portions)
    (hc : ∀ b ∈ portions, b ∈ S → b ∈ B → b = 1 ∨ b = 3) : (tbl S B).toAtoms ∈ combFamily := by
  refine ⟨fun k b h => ?_, fun b hb h3 h4 => hc b hb ((tbl_supply _ _ _).1 h3) ((tbl_body _ _ _).1 h4)⟩
  simp only [tbl, AtomTable.toAtoms, Atoms.holds_ofHolds, mem_classEntries] at h ⊢
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, hS b h⟩
  · exact Or.inr ⟨rfl, hB b h⟩

/-- **The combination family is not an interval**: an interval holding the suppliers that put `p₁`
in one class and nothing else, and the empty one, also holds the supplier putting `p₁` in both. -/
theorem combination_not_interval (V : AtomInterval) : V.family ≠ combFamily := by
  intro h
  have m : ∀ {S B : List Nat}, (tbl S B).toAtoms ∈ combFamily → (tbl S B).toAtoms ∈ V.family :=
    fun hm => h ▸ hm
  have h0 := m (tbl_mem_comb (S := []) (B := []) (by simp) (by simp) (by simp))
  have hS := m (tbl_mem_comb (S := [0]) (B := []) (by simp [portions]) (by simp) (by simp))
  have hB := m (tbl_mem_comb (S := []) (B := [0]) (by simp) (by simp [portions]) (by simp))
  have hboth : (tbl [0] [0]).toAtoms ∈ V.family := by
    refine ⟨fun e he => ?_, fun k b hk => ?_⟩
    · have := h0.1 e he
      simp [tbl, classEntries, AtomTable.toAtoms] at this
    · simp only [tbl, AtomTable.toAtoms, Atoms.holds_ofHolds, mem_classEntries] at hk
      rcases hk with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · simp at hb; subst hb; exact hS.2 _ _ ((tbl_supply _ _ _).2 (by simp))
      · simp at hb; subst hb; exact hB.2 _ _ ((tbl_body _ _ _).2 (by simp))
  have hc := (h ▸ hboth : (tbl [0] [0]).toAtoms ∈ combFamily).2 0 (by decide)
    ((tbl_supply _ _ _).2 (by simp)) ((tbl_body _ _ _).2 (by simp))
  omega

/-- The combination fact, checked on a classification. -/
def combOK (S B : List Nat) : Bool :=
  portions.all fun b => if S.contains b && B.contains b then b == 1 || b == 3 else true

/-- **The combination family, declared**: the listed tables of the classifications of the portions
that satisfy the combination fact. -/
def combTables : List AtomTable :=
  ((((Language.subsets portions).flatMap fun S => (Language.subsets portions).map fun B => (S, B)).filter
    fun c => combOK c.1 c.2).map fun c => tbl c.1 c.2)

def combListed : SupplierFamily := .listed 5 combTables

theorem combOK_iff (S B : List Nat) :
    combOK S B = true ↔ ∀ b ∈ portions, b ∈ S → b ∈ B → b = 1 ∨ b = 3 := by
  unfold combOK
  rw [List.all_eq_true]
  apply forall₂_congr
  intro b _
  by_cases hS : b ∈ S <;> by_cases hB : b ∈ B <;> simp [hS, hB]

open Classical in
/-- **The declared combination family has the verdict of the combination family.** -/
theorem combListed_eq :
    semanticAnswerOver combListed.denote (input .full) qLand =
      semanticAnswerOver combFamily (input .full) qLand := by
  refine over_sameClasses (fun A hA => ?_) (fun A hA => ?_) .full ⟨rfl, rfl⟩
  · obtain ⟨T, hT, rfl⟩ := hA
    simp only [combTables, List.mem_map, List.mem_filter, List.mem_flatMap] at hT
    obtain ⟨⟨S, B⟩, ⟨⟨S', hS', hB'⟩, hok⟩, rfl⟩ := hT
    obtain ⟨B', hB'', he⟩ := hB'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have sS := Language.sublist_of_mem_subsets hS'
    have sB := Language.sublist_of_mem_subsets hB''
    refine ⟨(tbl S' B').toAtoms, ⟨fun k b h => ?_, fun b hb h3 h4 => ?_⟩, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    · simp only [tbl, AtomTable.toAtoms, Atoms.holds_ofHolds, mem_classEntries] at h ⊢
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, sS.subset h⟩
      · exact Or.inr ⟨rfl, sB.subset h⟩
    · exact (combOK_iff S' B').1 hok b hb ((tbl_supply _ _ _).1 h3) ((tbl_body _ _ _).1 h4)
  · obtain ⟨-, hc⟩ := hA
    let S := portions.filter fun b => decide (A.constituent 3 b)
    let B := portions.filter fun b => decide (A.constituent 4 b)
    refine ⟨(tbl S B).toAtoms, ⟨tbl S B, ?_, rfl⟩, fun b hb => ?_⟩
    · simp only [combTables, List.mem_map, List.mem_filter, List.mem_flatMap]
      refine ⟨(S, B), ⟨⟨S, Language.mem_subsets List.filter_sublist,
        ⟨B, Language.mem_subsets List.filter_sublist, rfl⟩⟩, ?_⟩, rfl⟩
      rw [combOK_iff]
      intro b hb h3 h4
      simp only [S, B, List.mem_filter, decide_eq_true_eq] at h3 h4
      exact hc b hb h3.2 h4.2
    · rw [tbl_supply, tbl_body]
      simp only [S, B, List.mem_filter, decide_eq_true_eq]
      exact ⟨⟨fun h => h.2, fun h => ⟨hb, h⟩⟩, ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩⟩

theorem combListed_landing :
    semanticAnswerOver combListed.denote (input .full) qLand = .determined .yes := by
  rw [combListed_eq]; exact combination_same

/-- Whatever the public entry answers over the declared combination family is *determined yes*. -/
theorem combination_ask_sound {v : Verdict} {r : SuppliedRoute}
    (h : ask (.supplied ⟨input .full, combListed, qLand⟩) = .supplied (.answered v r)) :
    v = .determined .yes := by
  rw [ask_sound_supplied h]; exact combListed_landing

/-! ### The substitution criterion over situations of varying suppliers -/

/-- A situation of the varying family: a supplier together with an interpretation. -/
abbrev Situation := Atoms × World

/-- The admissible situations under the premises `P`: a member of the family and an interpretation
admissible under it. -/
def Adm (P : Premises) : Set Situation :=
  {x | x.1 ∈ (family P).denote ∧ AdmissibleA x.1 (input P) x.2}

/-- Where the occurrence lands. -/
def landing (x : Situation) : Option Nat := x.2.ref 0

/-- Deleting premises keeps every admissible situation of the full premises. -/
theorem adm_full_subset (P : Premises) : Adm .full ⊆ Adm P := by
  rintro ⟨A, W⟩ ⟨hA, hW⟩
  refine ⟨mem_family.2 fun k b h => ?_, ⟨hW.dom, hW.exist, fun c hc => ?_, fun r hr => ?_⟩⟩
  · have := (mem_family.1 hA) k b h
    rw [mem_classEntries] at this ⊢
    rcases this with ⟨e, hb⟩ | ⟨e, hb⟩
    · exact Or.inl ⟨e, by simp [supplyRange, Premises.full, opt] at hb; simp [supplyRange]; omega⟩
    · exact Or.inr ⟨e, by simp [bodyRange, Premises.full, opt] at hb; simp [bodyRange]; omega⟩
  · apply hW.cons
    rcases mem_constraints hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [input, Premises.full, opt]
  · have hr' := hW.rep r hr
    simp only [input, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [show reportA.source = 0 from rfl, policyOf_zero] at hr' ⊢
      cases P.recA
      · simp [pol, reportHolds]
      · exact hr'
    · rw [show reportB.source = 1 from rfl, policyOf_one] at hr' ⊢
      cases P.recB
      · simp [pol, reportHolds]
      · exact hr'

/-- The base situation: the base classification, both records landing on `p₂`. -/
def baseSit : Situation := ((tbl [0, 1] [1, 2]).toAtoms, world 1 1 true true)

theorem baseSit_mem : baseSit ∈ Adm .full :=
  ⟨tbl_mem (by decide) (by decide), world_admissible (by decide) (by decide) (fun _ => by decide)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [baseSit, tbl_supply])
    (fun _ => by simp [baseSit, tbl_body])⟩

/-- **The inference, as a field over situations**: the landing is `p₂`. -/
theorem landing_field : Cascade.Answer.Field.Determined (Adm .full) landing (some 1) :=
  ⟨⟨baseSit, baseSit_mem⟩, fun _ hx =>
    (lands_on_p2 (fun _ _ h => family_supply hx.1 h) (fun _ _ h => family_body hx.1 h) hx.2).1⟩

/-- All of `B`'s information deleted: its record, its assembly and its law. -/
def deleteB : Premises := { Premises.full with recB := false, asmB := false, perspB := false }

/-- All of `A`'s information deleted: its record, its assembly and its two laws. -/
def deleteA : Premises :=
  { Premises.full with recA := false, asmA := false, perspA := false, lawA := false }

/-- Perspective `A`'s vocabulary: its class and its record's attribute. -/
def viewA (x : Situation) : (Nat → Prop) × (Nat → Bool) := (fun b => x.1.constituent 3 b, x.2.val 0)

/-- Perspective `B`'s vocabulary: its class and its record's attribute. -/
def viewB (x : Situation) : (Nat → Prop) × (Nat → Bool) := (fun b => x.1.constituent 4 b, x.2.val 1)

/-- With `B` deleted: `A`'s view of the base situation, landing on `p₁`. -/
def witnessB : Situation := ((tbl [0, 1] []).toAtoms, world 0 0 true false)

/-- With `A` deleted: `B`'s view of the base situation, landing on `p₃`. -/
def witnessA : Situation := ((tbl [] [1, 2]).toAtoms, world 2 2 false true)

theorem witnessB_mem : witnessB ∈ Adm deleteB :=
  ⟨tbl_mem (by decide) (by decide), world_admissible (by decide) (by decide) (fun _ => by decide)
    (fun _ => rfl) (fun _ => rfl) (fun h => by cases h) (fun _ => by simp [witnessB, tbl_supply])
    (fun h => by cases h)⟩

theorem witnessA_mem : witnessA ∈ Adm deleteA :=
  ⟨tbl_mem (by decide) (by decide), world_admissible (by decide) (by decide) (fun _ => by decide)
    (fun _ => rfl) (fun h => by cases h) (fun _ => rfl) (fun h => by cases h)
    (fun _ => by simp [witnessA, tbl_body])⟩

/-- **Perspective `B` is indispensable** over the varying suppliers, for every grammar of facts
about `A`'s vocabulary (`Cascade.Substitution.indispensable_of_witness`): a situation with all of
`B`'s information deleted has `A`'s view of the base situation and lands on `p₁`. -/
theorem B_indispensable (G : Set ((Nat → Prop) × (Nat → Bool) → Prop)) :
    Cascade.Substitution.Indispensable G (Adm .full) (Adm deleteB) viewA landing :=
  Cascade.Substitution.indispensable_of_witness (adm_full_subset _) witnessB_mem baseSit_mem
    (Prod.ext (funext fun b => propext (by
      show (tbl [0, 1] []).toAtoms.constituent 3 b ↔ (tbl [0, 1] [1, 2]).toAtoms.constituent 3 b
      rw [tbl_supply, tbl_supply])) rfl) (by decide)

/-- **Perspective `A` is indispensable**, for every grammar of facts about `B`'s vocabulary. -/
theorem A_indispensable (G : Set ((Nat → Prop) × (Nat → Bool) → Prop)) :
    Cascade.Substitution.Indispensable G (Adm .full) (Adm deleteA) viewB landing :=
  Cascade.Substitution.indispensable_of_witness (adm_full_subset _) witnessA_mem baseSit_mem
    (Prod.ext (funext fun b => propext (by
      show (tbl [] [1, 2]).toAtoms.constituent 4 b ↔ (tbl [0, 1] [1, 2]).toAtoms.constituent 4 b
      rw [tbl_body, tbl_body])) rfl) (by decide)

/-- The three laws deleted; records, assemblies, licensing and identification kept. -/
def deleteLaws : Premises := { Premises.full with perspA := false, lawA := false, perspB := false }

/-- The joint vocabulary of the supplier: both classes. -/
def viewAB (x : Situation) : (Nat → Prop) × (Nat → Prop) :=
  (fun b => x.1.constituent 3 b, fun b => x.1.constituent 4 b)

/-- **With the joint view, the three laws are replaceable** by one fact about the two classes
(`Cascade.Substitution.replaceable_univ_iff`): a situation whose classes are those of a member lands
on `p₂`.  `Combination` is one such fact (`combination_same`). -/
theorem laws_replaceable :
    Cascade.Substitution.Replaceable Set.univ (Adm .full) (Adm deleteLaws) viewAB landing := by
  rw [Cascade.Substitution.replaceable_univ_iff (adm_full_subset _) landing_field]
  rintro ⟨A, W⟩ ⟨-, hW⟩ ⟨⟨A', W'⟩, ⟨hA', -⟩, e⟩
  simp only [viewAB, Prod.mk.injEq] at e
  obtain ⟨e3, e4⟩ := e
  have hS : ∀ b ∈ portions, A.constituent 3 b → b ∈ supplyRange .full := fun b _ h =>
    family_supply hA' (by rw [show A'.constituent 3 b = A.constituent 3 b from congrFun e3 b]; exact h)
  have hB : ∀ b ∈ portions, A.constituent 4 b → b ∈ bodyRange .full := fun b _ h =>
    family_body hA' (by rw [show A'.constituent 4 b = A.constituent 4 b from congrFun e4 b]; exact h)
  exact (lands_on_p2 hS hB (W := W) hW).1

/-! ### The same inference as the two-perspective family of `Organization.Indispensable` -/

open Classical in
/-- **A situation of the varying family, read as a situation of `Organization.Indispensable`**: the
landing, the two classes, and the two records' attributes at the landing. -/
noncomputable def toSit (x : Situation) : Organization.Indispensable.Sit :=
  let b := (x.2.ref 0).getD 0
  ⟨b, fun n => decide (x.1.constituent 3 n), fun n => decide (x.1.constituent 4 n), x.2.val 0 b,
    x.2.val 1 b⟩

/-- **The translation is sound**: every admissible situation of the full premises goes into the
family `Organization.Indispensable.Γ`, and keeps its landing.  So the landing over the varying
suppliers is also a consequence of `Organization.Indispensable.landing_determined`. -/
theorem toSit_mem {x : Situation} (hx : x ∈ Adm .full) :
    toSit x ∈ Organization.Indispensable.Γ ∧ landing x = some (toSit x).land := by
  obtain ⟨A, W⟩ := x
  obtain ⟨hA, hW⟩ := hx
  dsimp only at hA hW
  obtain ⟨b, hb0, hbP, hb3, hS, hB⟩ := landing_in_both hW
  obtain ⟨-, -, -, hid, hrA, hrB, -, -⟩ := premises_hold hW
  have hb1 : W.ref 1 = some b := by
    obtain ⟨b', h0, h1⟩ := hid rfl
    rw [hb0] at h0; cases h0; exact h1
  have hv0 : W.val 0 b = true := by
    obtain ⟨b', h0, h⟩ := hrA rfl; rw [hb0] at h0; cases h0; exact h
  have hv1 : W.val 1 b = true := by
    obtain ⟨b', h1, h⟩ := hrB rfl; rw [hb1] at h1; cases h1; exact h
  have hland : (toSit (A, W)).land = b := by simp [toSit, hb0]
  have rS : ∀ n, A.constituent 3 n → n = 0 ∨ n = 1 ∨ n = 3 := fun n h => by
    have := family_supply hA h; simpa [supplyRange, Premises.full, opt] using this
  have rB : ∀ n, A.constituent 4 n → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := fun n h => by
    have := family_body hA h; simpa [bodyRange, Premises.full, opt] using this
  refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, by simp [landing, toSit, hb0]⟩
  · show (toSit (A, W)).land ≠ 3; rw [hland]; exact hb3
  · show (toSit (A, W)).sbit = (toSit (A, W)).inS (toSit (A, W)).land
    rw [hland]; simp [toSit, hb0, hv0, hS]
  · show (toSit (A, W)).sbit = true; simp [toSit, hb0, hv0]
  · show (toSit (A, W)).inS 2 = false
    simp only [toSit, decide_eq_false_iff_not]; intro h; have := rS 2 h; omega
  · intro n hn
    simp only [toSit, decide_eq_false_iff_not]; intro h
    rcases rS n h with rfl | rfl | rfl <;> simp at hn
  · show (toSit (A, W)).bbit = (toSit (A, W)).body (toSit (A, W)).land
    rw [hland]; simp [toSit, hb0, hv1, hB]
  · show (toSit (A, W)).bbit = true; simp [toSit, hb0, hv1]
  · show (toSit (A, W)).body 0 = false
    simp only [toSit, decide_eq_false_iff_not]; intro h; have := rB 0 h; omega

/-- The landing over the varying suppliers, derived from the two-perspective family. -/
theorem landing_via_indispensable {x : Situation} (hx : x ∈ Adm .full) : landing x = some 1 := by
  obtain ⟨hm, hl⟩ := toSit_mem hx
  rw [hl, Organization.Indispensable.land_eq hm]

/-! ### Perspectives as orthogonal components -/

/-- **The product presentation cannot carry the inference**: whenever `p₂` is in both classes — as it
is in every member that admits a situation (`fixed_member`) — the presentation with the two
perspectives as orthogonal components (`Organization.CellGen.Spec.prodOrg`) fails Harel's
disjointness clause, and the polar setting refuses it as malformed. -/
theorem product_refused (S B : List Nat) (h1 : 1 ∈ S) (h2 : 1 ∈ B) :
    ∃ s, validatePolar ⟨inputOrg .full (spec S B).prodOrg, qLand⟩ = some (.malformed s) := by
  have hd : (spec S B).prodH.disjointSource = false :=
    (spec S B).prod_shared_not_disjointSource (b := 1) (k := 0) (k' := 1)
      (by show 1 ∈ portions; decide) (by show 0 < 2; decide) (by show 1 < 2; decide)
      (by show [0, 1].getD 0 0 < 2; decide) (by show [0, 1].getD 1 0 < 2; decide)
      (by show [0, 1].getD 0 0 ≠ [0, 1].getD 1 0; decide) (by simp [spec, h1]) (by simp [spec, h2])
  have hw : (spec S B).prodOrg.wellFormed = false := by
    rw [Bool.eq_false_iff]
    intro h
    unfold Org.wellFormed at h
    simp only [Bool.and_eq_true] at h
    exact Bool.false_ne_true (hd.symm.trans h.1.2)
  have hc : (inputOrg .full (spec S B).prodOrg).checkWF = false := by
    rw [Organization.Supplier.checkWF_eq]
    simp [inputOrg, hw]
  simp [validatePolar, hc]

/-! ## Checks by evaluation -/

/-- The reply of the public entry over listed organizations. -/
def orgsReply : Reply → Option (Out OrgsRoute Verdict)
  | .orgs o => some o
  | _ => none

/-- The reply of the public entry over one organization. -/
def polarReply : Reply → Option (Out PolarRoute Verdict)
  | .polar o => some o
  | _ => none

/- The listed organizations through the public entry (executed). -/
#guard orgsReply (ask (.orgs (orgsAsk .full))) == some (.answered (.determined .yes) .listed)

/- One organization through the public entry (executed): the base cell organization is answered by
the relevance closure; its product presentation is refused by validation. -/
#guard polarReply (ask (.polar ⟨inputOrg .full baseOrg, qLand⟩)) ==
  some (.answered (.determined .yes) .closure)
#guard polarReply (ask (.polar ⟨inputOrg .full (spec [0, 1] [1, 2]).prodOrg, qLand⟩)) ==
  some (.refused (.invalid (.malformed "input not well formed (Cascade.Input.checkWF)")))

/- The combination family through the public entry (executed); `432` listed tables. -/
#guard combTables.length == 432
#guard suppliedReply (ask (.supplied ⟨input .full, combListed, qLand⟩)) ==
  some (.answered (.determined .yes) .evaluator)

end Cascade.Examples.SuppliedLanding
