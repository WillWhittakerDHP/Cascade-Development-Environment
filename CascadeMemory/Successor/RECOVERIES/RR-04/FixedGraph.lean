import Form.Check
import Form.Witness
import Form.Identity
import RECOVERIES.RelevancePilot.HistoricalCounting

open Form.Pres.OneHolder (P)
open BookIIAttachment (LVal)
open BookIIR (Gr Gr_completes)


/-! A fresh constrained-witness counterexample for the archived flag translation.
The source grammar and the flag, point and existence-coupling definitions below
are excerpts from the November 28 Same-Portion return (where the critic defined
Rival0), LEAN/BookIISite/{Lang,Compile,Rival0}.lean. The leaf-feature meanings
are from the November 27 Attachment return, LEAN/BookIIAttachment/{Support,Rival}.lean.
The Integrated return of November 28 proved the family theorem for this compiler.
Only the namespace, placement of lexical variables, and imports are adapted here.
The fixture and comparison after the flag definitions are retrospective; the fixture graph and its
completeness are `BookIIR.Gr`, `BookIIR.Gr_completes` and the leaf valuations' type
`BookIIAttachment.LVal`, from the excerpts in `RECOVERIES/RelevancePilot/HistoricalCounting.lean`. -/
namespace IntegratedRecovery.FixedGraph
open Form Form.Pres
def SomeSup (P : Pres) (G : Comp) (w : LVal) (a x : Nat) : Prop :=
  ∃ ℓ ∈ G.leaves, P.den G x ℓ ∧ w a ℓ = true
def CoSup (P : Pres) (G : Comp) (w : LVal) (a b x : Nat) : Prop :=
  ∃ ℓ ∈ G.leaves, P.den G x ℓ ∧ w a ℓ = true ∧ w b ℓ = true
/-- One leaf of `r` receives a direct connection from `s` and carries every feature of `as`. -/
def SameSiteL (P : Pres) (G : Comp) (w : LVal) (as : List Nat) (s r : Nat) : Prop :=
  ∃ f ∈ G.E, P.den G s f.1 ∧ P.den G r f.2 ∧ ∀ a ∈ as, w a f.2 = true
/-- The source-level site language. -/
inductive SF where
  | tt
  | ff
  | route (S T : List Nat) (ℓ : Nat)
  | ex (x : Nat)
  | some (a x : Nat)
  | same (as : List Nat) (s r : Nat)
  | co (a b x : Nat)
  | not (p : SF)
  | and (p q : SF)
  | or (p q : SF)
  deriving DecidableEq, Repr

namespace SF

/-- **The independent meaning** of a site formula in one situation. -/
def holds (P : Pres) (G : Comp) (w : LVal) : SF → Prop
  | tt => True
  | ff => False
  | route S T ℓ => P.Ans G S T ℓ
  | ex x => P.Exists G x
  | some a x => SomeSup P G w a x
  | same as s r => SameSiteL P G w as s r
  | co a b x => CoSup P G w a b x
  | not p => ¬ holds P G w p
  | and p q => holds P G w p ∧ holds P G w q
  | or p q => holds P G w p ∨ holds P G w q

/-- The declared referents a formula names. -/
def names : SF → List Nat
  | tt => []
  | ff => []
  | route S T _ => S ++ T
  | ex x => [x]
  | some _ x => [x]
  | same _ s r => [s, r]
  | co _ _ x => [x]
  | not p => names p
  | and p q => names p ++ names q
  | or p q => names p ++ names q

/-- The formula names only declared referents of `P` (its vocabulary is old). -/
def oldB (P : Pres) (φ : SF) : Bool := φ.names.all (fun x => decide (x ∈ P.refs))

/-- The same-site atoms of a formula, with multiplicity. -/
def sames : SF → List (List Nat × Nat × Nat)
  | same as s r => [(as, s, r)]
  | not p => sames p
  | and p q => sames p ++ sames q
  | or p q => sames p ++ sames q
  | _ => []

/-- The co-location atoms of a formula, with multiplicity. -/
def cos : SF → List (Nat × Nat × Nat)
  | co a b x => [(a, b, x)]
  | not p => cos p
  | and p q => cos p ++ cos q
  | or p q => cos p ++ cos q
  | _ => []

/-- The number of site variables a formula can need: its co-witness atoms.  This is the
compiler's site budget per open holder. -/
def sites (φ : SF) : Nat := φ.sames.length + φ.cos.length

/-- The features a formula mentions. -/
def feats : SF → List Nat
  | some a _ => [a]
  | same as _ _ => as
  | co a b _ => [a, b]
  | not p => feats p
  | and p q => feats p ++ feats q
  | or p q => feats p ++ feats q
  | _ => []

end SF
section
variable (enc : Nat → Nat)

/-- Support somewhere below `x`, at holder level (the critic's encoding). -/
def supC (Q : Pres) (a x : Nat) : Lf := Lf.disj ((Q.holdersBelow x).map (fun h => .atom (.attr (enc a) h)))

/-- All features of `as` at the point `p`. -/
def attrsAt (as : List Nat) (p : Nat) : Lf := Lf.conj (as.map (fun a => .atom (.attr (enc a) p)))

/-- **Same site, compiled**: some point below `r` receives a direct connection from `s` and carries
every feature of `as`. -/
def siteLfL (Q : Pres) (as : List Nat) (s r : Nat) : Lf :=
  Lf.disj (((Q.holdersBelow r).filter Q.isPoint).map
    (fun p => .and (.atom (.route [s] [p] 1)) (attrsAt enc as p)))

/-- **Co-location, compiled**: some existing point below `x` carries both features. -/
def coLf (Q : Pres) (a b x : Nat) : Lf :=
  Lf.disj (((Q.holdersBelow x).filter Q.isPoint).map
    (fun p => .and (.atom (.ex p)) (.and (.atom (.attr (enc a) p)) (.atom (.attr (enc b) p)))))

/-- A remainder attribute implies existence of its holder. -/
def coupleC (Q : Pres) (fs : List Nat) : Lf :=
  Lf.conj (Q.holders.flatMap (fun h => fs.map (fun a => Lf.imp (.atom (.attr (enc a) h)) (.atom (.ex h)))))
end
namespace Rival0
/-- Reserved attribute codes start above every feature code of the formula. -/
def B (φ : SF) : Nat := (φ.feats.foldr max 0) + 1
def sd (φ : SF) := φ.sames.dedup
def cd (φ : SF) := φ.cos.dedup
def codeS (φ : SF) (t : List Nat × Nat × Nat) : Nat := B φ + (sd φ).idxOf t
def codeC (φ : SF) (t : Nat × Nat × Nat) : Nat := B φ + (sd φ).length + (cd φ).idxOf t
def opensBelow (P : Pres) (x : Nat) : List Nat := (P.holdersBelow x).filter (fun h => decide (h ∈ P.openI))

def cF0 (P : Pres) (φ : SF) : SF → Lf
  | .tt => .tt
  | .ff => .ff
  | .route S T ℓ => .atom (.route S T ℓ)
  | .ex x => .atom (.ex x)
  | .some a x => supC id P a x
  | .same as s r => if as = [] then .atom (.route [s] [r] 1) else
      .or (siteLfL id P as s r) (Lf.disj ((opensBelow P r).map (fun h => .atom (.attr (codeS φ (as, s, r)) h))))
  | .co a b x => if a = b then supC id P a x else
      .or (coLf id P a b x) (Lf.disj ((opensBelow P x).map (fun h => .atom (.attr (codeC φ (a, b, x)) h))))
  | .not p => .not (cF0 P φ p)
  | .and p q => .and (cF0 P φ p) (cF0 P φ q)
  | .or p q => .or (cF0 P φ p) (cF0 P φ q)

def impS (P : Pres) (k j : List Nat × Nat × Nat) : Bool :=
  decide (j.2.1 ∈ P.ups k.2.1) && j.1.all (fun b => decide (b ∈ k.1))
def impSC (k : List Nat × Nat × Nat) (j : Nat × Nat × Nat) : Bool := decide (j.1 ∈ k.1) && decide (j.2.1 ∈ k.1)
def impC (k j : Nat × Nat × Nat) : Bool :=
  (decide (j.1 = k.1) || decide (j.1 = k.2.1)) && (decide (j.2.1 = k.1) || decide (j.2.1 = k.2.1))

def axioms0 (P : Pres) (φ : SF) : Lf :=
  let S := (sd φ).filter (fun t => t.1 ≠ [])
  let C := (cd φ).filter (fun t => t.1 ≠ t.2.1)
  let xs := fun (t : List Nat × Nat × Nat) h => Lf.atom (.attr (codeS φ t) h)
  let xc := fun (t : Nat × Nat × Nat) h => Lf.atom (.attr (codeC φ t) h)
  Lf.conj (P.holders.filter (fun h => decide (h ∈ P.openI)) |>.flatMap (fun h =>
    let Sh := S.filter (fun t => decide (t.2.2 ∈ P.ups h))
    let Ch := C.filter (fun t => decide (t.2.2 ∈ P.ups h))
    (Sh.map (fun t => Lf.imp (xs t h) (.and (.atom (.route [t.2.1] [h] 1))
        (Lf.conj (t.1.map (fun a => .atom (.attr a h))))))) ++
    (Ch.map (fun t => Lf.imp (xc t h) (.and (.atom (.attr t.1 h)) (.atom (.attr t.2.1 h))))) ++
    (Sh.flatMap (fun k => (Sh.filter (fun j => impS P k j)).map (fun j => Lf.imp (xs k h) (xs j h)))) ++
    (Sh.flatMap (fun k => (Ch.filter (fun j => impSC k j)).map (fun j => Lf.imp (xs k h) (xc j h)))) ++
    (Ch.flatMap (fun k => (Ch.filter (fun j => impC k j)).map (fun j => Lf.imp (xc k h) (xc j h))))))

/-- The fragment `F0`. -/
def frag0 (P : Pres) (φ : SF) : Bool :=
  φ.sames.all (fun t => P.isPoint t.2.1 && (opensBelow P t.2.2).all (fun h => !P.hasChild h)) &&
  φ.cos.all (fun t => (opensBelow P t.2.2).all (fun h => !P.hasChild h))
end Rival0
open Rival0

def source : SF := .and (.some 0 2) (.and (.some 1 2) (.not (.co 0 1 2)))
def inventory : SF := .and source .tt
def compiled : Lf :=
  .and (cF0 P inventory (.and source .tt)) (.and (axioms0 P inventory) (coupleC id P inventory.feats))

def values : Val := ⟨fun a x => x == 2 && a < 2, fun _ _ => false,
  fun _ => false, fun _ _ _ => false⟩

def readAtom : Atom → Bool
  | .ex x => Gr.leaves.any (fun l => P.denB Gr x l)
  | .route s t k => P.ansB Gr s t k
  | .attr a x => values.attr a x
  | .mem x t => values.mem x t
  | .prop k => values.prop k
  | .slot n a c => values.slot n a c

theorem readAtom_eq (a : Atom) : readAtom a = P.truth Gr values a := by
  apply Bool.eq_iff_iff.mpr
  rw [Pres.truth_iff]
  cases a with
  | ex x => simp [readAtom, Pres.AHolds, Pres.Exists, Pres.denB_iff]
  | route s t k => exact P.ansB_iff Gr_completes s t k
  | attr _ _ => rfl
  | mem _ _ => rfl
  | prop _ => rfl
  | slot _ _ _ => rfl

/-- Even within the guard, one admitted compiled witness cannot be decoded
at the same graph. Both features must occur, and they must occur separately. -/
theorem no_fixed_graph_decoder :
    P.wellDeclared = true ∧ SF.oldB P inventory = true ∧ frag0 P inventory = true ∧
    P.Completes Gr ∧ compiled.holds P Gr values ∧ ¬ ∃ w, source.holds P Gr w := by
  refine ⟨by decide, by decide, by decide, Gr_completes, ?_, ?_⟩
  · apply (Lf.holds_iff_eval P Gr values compiled).2
    rw [← Lf.eval_congr compiled (fun a _ => readAtom_eq a)]
    decide
  · rintro ⟨w, ⟨l, hl, hd, ha⟩, ⟨k, hk, _, hb⟩, noBoth⟩
    have el : l = 100 := by simpa [Gr] using hl
    have ek : k = 100 := by simpa [Gr] using hk
    subst l
    subst k
    exact noBoth ⟨100, by simp [Gr], hd, ha, hb⟩

end IntegratedRecovery.FixedGraph
