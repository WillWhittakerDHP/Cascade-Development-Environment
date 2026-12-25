import Form.Check
import Form.Witness
import Form.Identity
import CascadeMemory.Form.LeafClaim.PortionFormulas

open Form.Pres.OneHolder (P)
open Cascade.Form.LeafClaim.PortionFormulas (LVal)
open Cascade.Form.LeafClaim.PortionFormulas.OneHolder (Gr Gr_completes)

/-!
# Shared-portion formulas and their translation to flags on holders

`SF` is a language of claims about a completion with a feature valuation of its leaves: that some portion of a referent
has a feature, that one portion has two (`co`), and that one portion receives a connection from a referent and has given
features (`same`).  Wherever connections end at leaves, each such formula has the truth of a claim of `QF`
(`toQF_holds`).  `CodedFragment.cF0` and `CodedFragment.axioms0` translate such a formula into `Form.Lf`, with a flag
at each open holder for each atom that needs one leaf to witness several things.  Even for a formula in the fragment
`CodedFragment.frag0`, a completion and flags that satisfy the translation need not come from any feature valuation of
that same completion (`no_fixed_graph_decoder`).
-/

namespace Cascade.Form.LeafClaim.FlagTranslation
open _root_.Form _root_.Form.Pres
def SomeSup (P : Pres) (G : Comp) (w : LVal) (a x : Nat) : Prop :=
  ∃ ℓ ∈ G.leaves, P.den G x ℓ ∧ w a ℓ = true
def CoSup (P : Pres) (G : Comp) (w : LVal) (a b x : Nat) : Prop :=
  ∃ ℓ ∈ G.leaves, P.den G x ℓ ∧ w a ℓ = true ∧ w b ℓ = true
/-- One leaf of `r` receives a direct connection from `s` and carries every feature of `as`. -/
def SameSiteL (P : Pres) (G : Comp) (w : LVal) (as : List Nat) (s r : Nat) : Prop :=
  ∃ f ∈ G.E, P.den G s f.1 ∧ P.den G r f.2 ∧ ∀ a ∈ as, w a f.2 = true
/-- Shared-portion formulas: `some a x` says that a leaf of `x` has the feature `a`, `same as s r` that one leaf of `r`
receives a connection from `s` and has all features of `as`, `co a b x` that one leaf of `x` has both `a` and `b`. -/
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

/-- Truth of a formula in one completion with a feature valuation. -/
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

/-- The formula names only declared referents of `P`. -/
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

/-- The number of co-witness atoms of a formula, with multiplicity. -/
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
/-! ## The formulas in the language of portions -/

section
open PortionFormulas
variable {P : Pres} {G : Comp} {w : LVal}

/-- A shared-portion formula as a claim of the portion language; `same` becomes an incidence atom. -/
def toQF : SF → QF
  | .tt => .tt
  | .ff => .ff
  | .route S T n => .route S T n
  | .ex x => .ex x
  | .some a x => .exs x (.feat a)
  | .co a b x => .exs x (.and (.feat a) (.feat b))
  | .same as s r => .exs r (.and (.inFrom s) (as.foldr (fun a t => .and (.feat a) t) .tt))
  | .not p => .not (toQF p)
  | .and p q => .and (toQF p) (toQF q)
  | .or p q => .or (toQF p) (toQF q)

theorem feats_holds (as : List ℕ) (l : ℕ) :
    (as.foldr (fun a t => LF.and (.feat a) t) .tt).holds P G w l ↔ ∀ a ∈ as, w a l = true := by
  induction as with
  | nil => simp [LF.holds]
  | cons a as ih => simp [LF.holds, ih]

theorem feats_names (as : List ℕ) : (as.foldr (fun a t => LF.and (.feat a) t) .tt).names = [] := by
  induction as with
  | nil => rfl
  | cons a as ih => simpa [LF.names] using ih

theorem toQF_holds (hE : ∀ e ∈ G.E, e.2 ∈ G.leaves) : ∀ χ : SF, (toQF χ).holds P G w ↔ χ.holds P G w
  | .tt | .ff | .route _ _ _ | .ex _ | .some _ _ | .co _ _ _ => Iff.rfl
  | .same as s r => by
    simp only [toQF, QF.holds, LF.holds, feats_holds, SF.holds, SameSiteL]
    constructor
    · rintro ⟨_, _, hr, ⟨f, hf, hs, rfl⟩, h⟩; exact ⟨f, hf, hs, hr, h⟩
    · rintro ⟨f, hf, hs, hr, h⟩; exact ⟨_, hE f hf, hr, ⟨f, hf, hs, rfl⟩, h⟩
  | .not p => not_congr (toQF_holds hE p)
  | .and p q => and_congr (toQF_holds hE p) (toQF_holds hE q)
  | .or p q => or_congr (toQF_holds hE p) (toQF_holds hE q)

theorem toQF_names : ∀ χ : SF, ∀ x ∈ (toQF χ).names, x ∈ χ.names
  | .same as s r, x, h => by simpa [toQF, QF.names, LF.names, feats_names, SF.names, or_comm] using h
  | .tt, _, h | .ff, _, h | .route _ _ _, _, h | .ex _, _, h | .some _ _, _, h | .co _ _ _, _, h => h
  | .not p, x, h => toQF_names p x h
  | .and p q, x, h | .or p q, x, h => by
    simp only [toQF, QF.names, SF.names, List.mem_append] at h ⊢
    exact h.imp (toQF_names p x) (toQF_names q x)

end

section
variable (enc : Nat → Nat)

/-- Some holder in `x` has the feature `a`. -/
def supC (Q : Pres) (a x : Nat) : Lf := Lf.disj ((Q.holdersBelow x).map (fun h => .atom (.attr (enc a) h)))

/-- All features of `as` at the point `p`. -/
def attrsAt (as : List Nat) (p : Nat) : Lf := Lf.conj (as.map (fun a => .atom (.attr (enc a) p)))

/-- Same site, compiled: some point below `r` receives a direct connection from `s` and carries every feature of
`as`. -/
def siteLfL (Q : Pres) (as : List Nat) (s r : Nat) : Lf :=
  Lf.disj (((Q.holdersBelow r).filter Q.isPoint).map
    (fun p => .and (.atom (.route [s] [p] 1)) (attrsAt enc as p)))

/-- Co-location, compiled: some existing point below `x` carries both features. -/
def coLf (Q : Pres) (a b x : Nat) : Lf :=
  Lf.disj (((Q.holdersBelow x).filter Q.isPoint).map
    (fun p => .and (.atom (.ex p)) (.and (.atom (.attr (enc a) p)) (.atom (.attr (enc b) p)))))

/-- A holder that carries a feature of `fs` exists. -/
def coupleC (Q : Pres) (fs : List Nat) : Lf :=
  Lf.conj (Q.holders.flatMap (fun h => fs.map (fun a => Lf.imp (.atom (.attr (enc a) h)) (.atom (.ex h)))))
end
namespace CodedFragment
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

/-- The source of each same-site atom is a point, and no open holder below the target of a same-site or co-location
atom has a declared part. -/
def frag0 (P : Pres) (φ : SF) : Bool :=
  φ.sames.all (fun t => P.isPoint t.2.1 && (opensBelow P t.2.2).all (fun h => !P.hasChild h)) &&
  φ.cos.all (fun t => (opensBelow P t.2.2).all (fun h => !P.hasChild h))
end CodedFragment
open CodedFragment

def source : SF := .and (.some 0 2) (.and (.some 1 2) (.not (.co 0 1 2)))
def inventory : SF := .and source .tt
def compiled : Lf :=
  .and (cF0 P inventory (.and source .tt)) (.and (axioms0 P inventory) (coupleC id P inventory.feats))

/-- Truth of an atom, computed; atoms other than routes, existence and attributes are read as false. -/
def atomB (P : Pres) (G : Comp) (f : ℕ → ℕ → Bool) : Atom → Bool
  | .attr a x => f a x
  | a => P.sAtomB G a

theorem holds_iff_atomB {P : Pres} {G : Comp} (hG : P.Completes G) {f : ℕ → ℕ → Bool} (φ : Lf) :
    φ.holds P G { val0 with attr := f } ↔ φ.eval (atomB P G f) = true := by
  rw [Lf.holds_iff_eval, Lf.eval_congr φ fun a _ => Bool.eq_iff_iff.2 (truth_iff.trans ?_)]
  cases a with
  | ex x => exact (P.sAtomB_iff hG (.ex x)).symm
  | route S T l => exact (P.sAtomB_iff hG (.route S T l)).symm
  | attr a x => exact Iff.rfl
  | _ => simp [AHolds, atomB, sAtomB, val0]

theorem no_fixed_graph_decoder :
    P.wellDeclared = true ∧ SF.oldB P inventory = true ∧ frag0 P inventory = true ∧
    P.Completes Gr ∧
    compiled.holds P Gr { val0 with attr := fun a x => x == 2 && a < 2 } ∧ ¬ ∃ w, source.holds P Gr w := by
  refine ⟨by decide, by decide, by decide, Gr_completes,
    (holds_iff_atomB Gr_completes _).2 (by decide), ?_⟩
  · rintro ⟨w, ⟨l, hl, hd, ha⟩, ⟨k, hk, _, hb⟩, noBoth⟩
    have el : l = 100 := by simpa [Gr] using hl
    have ek : k = 100 := by simpa [Gr] using hk
    subst l
    subst k
    exact noBoth ⟨100, by simp [Gr], hd, ha, hb⟩

end Cascade.Form.LeafClaim.FlagTranslation
