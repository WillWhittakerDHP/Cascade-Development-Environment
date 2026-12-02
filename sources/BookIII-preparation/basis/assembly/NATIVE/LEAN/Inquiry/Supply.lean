import Inquiry.Locality

/-!
# Inquiry.Supply — what a question still needs before it can be interpreted

A question is *syntax* (it parses) before it is *interpretable* on an input.  The core scope
check `fmlOK` answers yes/no.  `needs` returns **what is missing**, read off the question and
the input's declared vocabulary alone — no global list of mandatory domains:

* `desc d`  — the question mentions a description the input does not declare;
* `blob X`  — the question mentions a blob outside the supplied organization;
* `law i k` — the question uses predicate/law slot `i` with `k` arguments, and no law of that
  arity is supplied at that slot (a *supplied meaning*, e.g. "leak at location");
* `unbound k` — a variable not bound by a quantifier: a defect of the question, not a supply.

`needs_nil_iff` : no needs ⇔ the core scope check passes.  `needs` is compositional: the needs
of a compound are the concatenation of the parts' needs (by definition; e.g. `needs_and`).
A missing supply is therefore **a different situation** from `underdetermined` (meaning
supplied, interpretations disagree), from `noAdmissible`, and from `exhausted` (budget).
-/

namespace Inquiry
open Cascade

inductive Need where
  | desc (d : Nat)
  | blob (X : Nat)
  | law (i arity : Nat)
  | unbound (k : Nat)
  deriving DecidableEq, Repr, Inhabited

def needsT (I : Input) (dep : Nat) : Tm → List Need
  | .d i => if i < I.nDesc then [] else [.desc i]
  | .v k => if k < dep then [] else [.unbound k]

def lawNeed (I : Input) (nL i : Nat) (args : List Tm) : List Need :=
  if i < nL then
    (match I.laws[i]? with
     | some lw => if args.length == lw.arity then [] else [.law i args.length]
     | none => [.law i args.length])
  else [.law i args.length]

def blobNeed (I : Input) (X : Nat) : List Need := if X < I.org.n then [] else [.blob X]

def needs (I : Input) (nL : Nat) : Nat → Fml → List Need
  | _, .tt => []
  | _, .ff => []
  | dep, .not p => needs I nL dep p
  | dep, .and p q => needs I nL dep p ++ needs I nL dep q
  | dep, .or p q => needs I nL dep p ++ needs I nL dep q
  | dep, .denotes t => needsT I dep t
  | _, .exists_ _ => []
  | dep, .refIs t _ => needsT I dep t
  | dep, .coref t u => needsT I dep t ++ needsT I dep u
  | dep, .attrIs _ t _ => needsT I dep t
  | dep, .constituent X t => blobNeed I X ++ needsT I dep t
  | dep, .member X t => blobNeed I X ++ needsT I dep t
  | dep, .inComponent X _ t => blobNeed I X ++ needsT I dep t
  | dep, .reaches t Y _ => blobNeed I Y ++ needsT I dep t
  | dep, .law i args => args.flatMap (needsT I dep) ++ lawNeed I nL i args
  | dep, .allQ κ p => needs I nL (dep + 1) κ ++ needs I nL (dep + 1) p
  | dep, .someQ κ p => needs I nL (dep + 1) κ ++ needs I nL (dep + 1) p

theorem needsT_nil_iff (I : Input) (dep : Nat) (t : Tm) : needsT I dep t = [] ↔ I.tmOK dep t = true := by
  cases t <;> simp [needsT, Input.tmOK]

theorem blobNeed_nil_iff (I : Input) (X : Nat) : blobNeed I X = [] ↔ decide (X < I.org.n) = true := by
  simp only [blobNeed, decide_eq_true_eq]; split <;> simp_all

theorem lawNeed_nil_iff (I : Input) (nL i : Nat) (args : List Tm) :
    lawNeed I nL i args = [] ↔
      (decide (i < nL) && (match I.laws[i]? with
        | some lw => args.length == lw.arity | none => false)) = true := by
  unfold lawNeed
  by_cases hi : i < nL
  · simp only [hi, if_true, decide_true, Bool.true_and]
    cases I.laws[i]? with
    | none => simp
    | some lw => simp only; split <;> simp_all
  · simp [hi]

/-- **No needs ⇔ the core scope check passes.** -/
theorem needs_nil_iff (I : Input) (nL : Nat) :
    ∀ (dep : Nat) (φ : Fml), needs I nL dep φ = [] ↔ I.fmlOK nL dep φ = true
  | _, .tt => by simp [needs, Input.fmlOK]
  | _, .ff => by simp [needs, Input.fmlOK]
  | dep, .not p => by simp only [needs, Input.fmlOK]; exact needs_nil_iff I nL dep p
  | dep, .and p q => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      needs_nil_iff I nL dep p, needs_nil_iff I nL dep q]
  | dep, .or p q => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      needs_nil_iff I nL dep p, needs_nil_iff I nL dep q]
  | dep, .denotes t => by simp only [needs, Input.fmlOK]; exact needsT_nil_iff I dep t
  | _, .exists_ _ => by simp [needs, Input.fmlOK]
  | dep, .refIs t _ => by simp only [needs, Input.fmlOK]; exact needsT_nil_iff I dep t
  | dep, .coref t u => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      needsT_nil_iff I dep t, needsT_nil_iff I dep u]
  | dep, .attrIs _ t _ => by simp only [needs, Input.fmlOK]; exact needsT_nil_iff I dep t
  | dep, .constituent X t => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      blobNeed_nil_iff, needsT_nil_iff]
  | dep, .member X t => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      blobNeed_nil_iff, needsT_nil_iff]
  | dep, .inComponent X _ t => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      blobNeed_nil_iff, needsT_nil_iff]
  | dep, .reaches t Y _ => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      blobNeed_nil_iff, needsT_nil_iff]
  | dep, .law i args => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
      needsT_nil_iff, lawNeed_nil_iff, Bool.and_eq_true, List.all_eq_true]
    tauto
  | dep, .allQ κ p => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      needs_nil_iff I nL (dep + 1) κ, needs_nil_iff I nL (dep + 1) p]
  | dep, .someQ κ p => by
    simp only [needs, Input.fmlOK, List.append_eq_nil_iff, Bool.and_eq_true,
      needs_nil_iff I nL (dep + 1) κ, needs_nil_iff I nL (dep + 1) p]

/-- Needs of a polar question. -/
def questionNeeds (I : Input) (q : Question) : List Need :=
  needs I I.laws.length 0 q.presup ++ needs I I.laws.length 0 q.body

theorem questionNeeds_nil_iff (I : Input) (q : Question) :
    questionNeeds I q = [] ↔ I.checkQ q = true := by
  simp only [questionNeeds, List.append_eq_nil_iff, needs_nil_iff, Input.checkQ, Bool.and_eq_true]

/-- Compositionality: requests compose by concatenation. -/
theorem needs_and (I : Input) (nL dep : Nat) (p q : Fml) :
    needs I nL dep (.and p q) = needs I nL dep p ++ needs I nL dep q := rfl

/-- A question with a non-empty need list is never answered by the reference evaluator `Reference.run` (it is
reported `unsupported`), whatever the input's reports, constraints or candidates: a need is about
*meaning*, not evidence. -/
theorem needs_blocks_run (I : Input) (q : Question) (b : Option Nat)
    (h : questionNeeds I q ≠ []) : ∃ r, Reference.run I (.polar q) b = .unsupported r := by
  apply Reference.run_outOfScope
  cases e : I.checkQ q
  · rfl
  · exact absurd ((questionNeeds_nil_iff I q).mpr e) h

/-- On a well-formed input, a question with a non-empty need list is refused **as out of scope**:
missing meaning is never reported as malformation or as an unsupported kind of question. -/
theorem needs_outOfScope (I : Input) (q : Question) (b : Option Nat) (hwf : I.checkWF = true)
    (h : questionNeeds I q ≠ []) : ∃ s, Reference.run I (.polar q) b = .unsupported (.outOfScope s) := by
  apply Reference.run_outOfScope_reason I q b hwf
  cases e : I.checkQ q
  · rfl
  · exact absurd ((questionNeeds_nil_iff I q).mpr e) h

end Inquiry
