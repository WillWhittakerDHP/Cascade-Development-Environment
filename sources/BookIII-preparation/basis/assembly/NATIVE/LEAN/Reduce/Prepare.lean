import Reduce.Plan
import Cascade.Core

/-!
# Reduce.Prepare — question-guided input reduction, its fidelity, and the sufficiency checks

## The reduction (one link slot occurrence `slot n [t, u]`)

From the supplied link `link edges ℓ dm`, the input `I` (its organization, candidate referents and
admitted premises) and the two argument terms, `reduceView` **constructs** a `View`:

1. `es₀ := dm.edgesOf I.org edges` — the edges the descent rule admits (as in `Prep.LinkSem`);
2. `es₁ := ctxEdges (known I) es₀` — gates settled by admitted premises: settled-false edges
   deleted, settled-true edges ungated, the rest unchanged (`Reduce.Context`);
3. `S := region I dm t`, `T := region I dm u` — the blobs the descent rule allows that hold some
   **candidate** referent of a literal argument (all allowed blobs for a bound variable);
4. `es₂ := cone n es₁ S T ℓ` — the edges on some conservative `S → T` walk (`Reduce.Walk`).

**Reduction fidelity** (`reduceView_fidelity`): in every *admissible* interpretation, the
supplied link relation (`Prep.LinkSem`, its declared meaning) holds of the arguments
iff the view's meaning (`ViewSem`) does.  The hypotheses are exactly the admitted premises
(admissibility) and the organization check (`acyclicCheck`, part of `checkWF`).  Nothing is
assumed about the answer; the checker is the construction itself, proved once.

## The procedure

`prepareR S I r B` is `Prep.prepare` with two changes: link slots are compiled from the reduced
view by the plan `choosePlan` selects; and **before any formula is built** the certified size
`C` of the whole question is computed from the views (`rBound`).  If `C > B` the result is
`notCertified C B` — "not certified by this method under this allowance", never an answer.

`assessR S I r B₁ B₂` adds a second bound, from the core: after preparation it computes
`Reference.boundPolar I q` (the proved bound on the frontier program's operation counter, computed without
states but **after full grounding and ordering**, whose work it does not bound) and solves only if
it is `≤ B₂`.  `B₁` bounds the formula size of the question before grounding; `B₂` bounds the
frontier program's counter.  Neither bounds the reduction, the size computation, validation
(`checkWF`), grounding or ordering.  The view of each slot is computed twice (once for the bound,
once for the construction).

Theorems: `prepareR_size` (ready ⇒ size ≤ C ≤ B), `prepareR_fidelity` (ready ⇒ the prepared
question's semantic answer is the request's, under the same admitted premises),
`prepareR_then_run`, and `assessR_sound` (answered ⇒ correct verdict ∧ counter ≤ bound ≤ B₂).
-/

namespace Reduce
open Cascade Prep Inquiry Cascade.FinHigraph

/-! ## Candidate endpoint regions -/

/-- Blobs the descent rule allows as endpoints. -/
def ends (O : Org) (dm : Descent) : List (Fin O.n) := (List.finRange O.n).filter (dm.allows O)

/-- **Candidate region of a slot argument**: allowed blobs holding some candidate referent of a
literal description; every allowed blob for a bound variable (its referent is not known before
evaluation). -/
def region (I : Input) (dm : Descent) : Tm → List (Fin I.org.n)
  | .d i =>
    let bs := I.bearers i
    (ends I.org dm).filter (fun a => (I.org.constSet a).any (fun b => bs.contains b))
  | .v _ => ends I.org dm

theorem mem_region_of {I : Input} {W : World} (hW : Admissible I W) (hc : I.org.H.acyclicCheck = true)
    (dm : Descent) (t : Tm) (env : List Nat) {b : Nat} {a : Fin I.org.n}
    (hb : W.ref (t.eval env) = some b) (ha : dm.Allows I.org a)
    (hcb : ConstituentOf I.org.H I.org.μ a b) : a ∈ region I dm t := by
  have hend : a ∈ ends I.org dm := by
    simp only [ends, List.mem_filter, List.mem_finRange, true_and]
    exact (Descent.allows_iff I.org dm a).mpr ha
  cases t with
  | v k => exact hend
  | d i =>
    simp only [region, List.mem_filter]
    refine ⟨hend, ?_⟩
    simp only [List.any_eq_true, List.contains_iff_mem]
    refine ⟨b, (Org.mem_constSet I.org hc a b).mpr hcb, ?_⟩
    have hd := hW.dom i
    simp only [Tm.eval] at hb
    rw [hb] at hd
    simp only [Input.bearers, List.mem_filterMap, id_eq]
    exact ⟨some b, hd, rfl⟩

theorem allows_of_mem_region {I : Input} {dm : Descent} {t : Tm} {a : Fin I.org.n}
    (h : a ∈ region I dm t) : dm.Allows I.org a := by
  have : a ∈ ends I.org dm := by
    cases t with
    | v k => exact h
    | d i => exact (List.mem_filter.mp h).1
  simp only [ends, List.mem_filter, List.mem_finRange, true_and] at this
  exact (Descent.allows_iff I.org dm a).mp this

/-! ## The reduced view of one link occurrence, and its fidelity -/

/-- **The constructed reduced representation** of `link edges ℓ dm` applied to `t, u`. -/
def reduceView (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm) :
    View I.org :=
  let es1 := ctxEdges (known I) (dm.edgesOf I.org edges)
  let S := region I dm t
  let T := region I dm u
  ⟨cone I.org.n es1 S T ℓ, ℓ, S, T⟩

/-- **Reduction fidelity.**  Under the admitted premises (every admissible interpretation) and
the organization check, the declared meaning of the supplied link (`Prep.LinkSem`) equals the
meaning of the constructed view. -/
theorem reduceView_fidelity {I : Input} {W : World} (hW : Admissible I W)
    (hc : I.org.H.acyclicCheck = true) (edges : List GEdge) (ℓ : Nat) (dm : Descent)
    (t u : Tm) (env : List Nat) :
    LinkSem edges ℓ dm I W (t.eval env) (u.eval env) ↔
      ViewSem I.org (reduceView I edges ℓ dm t u) W (t.eval env) (u.eval env) := by
  have hK := known_sound hW
  unfold LinkSem ViewSem reduceView
  simp only
  constructor
  · rintro ⟨b, c, hb, hc', a, z, haA, hzA, hcb, hcc, k, hk1, hk2, hw⟩
    have ha := mem_region_of hW hc dm t env hb haA hcb
    have hz := mem_region_of hW hc dm u env hc' hzA hcc
    refine ⟨b, c, hb, hc', a, ha, z, hz, hcb, hcc, k, hk1, hk2, ?_⟩
    exact (gwalk_cone_iff ha hz hk2).mpr ((gwalk_ctx_iff hK).mpr hw)
  · rintro ⟨b, c, hb, hc', a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩
    refine ⟨b, c, hb, hc', a, z, allows_of_mem_region ha, allows_of_mem_region hz, hcb, hcc,
      k, hk1, hk2, ?_⟩
    exact (gwalk_ctx_iff hK).mp ((gwalk_cone_iff ha hz hk2).mp hw)

/-- The constructed formula for one reduced link occurrence (plan chosen by certified size). -/
def linkR (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm) : Fml :=
  let V := reduceView I edges ℓ dm t u
  planFml I.org V t u (choosePlan I.org V)

/-- Its certified size, computed from the view (no formula built). -/
def linkRBound (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm) : Nat :=
  let V := reduceView I edges ℓ dm t u
  planBound I.org V (choosePlan I.org V)

theorem linkR_size (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm) :
    (linkR I edges ℓ dm t u).size ≤ linkRBound I edges ℓ dm t u :=
  planFml_size_le _ _ _ _ _

theorem linkR_correct {I : Input} {W : World} (hW : Admissible I W)
    (hc : I.org.H.acyclicCheck = true) (L : List Law) (env : List Nat) (edges : List GEdge)
    (ℓ : Nat) (dm : Descent) (t u : Tm) :
    fsem I W L env (linkR I edges ℓ dm t u) ↔ LinkSem edges ℓ dm I W (t.eval env) (u.eval env) := by
  unfold linkR
  simp only
  rw [planFml_correct I _ _ (choosePlan_ok _ _), ← reduceView_fidelity hW hc]

/-! ## The request level -/

/-- Compile function of a catalogue with reduced links. -/
def cOfR (S : Catalogue) (I : Input) (n : Nat) (args : List Tm) : Fml :=
  match lookup S n with
  | some (.link edges ℓ dm) =>
    match args with
    | [t, u] => linkR I edges ℓ dm t u
    | _ => .ff
  | some (.table bs) => (Supply.table bs).compile I args
  | none => .ff

/-- Certified size of `cOfR`, computed without building any formula. -/
def cBoundR (S : Catalogue) (I : Input) (n : Nat) (args : List Tm) : Nat :=
  match lookup S n with
  | some (.link edges ℓ dm) =>
    match args with
    | [t, u] => linkRBound I edges ℓ dm t u
    | _ => 1
  | some (.table bs) => 2 * bs.length + 1
  | none => 1

theorem cOfR_size (S : Catalogue) (I : Input) (n : Nat) (args : List Tm) :
    (cOfR S I n args).size ≤ cBoundR S I n args := by
  unfold cOfR cBoundR
  split
  · split
    · exact linkR_size _ _ _ _ _ _
    · simp [Fml.size]
  · match args with
    | [] => simp [Supply.compile, Fml.size]
    | [t] => exact table_size I _ t
    | _ :: _ :: _ => simp [Supply.compile, Fml.size]
  · simp [Fml.size]

/-- Structural size bound of an elaborated request from per-slot bounds. -/
def rBound (cb : Nat → List Tm → Nat) : RFml → Nat
  | .base φ => φ.size
  | .slot n args => cb n args
  | .not p => rBound cb p + 1
  | .and p q => rBound cb p + rBound cb q + 1
  | .or p q => rBound cb p + rBound cb q + 1
  | .allQ κ p => rBound cb κ + rBound cb p + 1
  | .someQ κ p => rBound cb κ + rBound cb p + 1

theorem elabR_size_le (c : Nat → List Tm → Fml) (cb : Nat → List Tm → Nat)
    (h : ∀ n args, (c n args).size ≤ cb n args) : ∀ r : RFml, (elabR c r).size ≤ rBound cb r
  | .base φ => le_refl _
  | .slot n args => h n args
  | .not p => by simp only [elabR, Fml.size, rBound]; have := elabR_size_le c cb h p; omega
  | .and p q => by
    simp only [elabR, Fml.size, rBound]
    have := elabR_size_le c cb h p; have := elabR_size_le c cb h q; omega
  | .or p q => by
    simp only [elabR, Fml.size, rBound]
    have := elabR_size_le c cb h p; have := elabR_size_le c cb h q; omega
  | .allQ κ p => by
    simp only [elabR, Fml.size, rBound]
    have := elabR_size_le c cb h κ; have := elabR_size_le c cb h p; omega
  | .someQ κ p => by
    simp only [elabR, Fml.size, rBound]
    have := elabR_size_le c cb h κ; have := elabR_size_le c cb h p; omega

/-- The reduced question constructed from a request. -/
def elabQR (S : Catalogue) (I : Input) (r : Request) : Question :=
  ⟨elabR (cOfR S I) r.presup, elabR (cOfR S I) r.body⟩

/-- Its certified size (the sum of presupposition and body sizes), from the views only. -/
def questionBound (S : Catalogue) (I : Input) (r : Request) : Nat :=
  rBound (cBoundR S I) r.presup + rBound (cBoundR S I) r.body

theorem elabQR_size (S : Catalogue) (I : Input) (r : Request) :
    (elabQR S I r).presup.size + (elabQR S I r).body.size ≤ questionBound S I r := by
  have h1 := elabR_size_le (cOfR S I) (cBoundR S I) (cOfR_size S I) r.presup
  have h2 := elabR_size_le (cOfR S I) (cBoundR S I) (cOfR_size S I) r.body
  simp only [elabQR, questionBound]
  omega

/-- Result of reduced preparation. -/
inductive RResult where
  | ready (q : Question) (bound : Nat)
  | blocked (needs : List PNeed)
  /-- the certified size exceeds the allowance: **not certified by this method**, not an answer. -/
  | notCertified (bound allowance : Nat)
  deriving Repr, Inhabited

/-- **Reduced preparation with a representation allowance `B`.**  The certified size is
computed before the question is built; when it exceeds `B` no formula is constructed (the views
and the certificate are, and `checkWF` and `allNeeds` run). -/
def prepareR (S : Catalogue) (I : Input) (r : Request) (B : Nat) : RResult :=
  if I.checkWF = true then
    if allNeeds S I r = [] then
      let C := questionBound S I r
      if C ≤ B then
        let q := elabQR S I r
        if I.checkQ q = true then .ready q C
        else .blocked ((questionNeeds I q).dedup.map PNeed.syn)
      else .notCertified C B
    else .blocked (allNeeds S I r)
  else .blocked [.inputMalformed]

theorem prepareR_ready_iff (S : Catalogue) (I : Input) (r : Request) (B : Nat) (q : Question)
    (C : Nat) :
    prepareR S I r B = .ready q C ↔
      I.checkWF = true ∧ allNeeds S I r = [] ∧ questionBound S I r ≤ B ∧
        I.checkQ (elabQR S I r) = true ∧ q = elabQR S I r ∧ C = questionBound S I r := by
  unfold prepareR
  by_cases hwf : I.checkWF = true
  · rw [if_pos hwf]
    by_cases hn : allNeeds S I r = []
    · rw [if_pos hn]
      simp only
      by_cases hb : questionBound S I r ≤ B
      · rw [if_pos hb]
        by_cases hq : I.checkQ (elabQR S I r) = true
        · rw [if_pos hq]
          constructor
          · intro h; cases h; exact ⟨hwf, hn, hb, hq, rfl, rfl⟩
          · rintro ⟨_, _, _, _, rfl, rfl⟩; rfl
        · rw [if_neg hq]
          constructor
          · intro h; cases h
          · rintro ⟨_, _, _, h, _⟩; exact absurd h hq
      · rw [if_neg hb]
        constructor
        · intro h; cases h
        · rintro ⟨_, _, h, _⟩; exact absurd h hb
    · rw [if_neg hn]
      constructor
      · intro h; cases h
      · rintro ⟨_, h, _⟩; exact absurd h hn
  · rw [if_neg hwf]
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; exact absurd h hwf

/-- **Representation sufficiency**: a ready question's size is at most its certified bound,
which is at most the allowance. -/
theorem prepareR_size {S : Catalogue} {I : Input} {r : Request} {B : Nat} {q : Question} {C : Nat}
    (h : prepareR S I r B = .ready q C) : q.presup.size + q.body.size ≤ C ∧ C ≤ B := by
  obtain ⟨_, _, hb, _, rfl, rfl⟩ := (prepareR_ready_iff S I r B q C).mp h
  exact ⟨elabQR_size S I r, hb⟩

/-- With no slot need, every slot occurring in the request has a supply. -/
theorem slots_supplied (S : Catalogue) (I : Input) :
    ∀ (r : RFml), rNeeds S I r = [] → ∀ p ∈ r.slots, ∃ s, lookup S p.1 = some s := by
  intro r
  induction r with
  | base φ => intro _ p hp; simp [RFml.slots] at hp
  | slot n args =>
    intro h p hp
    simp only [RFml.slots, List.mem_singleton] at hp
    subst hp
    cases hl : lookup S n with
    | none => simp [rNeeds, slotNeed, hl] at h
    | some s => exact ⟨s, rfl⟩
  | not p ih => intro h; exact ih h
  | and p q ihp ihq =>
    intro h s hs
    simp only [rNeeds, List.append_eq_nil_iff] at h
    simp only [RFml.slots, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ihp h.1 s hs
    · exact ihq h.2 s hs
  | or p q ihp ihq =>
    intro h s hs
    simp only [rNeeds, List.append_eq_nil_iff] at h
    simp only [RFml.slots, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ihp h.1 s hs
    · exact ihq h.2 s hs
  | allQ κ p ihp ihq =>
    intro h s hs
    simp only [rNeeds, List.append_eq_nil_iff] at h
    simp only [RFml.slots, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ihp h.1 s hs
    · exact ihq h.2 s hs
  | someQ κ p ihp ihq =>
    intro h s hs
    simp only [rNeeds, List.append_eq_nil_iff] at h
    simp only [RFml.slots, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ihp h.1 s hs
    · exact ihq h.2 s hs

/-- The reduced compile function is exact for every supplied slot **in every admissible
interpretation** (the unreduced `Prep.cOf` is exact in every interpretation; the reduction uses the
admitted premises, so exactness is relative to them — which is what the semantic answer
quantifies over). -/
theorem cOfR_exact {S : Catalogue} {I : Input} {W : World} (hW : Admissible I W)
    (hc : I.org.H.acyclicCheck = true) (L : List Law) (σ : SlotInterp) (hσ : ExtendsAt σ S I)
    (n : Nat) (args : List Tm) (s : Supply) (hs : lookup S n = some s) (env : List Nat) :
    fsem I W L env (cOfR S I n args) ↔ σ n I W (args.map (Tm.eval env)) := by
  rw [hσ n s hs W]
  unfold cOfR
  rw [hs]
  cases s with
  | link edges ℓ dm =>
    simp only
    match args with
    | [t, u] => exact linkR_correct hW hc L env edges ℓ dm t u
    | [] => exact (Supply.compile_correct I W L env (.link edges ℓ dm) [])
    | [a] => exact Supply.compile_correct I W L env (.link edges ℓ dm) [a]
    | a :: b :: c :: rest =>
      exact Supply.compile_correct I W L env (.link edges ℓ dm) (a :: b :: c :: rest)
  | table bs => exact Supply.compile_correct I W L env (.table bs) args

theorem elabR_fidelity_adm {S : Catalogue} {I : Input} {W : World} (hW : Admissible I W)
    (hc : I.org.H.acyclicCheck = true) (L : List Law) (σ : SlotInterp) (hσ : ExtendsAt σ S I)
    (r : RFml) (hr : rNeeds S I r = []) (env : List Nat) :
    fsem I W L env (elabR (cOfR S I) r) ↔ rsem σ I W L env r := by
  refine elabR_correct σ (cOfR S I) I W L r ?_ env
  intro p hp env'
  obtain ⟨s, hs⟩ := slots_supplied S I r hr p hp
  exact cOfR_exact hW hc L σ hσ p.1 p.2 s hs env'

/-- **Fidelity of reduced preparation, per admissible interpretation.** -/
theorem prepareR_fidelity_answer {S : Catalogue} {I : Input} {r : Request} {B : Nat}
    {q : Question} {C : Nat} (h : prepareR S I r B = .ready q C) (σ : SlotInterp)
    (hσ : ExtendsAt σ S I) {W : World} (hW : Admissible I W) :
    answerOf I q W = rAnswerOf σ I r W := by
  obtain ⟨hwf, hn, _, _, rfl, _⟩ := (prepareR_ready_iff S I r B q C).mp h
  have hc := checkWF_acyclic hwf
  have hn' : rNeeds S I r.presup = [] ∧ rNeeds S I r.body = [] := by
    have := (List.append_eq_nil_iff.mp hn).1
    exact List.append_eq_nil_iff.mp this
  have e1 := elabR_fidelity_adm hW hc I.laws σ hσ r.presup hn'.1 []
  have e2 := elabR_fidelity_adm hW hc I.laws σ hσ r.body hn'.2 []
  unfold answerOf rAnswerOf elabQR
  by_cases a : rsem σ I W I.laws [] r.presup <;> by_cases b : rsem σ I W I.laws [] r.body <;>
    simp [a, b, e1, e2]

open Classical in
/-- **Fidelity of reduced preparation.**  Same admitted premises, same interpreted request:
the reduced question's semantic answer is the request's semantic answer under the supply. -/
theorem prepareR_fidelity {S : Catalogue} {I : Input} {r : Request} {B : Nat} {q : Question}
    {C : Nat} (h : prepareR S I r B = .ready q C) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    semanticAnswer I q = rSemanticAnswer σ I r := by
  have key : ∀ a, PossibleAns I q a ↔ RPossible σ I r a := fun a =>
    ⟨fun ⟨W, hW, e⟩ => ⟨W, hW, (prepareR_fidelity_answer h σ hσ hW) ▸ e⟩,
     fun ⟨W, hW, e⟩ => ⟨W, hW, (prepareR_fidelity_answer h σ hσ hW).symm ▸ e⟩⟩
  unfold semanticAnswer possSem rSemanticAnswer
  rw [decide_eq_decide.mpr (key .yes), decide_eq_decide.mpr (key .no),
    decide_eq_decide.mpr (key .inapplicable)]

/-- The reduced question is well formed for the evaluator. -/
theorem prepareR_ready_checks {S : Catalogue} {I : Input} {r : Request} {B : Nat} {q : Question}
    {C : Nat} (h : prepareR S I r B = .ready q C) : I.checkWF = true ∧ I.checkQ q = true := by
  obtain ⟨h1, _, _, h4, rfl, _⟩ := (prepareR_ready_iff S I r B q C).mp h
  exact ⟨h1, h4⟩

/-- **Reduce, then assess** with the public evaluator `Cascade.Reference.run`. -/
theorem prepareR_then_run {S : Catalogue} {I : Input} {r : Request} {B : Nat} {q : Question}
    {C : Nat} (h : prepareR S I r B = .ready q C) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Reference.run I (.polar q) none = .verdict (rSemanticAnswer σ I r) := by
  obtain ⟨hwf, hq⟩ := prepareR_ready_checks h
  rw [Reference.run_eq_semanticAnswer I q hwf hq, prepareR_fidelity h σ hσ]

/-- The same answer as unreduced preparation (`Prep.prepare`), whenever both are ready. -/
theorem prepareR_agrees_prepare {S : Catalogue} {I : Input} {r : Request} {B : Nat}
    {q q' : Question} {C : Nat} (h : prepareR S I r B = .ready q C)
    (h' : prepare S I r = .ready q') :
    Reference.run I (.polar q) none = Reference.run I (.polar q') none := by
  obtain ⟨σ, hσ⟩ := exists_extends S
  rw [prepareR_then_run h σ (hσ.at I), prepare_then_run h' σ (hσ.at I)]

/-! ## Second sufficiency check: the frontier program's proved operation bound -/

inductive AResult where
  /-- solved: outcome, the certified representation size, the certified frontier bound and the
  counter actually reported. -/
  | answered (q : Question) (o : Outcome) (repBound solveBound ops : Nat)
  | blocked (needs : List PNeed)
  | repNotCertified (bound allowance : Nat)
  /-- the question was built (within its allowance), but the frontier bound exceeds `B₂`: not
  solved, not answered. -/
  | solveNotCertified (repBound solveBound allowance : Nat)
  deriving Inhabited

/-- **Reduce, certify, then solve.** -/
def assessR (S : Catalogue) (I : Input) (r : Request) (B₁ B₂ : Nat) : AResult :=
  match prepareR S I r B₁ with
  | .ready q C =>
    let bp := Reference.boundPolar I q
    if bp ≤ B₂ then
      let res := Reference.runStats I (.polar q) none
      .answered q res.1 C bp res.2.ops
    else .solveNotCertified C bp B₂
  | .blocked ns => .blocked ns
  | .notCertified C B => .repNotCertified C B

/-- **Soundness of the certified pipeline.**  An answered result is the request's semantic
verdict under the supply, the representation is within its certified size and allowance, and the
frontier program's reported counter is within its certified bound and allowance. -/
theorem assessR_sound {S : Catalogue} {I : Input} {r : Request} {B₁ B₂ : Nat} {q : Question}
    {o : Outcome} {C bp ops : Nat} (h : assessR S I r B₁ B₂ = .answered q o C bp ops) :
    (∀ σ, ExtendsAt σ S I → o = .verdict (rSemanticAnswer σ I r)) ∧
      q.presup.size + q.body.size ≤ C ∧ C ≤ B₁ ∧ ops ≤ bp ∧ bp ≤ B₂ := by
  unfold assessR at h
  cases hp : prepareR S I r B₁ with
  | ready q' C' =>
    rw [hp] at h
    simp only at h
    by_cases hb : Reference.boundPolar I q' ≤ B₂
    · rw [if_pos hb] at h
      simp only [AResult.answered.injEq] at h
      obtain ⟨hq', ho, hC, hbp, hops⟩ := h
      subst hq' ho hC hbp hops
      obtain ⟨hs1, hs2⟩ := prepareR_size hp
      obtain ⟨hwf, hqc⟩ := prepareR_ready_checks hp
      have hrun := Reference.run_eq_semanticAnswer _ _ hwf hqc
      refine ⟨fun σ hσ => ?_, hs1, hs2, Reference.runStats_ops_le _ _ none _ hwf hqc hrun, hb⟩
      exact hrun.trans (congrArg Outcome.verdict (prepareR_fidelity hp σ hσ))
    · rw [if_neg hb] at h; cases h
  | blocked ns => rw [hp] at h; cases h
  | notCertified C0 B0 => rw [hp] at h; cases h

end Reduce

namespace Reduce
open Cascade Prep

/-! ## The unreduced construction, measured in the same units -/

/-- The view the unreduced construction `Prep.linkFml` effectively uses: every admitted edge,
every allowed blob as source and as target. -/
def unreducedView (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) : View I.org :=
  ⟨dm.edgesOf I.org edges, ℓ, ends I.org dm, ends I.org dm⟩

/-- For a gated link, the unreduced construction `Prep.linkFml` **is** the unrolled plan on the
unreduced view. -/
theorem linkFml_gated_eq_unrolled (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm)
    (h : allAlways (dm.edgesOf I.org edges) = false) :
    linkFml I.org edges ℓ dm t u = unrolledFml I.org (unreducedView I edges ℓ dm) t u := by
  have hm : ∀ p ∈ linkPairs I.org (dm.edgesOf I.org edges) ℓ dm,
      linkTest I.org (dm.edgesOf I.org edges) ℓ t u p =
        unrolledTest I.org (unreducedView I edges ℓ dm) t u p := fun p _ => by
    rw [linkTest_dynamic h]; rfl
  unfold linkFml unrolledFml
  rw [List.map_congr_left hm, linkPairs_dynamic h]
  rfl

/-- **The exact size of the unreduced gated construction** (`Prep.linkFml`), computable without
building it. -/
theorem compile_link_gated_size (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm)
    (h : allAlways (dm.edgesOf I.org edges) = false) :
    ((Supply.link edges ℓ dm).compile I [t, u]).size = unrolledSize I.org (unreducedView I edges ℓ dm) := by
  show (linkFml I.org edges ℓ dm t u).size = _
  rw [linkFml_gated_eq_unrolled I edges ℓ dm t u h, unrolledFml_size]

end Reduce
