import Reduce

/-!
# Ops.Select — plan selection by both allowances, with failed attempts reported

`Reduce.assessR` builds the question with the plan `choosePlan` selects by representation size
only, and refuses when the frontier bound `Reference.boundPolar` of *that* question exceeds `B₂` — even
when another proved plan on the same view fits both allowances.

Here a *selector* chooses a plan for every link slot's view; `prepareRS sel` is `prepareR` with
that selector (fidelity is proved for every selector: `prepareRS_then_run`).  `assessSelect` tries the
candidate selectors whose certified representation size fits `B₁`, cheapest representation
first, up to a declared number `K` of groundings, and accepts the first whose frontier bound fits
`B₂`.  Every grounded candidate is recorded with its bound (`Attempt`), so failed candidates are
reported and counted (number of groundings), not hidden.

* `assessSelect_sound` — an answer is the request's semantic verdict; the representation and
  the reported counter are within their certified bounds and allowances.
* `assessSelect_exhausted` — a refusal flagged `exhausted` means every candidate selector whose
  certified size fits `B₁` was grounded and its frontier bound exceeds `B₂`.

Scope.  Grounding and ordering (inside `Reference.boundPolar`) have no work model in this path, so no bound
on their work is proved here.  A complete work bound is proved for the direct path
(`Ops.Certified`).
-/

namespace Ops
open Cascade Prep Reduce Inquiry

/-- A plan selector for every view. -/
abbrev Selector := (O : Org) → View O → Plan

/-- Fall back to the unrolled plan (always applicable) when a selector's plan does not apply. -/
def safeSel (sel : Selector) : Selector := fun O V => if planOK V (sel O V) then sel O V else .unrolled

theorem safeSel_ok (sel : Selector) (O : Org) (V : View O) : planOK V (safeSel sel O V) = true := by
  unfold safeSel; split
  · assumption
  · rfl

def linkRS (sel : Selector) (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm) : Fml :=
  let V := reduceView I edges ℓ dm t u
  planFml I.org V t u (safeSel sel I.org V)

def linkRSBound (sel : Selector) (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm) : Nat :=
  let V := reduceView I edges ℓ dm t u
  planBound I.org V (safeSel sel I.org V)

theorem linkRS_correct (sel : Selector) {I : Input} {W : World} (hW : Admissible I W)
    (hc : I.org.H.acyclicCheck = true) (L : List Law) (env : List Nat) (edges : List GEdge)
    (ℓ : Nat) (dm : Descent) (t u : Tm) :
    fsem I W L env (linkRS sel I edges ℓ dm t u) ↔ LinkSem edges ℓ dm I W (t.eval env) (u.eval env) := by
  unfold linkRS
  simp only
  rw [planFml_correct I _ _ (safeSel_ok _ _ _), ← reduceView_fidelity hW hc]

def cOfRS (sel : Selector) (S : Catalogue) (I : Input) (n : Nat) (args : List Tm) : Fml :=
  match lookup S n with
  | some (.link edges ℓ dm) =>
    match args with
    | [t, u] => linkRS sel I edges ℓ dm t u
    | _ => .ff
  | some (.table bs) => (Supply.table bs).compile I args
  | none => .ff

def cBoundRS (sel : Selector) (S : Catalogue) (I : Input) (n : Nat) (args : List Tm) : Nat :=
  match lookup S n with
  | some (.link edges ℓ dm) =>
    match args with
    | [t, u] => linkRSBound sel I edges ℓ dm t u
    | _ => 1
  | some (.table bs) => 2 * bs.length + 1
  | none => 1

theorem cOfRS_size (sel : Selector) (S : Catalogue) (I : Input) (n : Nat) (args : List Tm) :
    (cOfRS sel S I n args).size ≤ cBoundRS sel S I n args := by
  unfold cOfRS cBoundRS
  split
  · split
    · exact planFml_size_le _ _ _ _ _
    · simp [Fml.size]
  · match args with
    | [] => simp [Supply.compile, Fml.size]
    | [t] => exact table_size I _ t
    | _ :: _ :: _ => simp [Supply.compile, Fml.size]
  · simp [Fml.size]

theorem cOfRS_exact (sel : Selector) {S : Catalogue} {I : Input} {W : World} (hW : Admissible I W)
    (hc : I.org.H.acyclicCheck = true) (L : List Law) (σ : SlotInterp) (hσ : ExtendsAt σ S I)
    (n : Nat) (args : List Tm) (s : Supply) (hs : lookup S n = some s) (env : List Nat) :
    fsem I W L env (cOfRS sel S I n args) ↔ σ n I W (args.map (Tm.eval env)) := by
  rw [hσ n s hs W]
  unfold cOfRS
  rw [hs]
  cases s with
  | link edges ℓ dm =>
    simp only
    match args with
    | [t, u] => exact linkRS_correct sel hW hc L env edges ℓ dm t u
    | [] => exact (Supply.compile_correct I W L env (.link edges ℓ dm) [])
    | [a] => exact Supply.compile_correct I W L env (.link edges ℓ dm) [a]
    | a :: b :: c :: rest =>
      exact Supply.compile_correct I W L env (.link edges ℓ dm) (a :: b :: c :: rest)
  | table bs => exact Supply.compile_correct I W L env (.table bs) args

def elabQRS (sel : Selector) (S : Catalogue) (I : Input) (r : Request) : Question :=
  ⟨elabR (cOfRS sel S I) r.presup, elabR (cOfRS sel S I) r.body⟩

def questionBoundS (sel : Selector) (S : Catalogue) (I : Input) (r : Request) : Nat :=
  rBound (cBoundRS sel S I) r.presup + rBound (cBoundRS sel S I) r.body

/-- `prepareR` with a plan selector. -/
def prepareRS (sel : Selector) (S : Catalogue) (I : Input) (r : Request) (B : Nat) : RResult :=
  if I.checkWF = true then
    if allNeeds S I r = [] then
      let C := questionBoundS sel S I r
      if C ≤ B then
        let q := elabQRS sel S I r
        if I.checkQ q = true then .ready q C
        else .blocked ((questionNeeds I q).dedup.map PNeed.syn)
      else .notCertified C B
    else .blocked (allNeeds S I r)
  else .blocked [.inputMalformed]

theorem prepareRS_ready {sel : Selector} {S : Catalogue} {I : Input} {r : Request} {B : Nat}
    {q : Question} {C : Nat} (h : prepareRS sel S I r B = .ready q C) :
    I.checkWF = true ∧ allNeeds S I r = [] ∧ questionBoundS sel S I r ≤ B ∧
      I.checkQ (elabQRS sel S I r) = true ∧ q = elabQRS sel S I r ∧ C = questionBoundS sel S I r := by
  unfold prepareRS at h
  split at h
  · split at h
    · simp only at h
      split at h
      · split at h
        · cases h; refine ⟨by assumption, by assumption, by assumption, by assumption, rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem prepareRS_size {sel : Selector} {S : Catalogue} {I : Input} {r : Request} {B : Nat}
    {q : Question} {C : Nat} (h : prepareRS sel S I r B = .ready q C) :
    q.presup.size + q.body.size ≤ C ∧ C ≤ B := by
  obtain ⟨_, _, hb, _, rfl, rfl⟩ := prepareRS_ready h
  have h1 := elabR_size_le (cOfRS sel S I) (cBoundRS sel S I) (cOfRS_size sel S I) r.presup
  have h2 := elabR_size_le (cOfRS sel S I) (cBoundRS sel S I) (cOfRS_size sel S I) r.body
  simp only [elabQRS, questionBoundS] at *
  omega

open Classical in
/-- **Fidelity for every selector.** -/
theorem prepareRS_then_run {sel : Selector} {S : Catalogue} {I : Input} {r : Request} {B : Nat}
    {q : Question} {C : Nat} (h : prepareRS sel S I r B = .ready q C) (σ : SlotInterp)
    (hσ : ExtendsAt σ S I) : Reference.run I (.polar q) none = .verdict (rSemanticAnswer σ I r) := by
  obtain ⟨hwf, hn, _, hq, rfl, _⟩ := prepareRS_ready h
  rw [Reference.run_eq_semanticAnswer I _ hwf hq]
  congr 1
  have hc := checkWF_acyclic hwf
  have hn' : rNeeds S I r.presup = [] ∧ rNeeds S I r.body = [] := by
    have := (List.append_eq_nil_iff.mp hn).1
    exact List.append_eq_nil_iff.mp this
  have fid : ∀ (rr : RFml), rNeeds S I rr = [] → ∀ W, Admissible I W →
      (fsem I W I.laws [] (elabR (cOfRS sel S I) rr) ↔ rsem σ I W I.laws [] rr) := by
    intro rr hr W hW
    refine elabR_correct σ (cOfRS sel S I) I W I.laws rr ?_ []
    intro p hp env'
    obtain ⟨s, hs⟩ := slots_supplied S I rr hr p hp
    exact cOfRS_exact sel hW hc I.laws σ hσ p.1 p.2 s hs env'
  have key : ∀ W, Admissible I W → answerOf I (elabQRS sel S I r) W = rAnswerOf σ I r W := by
    intro W hW
    have e1 := fid r.presup hn'.1 W hW
    have e2 := fid r.body hn'.2 W hW
    unfold answerOf rAnswerOf elabQRS
    by_cases a : rsem σ I W I.laws [] r.presup <;> by_cases b : rsem σ I W I.laws [] r.body <;>
      simp [a, b, e1, e2]
  have key' : ∀ a, PossibleAns I (elabQRS sel S I r) a ↔ RPossible σ I r a := fun a =>
    ⟨fun ⟨W, hW, e⟩ => ⟨W, hW, (key W hW) ▸ e⟩, fun ⟨W, hW, e⟩ => ⟨W, hW, (key W hW).symm ▸ e⟩⟩
  unfold semanticAnswer possSem rSemanticAnswer
  rw [decide_eq_decide.mpr (key' .yes), decide_eq_decide.mpr (key' .no),
    decide_eq_decide.mpr (key' .inapplicable)]

/-! ## The candidate selectors and the bounded search -/

/-- The size-minimizing choice `Reduce.choosePlan`, as a selector. -/
def sizeSel : Selector := fun O V => choosePlan O V
def fixedSel (p : Plan) : Selector := fun _ _ => p

/-- The candidate selectors `assessSelect` considers, by name. -/
def candidates : List (String × Selector) :=
  [("size-minimising (inherited choosePlan)", sizeSel), ("frontier", fixedSel .frontier),
   ("unrolled", fixedSel .unrolled), ("valuation", fixedSel .valuation)]

/-- One grounded candidate: its name, certified representation size and frontier bound. -/
structure Attempt where
  name : String
  rep : Nat
  solve : Nat
  deriving Repr

inductive SResult where
  | answered (name : String) (q : Question) (o : Outcome) (repBound solveBound ops : Nat)
  | blocked (needs : List PNeed)
  /-- no candidate's certified representation fits `B₁`. -/
  | repNotCertified (minRep allowance : Nat)
  /-- grounded candidates all exceeded `B₂`; `exhausted` iff every candidate fitting `B₁` was
  grounded (otherwise the declared grounding budget stopped the search). -/
  | solveNotCertified (exhausted : Bool)
  deriving Inhabited

/-- Insertion of a candidate by certified representation size (stable). -/
def insertByRep (c : String × Selector × Nat) : List (String × Selector × Nat) → List (String × Selector × Nat)
  | [] => [c]
  | d :: ds => if c.2.2 ≤ d.2.2 then c :: d :: ds else d :: insertByRep c ds

def sortByRep : List (String × Selector × Nat) → List (String × Selector × Nat)
  | [] => []
  | c :: cs => insertByRep c (sortByRep cs)

theorem mem_insertByRep (c : String × Selector × Nat) :
    ∀ (ds : List (String × Selector × Nat)) (x), x ∈ insertByRep c ds ↔ x = c ∨ x ∈ ds
  | [], x => by simp [insertByRep]
  | d :: ds, x => by
    unfold insertByRep
    split
    · simp
    · simp only [List.mem_cons]; rw [mem_insertByRep c ds x]; tauto

theorem mem_sortByRep : ∀ (cs : List (String × Selector × Nat)) (x), x ∈ sortByRep cs ↔ x ∈ cs
  | [], x => by simp [sortByRep]
  | c :: cs, x => by
    simp only [sortByRep, List.mem_cons]; rw [mem_insertByRep, mem_sortByRep cs x]

theorem length_insertByRep (c : String × Selector × Nat) :
    ∀ ds : List (String × Selector × Nat), (insertByRep c ds).length = ds.length + 1
  | [] => rfl
  | d :: ds => by unfold insertByRep; split <;> simp [length_insertByRep c ds]

theorem length_sortByRep : ∀ cs : List (String × Selector × Nat), (sortByRep cs).length = cs.length
  | [] => rfl
  | c :: cs => by simp [sortByRep, length_insertByRep, length_sortByRep cs]

/-- Try candidates in order, at most `K` groundings. -/
def tryCands (S : Catalogue) (I : Input) (r : Request) (B₁ B₂ : Nat) :
    Nat → List (String × Selector × Nat) → List Attempt → SResult × List Attempt
  | _, [], acc => (.solveNotCertified true, acc.reverse)
  | 0, _ :: _, acc => (.solveNotCertified false, acc.reverse)
  | K + 1, (nm, sel, _) :: rest, acc =>
    match prepareRS sel S I r B₁ with
    | .ready q C =>
      let bp := Reference.boundPolar I q
      if bp ≤ B₂ then
        let res := Reference.runStats I (.polar q) none
        (.answered nm q res.1 C bp res.2.ops, (⟨nm, C, bp⟩ :: acc).reverse)
      else tryCands S I r B₁ B₂ K rest (⟨nm, C, bp⟩ :: acc)
    | .blocked ns => (.blocked ns, acc.reverse)
    | .notCertified _ _ => tryCands S I r B₁ B₂ K rest acc

/-- **Assessment with plan search**: candidates within `B₁`, cheapest representation first, up to
`K` groundings; the first whose frontier bound fits `B₂` is solved. -/
def assessSelect (S : Catalogue) (I : Input) (r : Request) (B₁ B₂ K : Nat) : SResult × List Attempt :=
  let all := candidates.map (fun c => (c.1, c.2, questionBoundS c.2 S I r))
  let fit := sortByRep (all.filter (fun c => decide (c.2.2 ≤ B₁)))
  match fit with
  | [] => (.repNotCertified ((all.map (·.2.2)).foldl min (all.headD ("", sizeSel, 0)).2.2) B₁, [])
  | _ => tryCands S I r B₁ B₂ K fit []

theorem tryCands_sound {S : Catalogue} {I : Input} {r : Request} {B₁ B₂ : Nat} :
    ∀ (K : Nat) (cs : List (String × Selector × Nat)) (acc : List Attempt) {nm q o C bp ops},
      (tryCands S I r B₁ B₂ K cs acc).1 = .answered nm q o C bp ops →
      (∀ σ, ExtendsAt σ S I → o = .verdict (rSemanticAnswer σ I r)) ∧
        q.presup.size + q.body.size ≤ C ∧ C ≤ B₁ ∧ ops ≤ bp ∧ bp ≤ B₂
  | _, [], acc, _, _, _, _, _, _, h => by simp [tryCands] at h
  | 0, _ :: _, acc, _, _, _, _, _, _, h => by simp [tryCands] at h
  | K + 1, (nm', sel, c) :: rest, acc, nm, q, o, C, bp, ops, h => by
    unfold tryCands at h
    split at h
    · rename_i q' C' hp
      simp only at h
      split at h
      · rename_i hb
        simp only [SResult.answered.injEq] at h
        obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hs1, hs2⟩ := prepareRS_size hp
        obtain ⟨hwf, _, _, hqc, hq', _⟩ := prepareRS_ready hp
        rw [← hq'] at hqc
        obtain ⟨σ0, hσ0⟩ := exists_extends S
        have hrun0 := prepareRS_then_run hp σ0 (hσ0.at I)
        exact ⟨fun σ hσ => prepareRS_then_run hp σ hσ, hs1, hs2,
          Reference.runStats_ops_le _ _ none _ hwf hqc hrun0, hb⟩
      · exact tryCands_sound K rest _ h
    · simp at h
    · exact tryCands_sound K rest acc h

/-- **Soundness of the assessment with plan search.** -/
theorem assessSelect_sound {S : Catalogue} {I : Input} {r : Request} {B₁ B₂ K : Nat} {nm q o C bp ops}
    (h : (assessSelect S I r B₁ B₂ K).1 = .answered nm q o C bp ops) :
    (∀ σ, ExtendsAt σ S I → o = .verdict (rSemanticAnswer σ I r)) ∧
      q.presup.size + q.body.size ≤ C ∧ C ≤ B₁ ∧ ops ≤ bp ∧ bp ≤ B₂ := by
  unfold assessSelect at h
  simp only at h
  split at h
  · simp at h
  · exact tryCands_sound K _ [] h

theorem tryCands_exhausted {S : Catalogue} {I : Input} {r : Request} {B₁ B₂ : Nat} :
    ∀ (K : Nat) (cs : List (String × Selector × Nat)) (acc : List Attempt),
      (tryCands S I r B₁ B₂ K cs acc).1 = .solveNotCertified true →
      ∀ c ∈ cs, ∀ q C, prepareRS c.2.1 S I r B₁ = .ready q C → B₂ < Reference.boundPolar I q
  | _, [], _, _, c, hc, _, _, _ => by simp at hc
  | 0, _ :: _, _, h, _, _, _, _, _ => by simp [tryCands] at h
  | K + 1, (nm, sel, rc) :: rest, acc, h, c, hc, q, C, hq => by
    unfold tryCands at h
    simp only [List.mem_cons] at hc
    split at h
    · rename_i q' C' hp
      simp only at h
      split at h
      · simp at h
      · rename_i hb
        rcases hc with rfl | hc
        · rw [hp] at hq; cases hq; omega
        · exact tryCands_exhausted K rest _ h c hc q C hq
    · simp at h
    · rename_i hp
      rcases hc with rfl | hc
      · rw [hp] at hq; cases hq
      · exact tryCands_exhausted K rest acc h c hc q C hq

/-- **Search exhaustion**: a refusal flagged exhausted means every candidate selector whose
certified representation fits `B₁` was prepared and grounded, and its frontier bound exceeds
`B₂`. -/
theorem assessSelect_exhausted {S : Catalogue} {I : Input} {r : Request} {B₁ B₂ K : Nat}
    (h : (assessSelect S I r B₁ B₂ K).1 = .solveNotCertified true) :
    ∀ c ∈ candidates, ∀ q C, prepareRS c.2 S I r B₁ = .ready q C → B₂ < Reference.boundPolar I q := by
  intro c hc q C hq
  have hfit : (c.1, c.2, questionBoundS c.2 S I r) ∈
      sortByRep ((candidates.map (fun c => (c.1, c.2, questionBoundS c.2 S I r))).filter
        (fun c => decide (c.2.2 ≤ B₁))) := by
    rw [mem_sortByRep, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, by simpa using (prepareRS_ready hq).2.2.1⟩
  unfold assessSelect at h
  simp only at h
  split at h
  · rename_i hnil; rw [hnil] at hfit; simp at hfit
  · exact tryCands_exhausted K _ [] h _ hfit q C hq

/-- With enough grounding budget, the search never stops early. -/
theorem tryCands_not_early {S : Catalogue} {I : Input} {r : Request} {B₁ B₂ : Nat} :
    ∀ (K : Nat) (cs : List (String × Selector × Nat)) (acc : List Attempt), cs.length ≤ K →
      (tryCands S I r B₁ B₂ K cs acc).1 ≠ .solveNotCertified false
  | _, [], _, _ => by simp [tryCands]
  | 0, _ :: _, _, h => by simp at h
  | K + 1, (nm, sel, rc) :: rest, acc, hK => by
    unfold tryCands
    simp only [List.length_cons] at hK
    split
    · simp only
      split
      · simp
      · exact tryCands_not_early K rest _ (by omega)
    · simp
    · exact tryCands_not_early K rest acc (by omega)

theorem assessSelect_not_early {S : Catalogue} {I : Input} {r : Request} {B₁ B₂ K : Nat}
    (hK : candidates.length ≤ K) : (assessSelect S I r B₁ B₂ K).1 ≠ .solveNotCertified false := by
  unfold assessSelect
  simp only
  split
  · simp
  · apply tryCands_not_early
    rw [length_sortByRep]
    exact le_trans (List.length_filter_le _ _) (by simpa using hK)

end Ops
