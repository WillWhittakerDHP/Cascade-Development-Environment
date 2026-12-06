import Cascade.Pipeline

/-!
# Research.Adjacency.Separation — a supplied adjacency is not a function of the organization

Against release 1.0.0.  The organization of an input (`Cascade.Input.org : Cascade.Org`) is a finite
higraph presentation (`FinHigraph`: immediate subblobs `sub`, component labels `comp`, Harel edges
`edge`) with a model `μ` placing bearers in blobs.  Everything else an input carries — candidate
referents, reports, policies, constraints and **definitional laws** — is not organization.  A law is
a relation the input *supplies* (`Cascade.Supplied.callsSupplied`: a question that calls a law the
input does not supply is refused for a missing meaning).

Here a binary law plays the role of adjacency between two rooms.  Two inputs share the *same*
organization (the same field, for an arbitrary organization `O`) and differ only in the body of the
adjacency law; the polar question "is the referent of `d0` adjacent to the referent of `d1`?" is
determined `yes` in one and determined `no` in the other.

* `adj_semantic`, `non_semantic` — the two semantic verdicts, for every organization `O`.
* `adjacency_separation` — the separation for every organization `O`.
* `house_run` — the same verdicts returned by the reference evaluator on a concrete house
  (two rooms in one blob, a Harel edge between them), via `Reference.run_eq_semanticAnswer`.
* `no_org_descent` — for every function from organizations to answers, some well-formed input
  over the house organization gets the adjacency answer wrong.
* `no_org_invariant_rule` — every rule on inputs that is constant on inputs with the same
  organization is wrong, over every organization, on one of the two inputs.

What this does not show: that no rule works on a *restricted* class of inputs (e.g. inputs whose
laws are themselves defined from structural atoms, or inputs carrying geometry).  The space
quantified over is the release's input space, in which the law body is a free parameter.
-/

namespace Research.Adjacency
open Cascade

/-- The adjacency body over parameters `v 0`, `v 1`: the two referents are bearers `0` and `1`, in
either order. -/
def adjBody : Fml :=
  .or (.and (.refIs (.v 0) 0) (.refIs (.v 1) 1)) (.and (.refIs (.v 0) 1) (.refIs (.v 1) 0))

/-- The input over organization `O`: `d0` denotes bearer 0, `d1` denotes bearer 1, no reports, no
constraints, and law 0 (arity 2, the supplied adjacency) with body `body`. -/
def mkI (O : Org) (body : Fml) : Input := ⟨2, [[some 0], [some 1]], O, [], [], [], [⟨2, body⟩]⟩

/-- Adjacency supplied as holding between the two rooms. -/
def Iadj (O : Org) : Input := mkI O adjBody
/-- Adjacency supplied as empty. -/
def Inon (O : Org) : Input := mkI O .ff

/-- "Is the referent of `d0` adjacent to the referent of `d1`?" -/
def qAdj : Question := ⟨.tt, .law 0 [.d 0, .d 1]⟩

/-- The interpretation in which `d0 ↦ 0`, `d1 ↦ 1`. -/
def W01 : World := ⟨fun d => if d = 0 then some 0 else if d = 1 then some 1 else none,
  fun _ => true, fun _ _ => false⟩

theorem candOf_mkI (O : Org) (body : Fml) (d : Nat) :
    (mkI O body).candOf d = if d = 0 then [some 0] else if d = 1 then [some 1] else [none] := by
  unfold Input.candOf mkI
  rcases d with _ | _ | d <;> simp

theorem refs_of_adm {O : Org} {body : Fml} {W : World} (hW : Admissible (mkI O body) W) :
    W.ref 0 = some 0 ∧ W.ref 1 = some 1 := by
  have h0 := hW.dom 0; have h1 := hW.dom 1
  rw [candOf_mkI] at h0 h1
  simp at h0 h1
  exact ⟨h0, h1⟩

theorem adm_W01 (O : Org) (body : Fml) : Admissible (mkI O body) W01 where
  dom := by
    intro d; rw [candOf_mkI]
    rcases d with _ | _ | d <;> simp [W01]
  exist := fun _ _ _ _ => rfl
  cons := by intro c hc; simp [mkI] at hc
  rep := by intro r hr; simp [mkI] at hr

/-- The adjacency question reads the law body at the two referents. -/
theorem fsem_qAdj (O : Org) (body : Fml) (W : World) :
    fsem (mkI O body) W (mkI O body).laws [] qAdj.body ↔
      fsem (mkI O body) W [] [0, 1] body := by
  simp only [qAdj]
  rw [fsem]
  exact Iff.rfl

open Classical in
theorem answer_eq (O : Org) (body : Fml) (W : World) :
    answerOf (mkI O body) qAdj W =
      if fsem (mkI O body) W [] [0, 1] body then Ans.yes else Ans.no := by
  unfold answerOf
  have ht : fsem (mkI O body) W (mkI O body).laws [] qAdj.presup := by
    simp only [qAdj]; rw [fsem]; trivial
  rw [if_pos ht]
  by_cases h : fsem (mkI O body) W [] [0, 1] body
  · rw [if_pos ((fsem_qAdj O body W).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((fsem_qAdj O body W).1 h')), if_neg h]

theorem adjBody_holds (O : Org) {W : World} (hW : Admissible (mkI O adjBody) W) :
    fsem (mkI O adjBody) W [] [0, 1] adjBody := by
  obtain ⟨h0, h1⟩ := refs_of_adm hW
  unfold adjBody
  rw [fsem]
  left
  rw [fsem]
  refine ⟨?_, ?_⟩
  · rw [fsem]; simpa [Tm.eval] using h0
  · rw [fsem]; simpa [Tm.eval] using h1

theorem ff_fails (O : Org) (W : World) : ¬ fsem (mkI O .ff) W [] [0, 1] .ff := by
  rw [fsem]; exact id

/-- **Supplied adjacency: determined `yes`**, whatever the organization. -/
theorem adj_semantic (O : Org) : semanticAnswer (Iadj O) qAdj = .determined .yes := by
  rw [semanticAnswer_determined_iff]
  refine ⟨⟨W01, adm_W01 O adjBody⟩, fun W hW => ?_⟩
  unfold Iadj at hW ⊢
  rw [answer_eq, if_pos (adjBody_holds O hW)]

/-- **Supplied non-adjacency: determined `no`**, whatever the organization. -/
theorem non_semantic (O : Org) : semanticAnswer (Inon O) qAdj = .determined .no := by
  rw [semanticAnswer_determined_iff]
  refine ⟨⟨W01, adm_W01 O .ff⟩, fun W _ => ?_⟩
  unfold Inon
  rw [answer_eq, if_neg (ff_fails O W)]

/-- **The separation.**  For every organization `O`: the two inputs have the same organization
(indeed they are equal once their laws are erased), and the adjacency question has different
semantic verdicts. -/
theorem adjacency_separation (O : Org) :
    (Iadj O).org = (Inon O).org ∧
    { Iadj O with laws := [] } = { Inon O with laws := [] } ∧
    semanticAnswer (Iadj O) qAdj ≠ semanticAnswer (Inon O) qAdj := by
  refine ⟨rfl, rfl, ?_⟩
  rw [adj_semantic, non_semantic]; decide

/-! ## A concrete house, and the evaluator -/

/-- Blob 0 (the house) has the atomic subblobs 1 and 2 (two rooms) in one component, and there is
one Harel edge `1 → 2`. -/
def Hhouse : FinHigraph 3 := FinHigraph.mk' 3 [[1, 2], [], []] [] [(1, 2)]
/-- Bearer 0 is placed in room 1, bearer 1 in room 2. -/
def Ohouse : Org := ⟨3, Hhouse, fun x => if x.val = 1 then [0] else if x.val = 2 then [1] else []⟩

theorem house_wf : (Iadj Ohouse).checkWF = true ∧ (Inon Ohouse).checkWF = true ∧
    (Iadj Ohouse).checkQ qAdj = true ∧ (Inon Ohouse).checkQ qAdj = true := by decide

/-- **The reference evaluator returns the two different verdicts** on the house. -/
theorem house_run :
    Reference.run (Iadj Ohouse) (.polar qAdj) none = .verdict (.determined .yes) ∧
    Reference.run (Inon Ohouse) (.polar qAdj) none = .verdict (.determined .no) := by
  rw [Reference.run_eq_semanticAnswer _ _ house_wf.1 house_wf.2.2.1,
    Reference.run_eq_semanticAnswer _ _ house_wf.2.1 house_wf.2.2.2, adj_semantic, non_semantic]
  exact ⟨rfl, rfl⟩

/-! ## Quantified forms -/

/-- **No descent rule from the organization.**  For every function `f` from organizations to
answers, some well-formed input over the house organization, with a supported adjacency question,
has a semantic verdict other than `determined (f org)`. -/
theorem no_org_descent (f : Org → Ans) :
    ∃ I : Input, I.org = Ohouse ∧ I.checkWF = true ∧ I.checkQ qAdj = true ∧
      semanticAnswer I qAdj ≠ .determined (f I.org) := by
  cases h : f Ohouse with
  | yes =>
    refine ⟨Inon Ohouse, rfl, house_wf.2.1, house_wf.2.2.2, ?_⟩
    show semanticAnswer (Inon Ohouse) qAdj ≠ .determined (f Ohouse)
    rw [non_semantic, h]; decide
  | no =>
    refine ⟨Iadj Ohouse, rfl, house_wf.1, house_wf.2.2.1, ?_⟩
    show semanticAnswer (Iadj Ohouse) qAdj ≠ .determined (f Ohouse)
    rw [adj_semantic, h]; decide
  | inapplicable =>
    refine ⟨Iadj Ohouse, rfl, house_wf.1, house_wf.2.2.1, ?_⟩
    show semanticAnswer (Iadj Ohouse) qAdj ≠ .determined (f Ohouse)
    rw [adj_semantic, h]; decide

/-- **No organization-invariant rule.**  Every rule `g : Input → Verdict` that gives the same
verdict to inputs with the same organization is wrong, for every organization `O`, on one of the
two inputs over `O`. -/
theorem no_org_invariant_rule (g : Input → Verdict)
    (hg : ∀ I J : Input, I.org = J.org → g I = g J) (O : Org) :
    g (Iadj O) ≠ semanticAnswer (Iadj O) qAdj ∨ g (Inon O) ≠ semanticAnswer (Inon O) qAdj := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact (adjacency_separation O).2.2 (hc.1.symm.trans ((hg (Iadj O) (Inon O) rfl).trans hc.2))

end Research.Adjacency
