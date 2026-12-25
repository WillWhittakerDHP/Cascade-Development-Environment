import Cascade.Pipeline

/-!
# A supplied adjacency is not a function of the organization

A binary law of the input is read as adjacency between two bearers.  Two inputs have the same organization `O` and
differ only in the body of that law, and the question "is the referent of `d0` adjacent to the referent of `d1`?" is
determined *yes* in one and *no* in the other.

* `adj_semantic`, `non_semantic`: the two verdicts, for every organization `O`.
* `adjacency_separation`: the two inputs are equal once their laws are erased, and their verdicts differ.
* `no_org_descent`: for every function from organizations to answers, some well-formed input over the house organization
  gets another adjacency verdict.
-/

namespace Cascade.Organization.Adjacency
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

theorem adj_semantic (O : Org) : semanticAnswer (Iadj O) qAdj = .determined .yes := by
  rw [semanticAnswer_determined_iff]
  refine ⟨⟨W01, adm_W01 O adjBody⟩, fun W hW => ?_⟩
  unfold Iadj at hW ⊢
  rw [answer_eq, if_pos (adjBody_holds O hW)]

theorem non_semantic (O : Org) : semanticAnswer (Inon O) qAdj = .determined .no := by
  rw [semanticAnswer_determined_iff]
  refine ⟨⟨W01, adm_W01 O .ff⟩, fun W _ => ?_⟩
  unfold Inon
  rw [answer_eq, if_neg (ff_fails O W)]

theorem adjacency_separation (O : Org) :
    (Iadj O).org = (Inon O).org ∧
    { Iadj O with laws := [] } = { Inon O with laws := [] } ∧
    semanticAnswer (Iadj O) qAdj ≠ semanticAnswer (Inon O) qAdj := by
  refine ⟨rfl, rfl, ?_⟩
  rw [adj_semantic, non_semantic]; decide

/-! ## A concrete house -/

/-- Blob 0 (the house) has the atomic subblobs 1 and 2 (two rooms) in one component, and there is
one Harel edge `1 → 2`. -/
def Hhouse : FinHigraph 3 := FinHigraph.mk' 3 [[1, 2], [], []] [] [(1, 2)]
/-- Bearer 0 is placed in room 1, bearer 1 in room 2. -/
def Ohouse : Org := ⟨3, Hhouse, fun x => if x.val = 1 then [0] else if x.val = 2 then [1] else []⟩

theorem house_wf : (Iadj Ohouse).checkWF = true ∧ (Inon Ohouse).checkWF = true ∧
    (Iadj Ohouse).checkQ qAdj = true ∧ (Inon Ohouse).checkQ qAdj = «true» := by decide

/-! ## Rules on organizations -/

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

end Cascade.Organization.Adjacency
