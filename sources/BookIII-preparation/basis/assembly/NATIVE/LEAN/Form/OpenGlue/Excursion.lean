import Form.OpenGlue
import Form.Assemble
import Cascade.Excursion

/-!
# Form.OpenGlue.Excursion — inside route questions through an enriched interface

Across a sealed cut (`Form.Pres.Open.Cut`), a route between two inside referents may leave through
an interface leaf, run through the outside and come back (`Reentry`), so it is not a function of the
inside part and the interface value.  The general reason, and the repair, are the excursion theorem
of `Cascade.Excursion`: a completion's connections are split by the cut into **sealed** in-steps and
out-steps (`sealed`), and every route between inner leaves is a weighted walk of in-steps and
**excursions** of the outside part between interface leaves.

* `exc` — the **excursion summary** of a part: walks of `k ≥ 1` of its connections between its
  interface leaves, with their lengths.
* `ans_inside_iff` — **an inside route question is read off the inside part and the excursion
  summary of the outside part** (`insideRoute`).
* `ans_inside_congr` — two completions with the same inside part and the same outside excursion
  summary answer every inside route question alike.
* `field_inside_route` — **locality through the enriched interface**: over the disciplined family,
  under any inside evidence and outside evidence, the field of an inside route question is the set
  of answers `insideRoute x σ` for an inside part `x` admitted by the inside evidence and an
  outside part admitted by the outside evidence **with the same interface value and excursion
  summary `σ`**.  The outside acts on inside route questions only through the pair (interface
  value, excursion summary).
* `Reentry.excursion_differs` — the completions of `Reentry` that share inside part and interface
  value differ exactly in an excursion.

**Relation to interface summaries of glued pieces** (`Form.Assemble`).  The parts of a completion
of a sealed cut are **separated** pieces along their interface leaves (`separated_parts`), so the
interface-endpoint results of `Form.Assemble` (`Form.glue_exact`) apply to them.  The hidden-passage
summary `Form.summ` of the outside connections, with the interface leaves as ports, **generates** the
excursion summary: a bounded excursion between two interface leaves is a summary walk
(`exc_bounded_iff_summ`), so the excursions needed for bounded questions are computed by the
executable `Form.summ`/`Form.sRouteB`.  What the excursion theorem adds is endpoints that are *not*
on the interface (inside leaves), with sealing in place of separation, and the field statement over
the family by recombination.

**Not executable here.**  An open interface holder has unboundedly many interface values and
excursion summaries over the family; no finite route is offered.  The field theorem keeps the pair
(interface value, excursion summary) of each admitted outside part together: excursions of
different outside parts cannot be combined independently (`Cascade.Excursion.Correlated`).
-/

namespace Form

/-- Walks over a connection list are walks of its step relation. -/
theorem walk_iff_steps {E : List Edge} {k a b : Nat} :
    Walk E k a b ↔ Cascade.Excursion.Steps (fun x y => (x, y) ∈ E) k a b := by
  constructor
  · intro w
    induction w with
    | nil a => exact .nil a
    | cons he _ ih => exact .cons he ih
  · intro w
    induction w with
    | nil a => exact .nil a
    | cons he _ ih => exact .cons he ih

end Form

namespace Form.Pres.Open
open Cascade.Answer Cascade.Family Cascade.Excursion

namespace Cut
variable {R : Pres} (C : Cut R)

/-- The connections of a part, as a step relation. -/
def step (p : Part) (x y : Nat) : Prop := (x, y) ∈ p.E

/-- An interface leaf of a part. -/
def FaceLeaf (p : Part) (a : Nat) : Prop := a ∈ p.leaves ∧ ∃ o, p.owner a = some o ∧ C.side o = .face

/-- **The excursion summary of a part**: walks of `k ≥ 1` of its connections between its interface
leaves. -/
def exc (p : Part) (k a b : Nat) : Prop := C.FaceLeaf p a ∧ C.FaceLeaf p b ∧ 1 ≤ k ∧ Steps (step p) k a b

/-- The leaves of a referent, read in a part. -/
def denP (R : Pres) (p : Part) (x a : Nat) : Prop := ∃ o, p.owner a = some o ∧ x ∈ R.ups o

/-- **The inside route question through an inside part and an excursion relation.** -/
def insideRoute (R : Pres) (x : Part) (σ : Nat → Nat → Nat → Prop) (S T : List Nat) (ℓ : Nat) : Prop :=
  RouteW (Summary (step x) σ) (fun a => ∃ s ∈ S, denP R x s a) (fun c => ∃ t ∈ T, denP R x t c) ℓ

/-- **The cut seals the connections of every completion.** -/
theorem sealed {G : Comp} (hG : R.Completes G) :
    Sealed (fun x y => (x, y) ∈ G.E) (fun a => C.cls G a = .ins) (fun a => C.cls G a = .face) := by
  constructor
  · intro x y he hx
    have := (C.sealed_edge hG he).1 hx
    cases h : C.cls G y with
    | ins => exact Or.inl rfl
    | face => exact Or.inr rfl
    | out => exact absurd h this
  · intro x y he hy
    have := (C.sealed_edge hG he).2 hy
    cases h : C.cls G x with
    | ins => exact Or.inl rfl
    | face => exact Or.inr rfl
    | out => exact absurd h this

theorem inStep_iff (G : Comp) (x y : Nat) :
    InStep (fun x y => (x, y) ∈ G.E) (fun a => C.cls G a = .ins) x y ↔ step (C.ins G) x y := by
  simp only [InStep, step, ins, InEdge, Set.mem_ofPred_eq]

theorem outStep_iff (G : Comp) (x y : Nat) :
    OutStep (fun x y => (x, y) ∈ G.E) (fun a => C.cls G a = .ins) x y ↔ step (C.out G) x y := by
  simp only [OutStep, step, out, InEdge, Set.mem_ofPred_eq, not_or]

theorem faceLeaf_out_iff (G : Comp) (a : Nat) :
    C.FaceLeaf (C.out G) a ↔ a ∈ G.leaves ∧ C.cls G a = .face := by
  constructor
  · rintro ⟨ha, o, ho, hs⟩
    have hl : C.OutLeaf G a := ha
    simp only [out] at ho; rw [if_pos hl] at ho
    exact ⟨hl.1, by rw [C.cls_some ho, hs]⟩
  · rintro ⟨ha, hc⟩
    have hl : C.OutLeaf G a := ⟨ha, by rw [hc]; decide⟩
    obtain ⟨o, ho, hs⟩ := C.owner_of_cls_face hc
    exact ⟨hl, o, by simp only [out]; rw [if_pos hl]; exact ho, hs⟩

/-- The excursions of the split of a completion are the excursion summary of its outside part. -/
theorem exc_iff {G : Comp} (hG : R.Completes G) (k a b : Nat) :
    Exc (fun x y => (x, y) ∈ G.E) (fun a => C.cls G a = .ins) (fun a => C.cls G a = .face) k a b ↔
      C.exc (C.out G) k a b := by
  constructor
  · rintro ⟨ha, hb, hk, w⟩
    have w' : Steps (step (C.out G)) k a b := w.mono (fun x y h => (C.outStep_iff G x y).1 h)
    obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := w.ends hk
    exact ⟨(C.faceLeaf_out_iff G a).2 ⟨(hG.edges _ hm.1).1, ha⟩,
      (C.faceLeaf_out_iff G b).2 ⟨(hG.edges _ hm'.1).2, hb⟩, hk, w'⟩
  · rintro ⟨ha, hb, hk, w⟩
    exact ⟨((C.faceLeaf_out_iff G a).1 ha).2, ((C.faceLeaf_out_iff G b).1 hb).2, hk,
      w.mono (fun x y h => (C.outStep_iff G x y).2 h)⟩

/-- Endpoints of inside referents, read in the completion or in its inside part. -/
theorem den_ins_iff {G : Comp} (hG : R.Completes G) {S : List Nat} (hS : ∀ s ∈ S, C.side s = .ins)
    (a : Nat) : ((∃ s ∈ S, R.den G s a) ∧ a ∈ G.leaves) ↔ ∃ s ∈ S, denP R (C.ins G) s a := by
  constructor
  · rintro ⟨⟨s, hs, o, ho, hx⟩, ha⟩
    have hc : C.cls G a = .ins := (C.den_side hG ha ⟨o, ho, hx⟩).1 (hS s hs)
    have hl : C.InLeaf G a := ⟨ha, by rw [hc]; decide⟩
    exact ⟨s, hs, o, by simp only [ins]; rw [if_pos hl]; exact ho, hx⟩
  · rintro ⟨s, hs, o, ho, hx⟩
    by_cases hl : C.InLeaf G a
    · simp only [ins] at ho; rw [if_pos hl] at ho
      exact ⟨⟨s, hs, o, ho, hx⟩, hl.1⟩
    · simp only [ins] at ho; rw [if_neg hl] at ho; cases ho

/-- **An inside route question is read off the inside part and the excursion summary of the
outside part.** -/
theorem ans_inside_iff {G : Comp} (hG : R.Completes G) {S T : List Nat}
    (hS : ∀ s ∈ S, C.side s = .ins) (hT : ∀ t ∈ T, C.side t = .ins) (ℓ : Nat) :
    R.Ans G S T ℓ ↔ insideRoute R (C.ins G) (C.exc (C.out G)) S T ℓ := by
  unfold Ans
  rw [RouteP.restrict hG.edges]
  have hF : ∀ j x y, Summary (InStep (fun x y => (x, y) ∈ G.E) (fun a => C.cls G a = .ins))
      (Exc (fun x y => (x, y) ∈ G.E) (fun a => C.cls G a = .ins) (fun a => C.cls G a = .face)) j x y ↔
      Summary (step (C.ins G)) (C.exc (C.out G)) j x y := by
    intro j x y; unfold Summary; rw [C.inStep_iff, C.exc_iff hG]
  have inner : ∀ a, (∃ s ∈ S, denP R (C.ins G) s a) → C.cls G a = .ins ∨ C.cls G a = .face := by
    intro a h
    obtain ⟨⟨s, hs, hd⟩, ha⟩ := (C.den_ins_iff hG hS a).2 h
    exact Or.inl ((C.den_side hG ha hd).1 (hS s hs))
  have innerT : ∀ a, (∃ t ∈ T, denP R (C.ins G) t a) → C.cls G a = .ins ∨ C.cls G a = .face := by
    intro a h
    obtain ⟨⟨t, ht, hd⟩, ha⟩ := (C.den_ins_iff hG hT a).2 h
    exact Or.inl ((C.den_side hG ha hd).1 (hT t ht))
  constructor
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    have ha' := (C.den_ins_iff hG hS a).1 ha
    have hc' := (C.den_ins_iff hG hT c).1 hc
    have ws := (steps_iff_summary (C.sealed hG) (inner a ha') (innerT c hc')).1 (walk_iff_steps.1 w)
    exact ⟨a, c, k, ha', hc', h1, h2, ws.mono (fun j x y h => (hF j x y).1 h)⟩
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    have ws := w.mono (fun j x y h => (hF j x y).2 h)
    exact ⟨a, c, k, (C.den_ins_iff hG hS a).2 ha, (C.den_ins_iff hG hT c).2 hc, h1, h2,
      walk_iff_steps.2 ((steps_iff_summary (C.sealed hG) (inner a ha) (innerT c hc)).2 ws)⟩

/-- **Same inside part, same outside excursions, same inside route answers.** -/
theorem ans_inside_congr {G G' : Comp} (hG : R.Completes G) (hG' : R.Completes G')
    (hi : C.ins G = C.ins G') (hx : C.exc (C.out G) = C.exc (C.out G')) {S T : List Nat}
    (hS : ∀ s ∈ S, C.side s = .ins) (hT : ∀ t ∈ T, C.side t = .ins) (ℓ : Nat) :
    R.Ans G S T ℓ ↔ R.Ans G' S T ℓ := by
  rw [C.ans_inside_iff hG hS hT, C.ans_inside_iff hG' hS hT, hi, hx]

/-- **Locality through the enriched interface.**  Over the disciplined family, the field of an inside
route question under inside evidence `i` and outside evidence `o` consists of the answers read from
an admitted inside part and the excursion summary of an admitted outside part with the same interface
value. -/
theorem field_inside_route (nm : Nat → Side) (i o : Part → Prop) {S T : List Nat}
    (hS : ∀ s ∈ S, C.side s = .ins) (hT : ∀ t ∈ T, C.side t = .ins) (ℓ : Nat) :
    Field (restrict (C.fam nm) (fun G => i (C.ins G) ∧ o (C.out G))) (fun G => R.Ans G S T ℓ) =
      {b | ∃ G₁ ∈ C.fam nm, ∃ G₂ ∈ C.fam nm, i (C.ins G₁) ∧ o (C.out G₂) ∧
        C.face (C.ins G₁) = C.face (C.out G₂) ∧
        b = insideRoute R (C.ins G₁) (C.exc (C.out G₂)) S T ℓ} := by
  ext b
  simp only [Field, restrict, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, ⟨hG, hi, ho⟩, rfl⟩
    exact ⟨G, hG, G, hG, hi, ho, C.face_compat G, propext (C.ans_inside_iff hG.1 hS hT ℓ)⟩
  · rintro ⟨G₁, ⟨hG₁, h₁⟩, G₂, ⟨hG₂, h₂⟩, hi, ho, hf, rfl⟩
    have hf' : C.faceOf G₁ = C.faceOf G₂ := by rw [← face_ins, ← face_out]; exact hf
    have hc := C.recomb_completes hG₁ hG₂ h₁ h₂ hf'
    have e1 := C.ins_recomb hG₁ hG₂ h₁ h₂ hf'
    have e2 := C.out_recomb hG₁ hG₂ h₁ h₂ hf'
    refine ⟨C.recomb G₁ G₂, ⟨⟨hc, C.recomb_disc h₁ h₂⟩, by rw [e1]; exact hi, by rw [e2]; exact ho⟩, ?_⟩
    rw [propext (C.ans_inside_iff hc hS hT ℓ), e1, e2]

/-! ## Relation to interface summaries of glued pieces -/

/-- The inside connections of a completion, as a list. -/
def insEdges (G : Comp) : List Edge := G.E.filter (fun e => decide (C.InEdge G e))
/-- The outside connections of a completion, as a list. -/
def outEdges (G : Comp) : List Edge := G.E.filter (fun e => !decide (C.InEdge G e))
/-- The interface leaves of a completion, as a list. -/
def faceLeaves (G : Comp) : List Nat := G.leaves.filter (fun a => decide (C.cls G a = .face))

theorem mem_outEdges {G : Comp} {e : Edge} : e ∈ C.outEdges G ↔ e ∈ (C.out G).E := by
  simp [outEdges, out]

theorem mem_insEdges {G : Comp} {e : Edge} : e ∈ C.insEdges G ↔ e ∈ (C.ins G).E := by
  simp [insEdges, ins]

/-- **The parts of a completion of a sealed cut are separated pieces along its interface leaves**:
a leaf on both an inside and an outside connection is an interface leaf. -/
theorem separated_parts {G : Comp} (hG : R.Completes G) :
    Form.Separated (C.insEdges G) (C.outEdges G) (C.faceLeaves G) := by
  rintro v ⟨e, he, hv⟩ ⟨f, hf, hv'⟩
  simp only [insEdges, outEdges, List.mem_filter, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not] at he hf
  obtain ⟨heG, hin⟩ := he
  obtain ⟨hfG, hnin⟩ := hf
  have hvf : C.cls G v ≠ .ins := by
    intro h; apply hnin; rcases hv' with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  have hvo : C.cls G v ≠ .out := by
    have hs := C.sealed_edge hG heG
    rcases hin with h | h <;> rcases hv with rfl | rfl
    · exact absurd h hvf
    · exact hs.1 h
    · exact hs.2 h
    · exact absurd h hvf
  have hleaf : v ∈ G.leaves := by
    rcases hv with rfl | rfl
    · exact (hG.edges _ heG).1
    · exact (hG.edges _ heG).2
  simp only [faceLeaves, List.mem_filter, decide_eq_true_eq]
  refine ⟨hleaf, ?_⟩
  cases h : C.cls G v with
  | ins => exact absurd h hvf
  | out => exact absurd h hvo
  | face => rfl

/-- **Bounded excursions are summary walks of the hidden-passage summary** of the outside
connections, with the interface leaves as ports (`Form.summ`, executable by `Form.sRouteB`). -/
theorem exc_bounded_iff_summ {G : Comp} {a b : Nat}
    (ha : a ∈ C.faceLeaves G) (hb : b ∈ C.faceLeaves G) (ℓ : Nat) :
    (∃ k, k ≤ ℓ ∧ C.exc (C.out G) k a b) ↔
      Form.SRoute (Form.summ (C.outEdges G) (C.faceLeaves G) ℓ) [a] [b] ℓ := by
  rw [← Form.route_iff_summary (by simpa using ha) (by simpa using hb)]
  have fa : C.FaceLeaf (C.out G) a := (C.faceLeaf_out_iff G a).2 (by
    simpa [faceLeaves] using ha)
  have fb : C.FaceLeaf (C.out G) b := (C.faceLeaf_out_iff G b).2 (by
    simpa [faceLeaves] using hb)
  have hw : ∀ k, Steps (step (C.out G)) k a b ↔ Walk (C.outEdges G) k a b := by
    intro k; rw [walk_iff_steps]
    constructor
    · intro w; exact w.mono (fun x y h => (C.mem_outEdges).2 h)
    · intro w; exact w.mono (fun x y h => (C.mem_outEdges).1 h)
  constructor
  · rintro ⟨k, hk, -, -, h1, w⟩
    exact ⟨a, b, k, List.mem_singleton_self a, List.mem_singleton_self b, h1, hk, (hw k).1 w⟩
  · rintro ⟨a', b', k, ha', hb', h1, hk, w⟩
    simp only [List.mem_singleton] at ha' hb'
    subst ha' hb'
    exact ⟨k, hk, fa, fb, h1, (hw k).2 w⟩

end Cut

/-! ## The re-entrant route is an excursion -/

namespace Reentry
open Cut

/-- **The completions of `Reentry` differ exactly in an excursion**: `G1` has the excursion
`6 ⇝ 9` of length `2` through the outside point, `G2` has no excursion at all. -/
theorem excursion_differs :
    C.exc (C.out G1) 2 6 9 ∧ ∀ k a b, ¬ C.exc (C.out G2) k a b := by
  constructor
  · refine ⟨(C.faceLeaf_out_iff G1 6).2 ⟨by decide, by decide⟩,
      (C.faceLeaf_out_iff G1 9).2 ⟨by decide, by decide⟩, by omega, ?_⟩
    exact .cons (m := 2) ⟨by decide, by decide⟩ (.cons ⟨by decide, by decide⟩ (.nil 9))
  · rintro k a b ⟨-, -, hk, w⟩
    obtain ⟨⟨m, hm⟩, -⟩ := w.ends hk
    obtain ⟨he, hin⟩ := hm
    simp only [G2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hin (by decide)

/-- With the excursion summary, the inside route answer of `Reentry` is determined by the parts: the
answers differ because the excursion summaries differ (`excursion_differs`), not the inside parts or
interface values (`inside_route_not_inside_question`). -/
theorem answers_through_excursions :
    (R.Ans G1 [1] [4] 4 ↔ insideRoute R (C.ins G1) (C.exc (C.out G1)) [1] [4] 4) ∧
      (R.Ans G2 [1] [4] 4 ↔ insideRoute R (C.ins G2) (C.exc (C.out G2)) [1] [4] 4) :=
  ⟨C.ans_inside_iff G1_completes (by decide) (by decide) 4,
   C.ans_inside_iff G2_completes (by decide) (by decide) 4⟩

end Reentry

end Form.Pres.Open
