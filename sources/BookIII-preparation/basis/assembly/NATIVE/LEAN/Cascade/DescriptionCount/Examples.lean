import Cascade.Answer.Polar

/-!
# Cascade.DescriptionCount.Examples — what a description count is not

Each example is marked by the kind of evidence it gives:

* **[kernel]** — a theorem checked by the kernel (the interval procedure and the
  organization queries reduce, so `decide` evaluates them);
* **[executed]** — a `#guard`, a compiled evaluation of a procedure whose meaning is given by its
  correctness theorem (the enumeration procedure runs the reference search, which does not reduce
  in the kernel).

The heater organization: blob 0 is the heater, with atomic subblobs 1 ("Gas", holding bearer 0)
and 2 ("Electric", holding bearer 1).
-/

namespace Cascade.DescriptionCount.Examples
open Cascade Cascade.Answer Cascade.DescriptionCount

/-- Blob 0 = heater, with atomic subblobs 1 (Gas, bearer 0) and 2 (Electric, bearer 1). -/
def heaterOrg : Org :=
  ⟨3, ⟨fun x => if x.val = 0 then [⟨1, by decide⟩, ⟨2, by decide⟩] else [], fun _ _ => 0, []⟩,
    fun x => if x.val = 1 then [0] else if x.val = 2 then [1] else []⟩

/-- "Is the description's bearer in Gas?" (bound description `v 0`). -/
def inGas : Fml := .constituent 1 (.v 0)

/-! ## 1. Two descriptions, one bearer -/

/-- Two descriptions — say "the furnace" and "the appliance in the closet" — whose only candidate
is the same bearer 0. -/
def Ishared : Input := ⟨2, [[some 0], [some 0]], heaterOrg, [], [], [], []⟩

/-- [kernel] **The description count is 2; the bearer is one.**  Both descriptions satisfy "in
Gas" in every admissible interpretation, so the only possible description count is 2 — and in
every admissible interpretation the two descriptions refer to the same bearer. -/
theorem two_descriptions_one_bearer :
    (∀ k, PossibleCount Ishared inGas k ↔ k = 2) ∧
    ∀ W, Admissible Ishared W → W.ref 0 = some 0 ∧ W.ref 1 = some 0 := by
  refine ⟨fun k => ?_, fun W hW => ?_⟩
  · rw [possibleCount_interval (by decide) (by decide) (by decide) (by decide)]
    have h1 : countLo Ishared inGas = 2 := by decide
    have h2 : countHi Ishared inGas = 2 := by decide
    rw [h1, h2]; omega
  · have h0 := hW.dom 0
    have h1 := hW.dom 1
    have e0 : Ishared.candOf 0 = [some 0] := by decide
    have e1 : Ishared.candOf 1 = [some 0] := by decide
    rw [e0, List.mem_singleton] at h0
    rw [e1, List.mem_singleton] at h1
    exact ⟨h0, h1⟩

/-- [kernel] The published answer for this question. -/
example : intervalCounts ⟨Ishared, inGas⟩ = .answer (.possible [2]) := by decide

/-! ## 2. Candidates are not present bearers -/

/-- One description that refers to nothing, to the Gas bearer or to the Electric bearer. -/
def Icands : Input := ⟨1, [[none, some 0, some 1]], heaterOrg, [], [], [], []⟩

/-- [kernel] **Two candidate bearers are not two present bearers.**  The description has two
candidate bearers, yet (i) in some admissible interpretation it refers to nothing and neither
candidate exists; (ii) in another it refers to the Gas bearer while the Electric bearer, a
candidate, exists without being referred to; (iii) no interpretation makes it refer to both; and
(iv) the possible counts of descriptions that denote are 0 and 1. -/
theorem candidates_are_not_present_bearers :
    (∃ W, Admissible Icands W ∧ W.ref 0 = none ∧ W.ex 0 = false ∧ W.ex 1 = false) ∧
    (∃ W, Admissible Icands W ∧ W.ref 0 = some 0 ∧ W.ex 1 = true) ∧
    (∀ W, Admissible Icands W → ¬ (W.ref 0 = some 0 ∧ W.ref 0 = some 1)) ∧
    (∀ k, PossibleCount Icands (.denotes (.v 0)) k ↔ k = 0 ∨ k = 1) := by
  have hf : freeFamily Icands = true := by decide
  refine ⟨⟨⟨fun _ => none, fun _ => false, fun _ _ => false⟩, ?_, rfl, rfl, rfl⟩,
    ⟨⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩, ?_, rfl, rfl⟩,
    fun W _ h => by rw [h.1] at h; simp at h, fun k => ?_⟩
  · refine (admissible_freeFamily_iff hf _).mpr ⟨fun d => ?_, fun d b _ h => by cases h⟩
    unfold Input.candOf
    by_cases hd : d < 1
    · simp [hd, Icands]
    · simp [Icands, hd]
  · refine (admissible_freeFamily_iff hf _).mpr ⟨fun d => ?_, fun _ _ _ _ => rfl⟩
    unfold Input.candOf
    by_cases hd : d = 0
    · subst hd; simp [Icands]
    · have : ¬ d < 1 := by omega
      simp [Icands, hd, this]
  · rw [possibleCount_interval hf (by decide) (by decide) (by decide)]
    have h1 : countLo Icands (.denotes (.v 0)) = 0 := by decide
    have h2 : countHi Icands (.denotes (.v 0)) = 1 := by decide
    rw [h1, h2]; omega

/-! ## 3. The published list: increasing, without repetitions -/

/-- Three descriptions: one is surely in Gas, one may be, one surely is not. -/
def Ia : Input := ⟨3, [[some 0], [some 0, none], [none]], heaterOrg, [], [], [], []⟩

/-- [kernel] The possible counts are 1 and 2, published as `[1, 2]`. -/
theorem published_increasing : Exact ⟨Ia, inGas⟩ (.possible [1, 2]) :=
  intervalCounts_exact ⟨Ia, inGas⟩ _ ⟨by decide, by decide, by decide⟩ (by decide)

/-- [kernel] **The same members in another order, or repeated, are not the exact answer.** -/
theorem unordered_rejected : ¬ Exact ⟨Ia, inGas⟩ (.possible [2, 1]) :=
  fun h => absurd h.2.2.1 (by decide)

theorem duplicates_rejected : ¬ Exact ⟨Ia, inGas⟩ (.possible [1, 1, 2]) :=
  fun h => absurd h.2.2.1 (by decide)

/-! ## 4. Polar quantifiers do not determine the counts -/

def Ib : Input := ⟨3, [[some 0], [none], [none]], heaterOrg, [], [], [], []⟩

def qSome : Question := ⟨.tt, .someQ .tt inGas⟩
def qEvery : Question := ⟨.tt, .allQ .tt inGas⟩

/-- [kernel] **"Is some description in Gas?" and "is every description in Gas?" get the same
verdicts on `Ia` and `Ib`, but the possible counts are `{1, 2}` and `{1}`.** -/
theorem polar_does_not_determine_count :
    unaryQuantifierExec ⟨Ia, qSome⟩ = unaryQuantifierExec ⟨Ib, qSome⟩ ∧
    unaryQuantifierExec ⟨Ia, qEvery⟩ = unaryQuantifierExec ⟨Ib, qEvery⟩ ∧
    (∀ k, PossibleCount Ia inGas k ↔ k = 1 ∨ k = 2) ∧
    (∀ k, PossibleCount Ib inGas k ↔ k = 1) := by
  refine ⟨by decide, by decide, fun k => ?_, fun k => ?_⟩
  · rw [possibleCount_interval (by decide) (by decide) (by decide) (by decide)]
    have h1 : countLo Ia inGas = 1 := by decide
    have h2 : countHi Ia inGas = 2 := by decide
    rw [h1, h2]; omega
  · rw [possibleCount_interval (by decide) (by decide) (by decide) (by decide)]
    have h1 : countLo Ib inGas = 1 := by decide
    have h2 : countHi Ib inGas = 1 := by decide
    rw [h1, h2]; omega

/-! ## 5. Outside its class the interval is wrong -/

/-- Two descriptions, each the Gas bearer or nothing, constrained to co-refer or both to refer to
nothing. -/
def Icoupled : Input :=
  ⟨2, [[some 0, none], [some 0, none]], heaterOrg, [], [],
    [.or (.coref (.d 0) (.d 1)) (.and (.not (.denotes (.d 0))) (.not (.denotes (.d 1))))], []⟩

theorem uf_inGas : uf inGas = true := by decide

/-- The count of a world of `Icoupled`, read through the unary evaluation. -/
theorem countOf_coupled (W : World) :
    countOf Icoupled inGas W =
      (if uev heaterOrg (W.ref 0) inGas then 1 else 0) + (if uev heaterOrg (W.ref 1) inGas then 1 else 0) := by
  have hev : ∀ x, @decide (fsem Icoupled W Icoupled.laws [x] inGas) (Classical.propDecidable _) =
      uev heaterOrg (W.ref x) inGas := by
    intro x
    have e := (fsem_usem Icoupled W Icoupled.laws x [] inGas uf_inGas).trans
      (uev_iff heaterOrg (by decide) _ inGas uf_inGas).symm
    by_cases hx : fsem Icoupled W Icoupled.laws [x] inGas
    · rw [@decide_eq_true _ (Classical.propDecidable _) hx]; exact (e.mp hx).symm
    · rw [@decide_eq_false _ (Classical.propDecidable _) hx]
      cases hu : uev heaterOrg (W.ref x) inGas
      · rfl
      · exact absurd (e.mpr hu) hx
  unfold countOf
  rw [cntR_congr (p' := fun x => uev heaterOrg (W.ref x) inGas) _ (fun x _ => hev x)]
  show cntR (fun x => uev heaterOrg (W.ref x) inGas) 2 = _
  rw [cntR_succ, cntR_succ, cntR_zero, Nat.zero_add]

/-- [kernel] **The interval procedure ignores the coupling and publishes 1; no admissible
interpretation has description count 1.** -/
theorem interval_wrong_when_coupled :
    intervalCounts ⟨Icoupled, inGas⟩ = .answer (.possible [0, 1, 2]) ∧
    ¬ PossibleCount Icoupled inGas 1 ∧ freeFamily Icoupled = false := by
  refine ⟨by decide, ?_, by decide⟩
  rintro ⟨W, hW, hc⟩
  rw [countOf_coupled] at hc
  have h0 := hW.dom 0
  have h1 := hW.dom 1
  have e0 : Icoupled.candOf 0 = [some 0, none] := by decide
  have e1 : Icoupled.candOf 1 = [some 0, none] := by decide
  rw [e0] at h0; rw [e1] at h1
  have hcons := hW.cons _ (List.mem_singleton_self _)
  simp only [fsem, Tm.eval] at hcons
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hc hcons <;>
    simp_all <;> revert hc <;> decide

/-- [kernel] The interval procedure's class test refuses the coupled input, so the dispatched
procedure never uses it there. -/
example : intervalRoute.cls ⟨Icoupled, inGas⟩ = false := by decide

/- [executed] The enumeration procedure answers the coupled question with `[0, 2]`. -/
#guard possibleCounts 12 100000 ⟨Icoupled, inGas⟩ == .answered (.possible [0, 2]) .whichFamily

/-- Attributes of a shared bearer are one value: the counts of "attribute 0 is true" are `{0, 2}`,
never `1`; a product of per-description possibilities would admit `1`. -/
def attrTrue : Fml := .attrIs 0 (.v 0) true

/- [executed] The interval procedure's class excludes `attrIs`; the enumeration answers. -/
#guard possibleCounts 12 100000 ⟨Ishared, attrTrue⟩ == .answered (.possible [0, 2]) .whichFamily
example : intervalRoute.cls ⟨Ishared, attrTrue⟩ = false := by decide

/- [executed] Where both procedures apply they publish the same list (`possibleCounts_agree`). -/
#guard intervalCounts ⟨Ia, inGas⟩ == familyCounts 12 100000 ⟨Ia, inGas⟩
#guard intervalCounts ⟨Ib, inGas⟩ == familyCounts 12 100000 ⟨Ib, inGas⟩
#guard intervalCounts ⟨Ishared, inGas⟩ == familyCounts 12 100000 ⟨Ishared, inGas⟩

/- [executed] The enumeration declines above its cap, with the cap it was given. -/
#guard familyCounts 2 100000 ⟨Ia, inGas⟩ ==
  .decline (.resource "description-count enumeration: declared descriptions above the cap" 2)

end Cascade.DescriptionCount.Examples
