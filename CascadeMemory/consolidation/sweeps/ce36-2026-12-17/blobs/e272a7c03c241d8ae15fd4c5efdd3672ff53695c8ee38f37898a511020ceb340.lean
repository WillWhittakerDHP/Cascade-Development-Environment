import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# What can be established without assuming a signal's own status?

A conversational probe.  A response is a set of signals, with external inputs
already fixed.  This is one particular notion of justification.  Each rule
can use its whole Boolean function on all completions of established inputs.
Execution of individual guards can require finer information.
-/

namespace SignalGrounds

variable {ι : Type*}

/-- The reported status of q agrees across all consistent responses.
We use this with a fixed point X to ensure existence. -/
def Determined (F : Set ι → Set ι) (X : Set ι) (q : ι) : Prop :=
  ∀ Y : Set ι, F Y = Y → (q ∈ Y ↔ q ∈ X)

/-- Keep X's statuses outside U and allow completely arbitrary inputs
inside U.  The output i has the reported value in every such evaluation.
No completion is required to be a fixed point. -/
def Forced (F : Set ι → Set ι) (X U : Set ι) (i : ι) : Prop :=
  ∀ Y : Set ι, (∀ j, j ∉ U → (j ∈ Y ↔ j ∈ X)) → (i ∈ F Y ↔ i ∈ X)

/-- Every withheld group containing q allows recovery of at least one
of its members.  On a finite set this permits successive recovery up to q. -/
def Grounded (F : Set ι → Set ι) (X : Set ι) (q : ι) : Prop :=
  ∀ U : Set ι, q ∈ U → ∃ i ∈ U, Forced F X U i

/-- A status can be proved from a collection of already proved statuses.
The premises can be infinite. In the finite case a step needs finitely many. -/
inductive Derivable (F : Set ι → Set ι) (X : Set ι) : ι → Prop where
  | step (i : ι) (U : Set ι) (force : Forced F X U i)
      (premises : ∀ j, j ∉ U → Derivable F X j) : Derivable F X i

/-- The test by withholding groups exactly captures inductive derivability.
The order of proof here carries no clock. -/
theorem grounded_iff_derivable {F : Set ι → Set ι} {X : Set ι} {q : ι} :
    Grounded F X q ↔ Derivable F X q := by
  classical
  constructor
  · intro h
    by_contra hn
    let U : Set ι := {i | ¬ Derivable F X i}
    obtain ⟨i, hi, hf⟩ := h U hn
    exact hi (.step i U hf (fun j hj => Classical.byContradiction hj))
  · intro hd
    induction hd with
    | step i U hf _ ih =>
      intro V hi
      by_cases h : V ⊆ U
      · refine ⟨i, hi, ?_⟩
        intro Y hY
        exact hf Y fun j hj => hY j (fun hv => hj (h hv))
      · obtain ⟨j, hj, ho⟩ := Set.not_subset.mp h
        exact ih j ho V hj

theorem grounded_determined {F : Set ι → Set ι} {X : Set ι} {q : ι}
    (h : Grounded F X q) : Determined F X q := by
  classical
  intro Y hY
  by_contra hq
  let U : Set ι := {i | ¬ (i ∈ Y ↔ i ∈ X)}
  obtain ⟨i, hi, hf⟩ := h U hq
  apply hi
  rw [← hY] -- rewrite the output, keeping Y as the input
  exact hf Y fun j hj => Classical.byContradiction hj

/-- A necessary presence allows a positive step from the least completion.
A necessary absence allows an exclusion from the greatest completion. -/
theorem grounded_iff_determined (F : Set ι →o Set ι) {X : Set ι}
    (hX : F X = X) (q : ι) : Grounded F X q ↔ Determined F X q := by
  classical
  refine ⟨grounded_determined, ?_⟩
  intro h U hq
  by_cases hx : q ∈ X
  · have hlow : ¬ F (X \ U) ⊆ X \ U := by
      intro hsub
      have hl := (h F.lfp (OrderHom.map_lfp F)).mpr hx
      have hle : F.lfp ⊆ X \ U := OrderHom.lfp_le F hsub
      exact (hle hl).2 hq
    obtain ⟨i, hi, ho⟩ := Set.not_subset.mp hlow
    have hiX : i ∈ X := by
      have hh : i ∈ F X := F.monotone Set.sdiff_subset hi
      rwa [hX] at hh
    have hiU : i ∈ U := by
      by_contra hno
      exact ho ⟨hiX, hno⟩
    refine ⟨i, hiU, ?_⟩
    intro Y hY
    have hsub : X \ U ⊆ Y := fun j hj => (hY j hj.2).mpr hj.1
    exact ⟨fun _ => hiX, fun _ => F.monotone hsub hi⟩
  · have hhigh : ¬ X ∪ U ⊆ F (X ∪ U) := by
      intro hsub
      have hle : X ∪ U ⊆ F.gfp := OrderHom.le_gfp F hsub
      exact hx ((h F.gfp (OrderHom.map_gfp F)).mp (hle (Or.inr hq)))
    obtain ⟨i, hi, ho⟩ := Set.not_subset.mp hhigh
    have hiX : i ∉ X := by
      intro hin
      apply ho
      have hh : i ∈ F X := by rwa [hX]
      exact F.monotone Set.subset_union_left hh
    refine ⟨i, Or.resolve_left hi hiX, ?_⟩
    intro Y hY
    have hsub : Y ⊆ X ∪ U := by
      intro j hj
      by_cases hjU : j ∈ U
      · exact Or.inr hjU
      · exact Or.inl ((hY j hjU).mp hj)
    exact ⟨fun hv => (ho (F.monotone hsub hv)).elim, fun hv => (hiX hv).elim⟩

/-- Consider two systems with the same autonomous part S. Whenever their input
assignments agree on S, their outputs agree on S. Their reports need agree
only on S. A proof of a status in S survives any such change downstream. -/
theorem transfer {F G : Set ι → Set ι} {X Z S : Set ι} {q : ι}
    (hFG : ∀ V W : Set ι, (∀ j ∈ S, j ∈ V ↔ j ∈ W) →
      ∀ i ∈ S, i ∈ F V ↔ i ∈ G W)
    (hXZ : ∀ i ∈ S, i ∈ X ↔ i ∈ Z) (hq : q ∈ S)
    (h : Grounded F X q) : Grounded G Z q := by
  classical
  intro U hu
  obtain ⟨i, ⟨hi, his⟩, hf⟩ := h (U ∩ S) ⟨hu, hq⟩
  refine ⟨i, hi, ?_⟩
  intro W hw
  let V := (W ∩ S) ∪ (X \ S)
  have hVW : ∀ j ∈ S, j ∈ V ↔ j ∈ W := by
    intro j hj
    simp [V, hj]
  have hVX : ∀ j, j ∉ U ∩ S → (j ∈ V ↔ j ∈ X) := by
    intro j hj
    by_cases hjs : j ∈ S
    · have hju : j ∉ U := fun hh => hj ⟨hh, hjs⟩
      exact (hVW j hjs).trans ((hw j hju).trans (hXZ j hjs).symm)
    · simp [V, hjs]
  exact (hFG V W hVW i his).symm.trans ((hf V hVX).trans (hXZ i his))

/-- By contrast, a consistency test can narrow the upstream possibilities
precisely by ruling out the inputs with no downstream continuation. -/
theorem projection {α β : Type*} (up : α → Prop) (down : α → β → Prop) :
    Prod.fst '' {p : α × β | up p.1 ∧ down p.1 p.2} =
      {x | up x ∧ ∃ y, down x y} := by
  ext x
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨hu, v, hv⟩
  · rintro ⟨hu, v, hv⟩
    exact ⟨(x, v), ⟨hu, hv⟩, rfl⟩

namespace Downstream

inductive Port where
  | a | b | c | d
open Port

/-- The pair c,d can read a. Neither a nor b reads c or d. -/
def reaction (pulse : Prop) (Y : Set Port) : Set Port :=
  {p | match p with
       | a => pulse ∨ b ∈ Y
       | b => a ∈ Y
       | c => a ∉ Y ∧ d ∉ Y
       | d => c ∈ Y}

def report : Set Port :=
  {p | match p with
       | a | b => True
       | c | d => False}

/-- With or without the pulse there is exactly one consistent assignment. -/
theorem same_solutions (pulse : Prop) (Y : Set Port) :
    reaction pulse Y = Y ↔ Y = report := by
  classical
  constructor
  · intro h
    have hb : a ∈ Y ↔ b ∈ Y := Set.ext_iff.mp h b
    have hc : (a ∉ Y ∧ d ∉ Y) ↔ c ∈ Y := Set.ext_iff.mp h c
    have hd : c ∈ Y ↔ d ∈ Y := Set.ext_iff.mp h d
    have hnc : c ∉ Y := fun hcy => (hc.mpr hcy).2 (hd.mp hcy)
    have hnd : d ∉ Y := fun hdy => hnc (hd.mpr hdy)
    have ha : a ∈ Y := by
      by_contra hna
      exact hnc (hc.mp ⟨hna, hnd⟩)
    have hby := hb.mp ha
    ext i
    cases i
    · exact iff_true_intro ha
    · exact iff_true_intro hby
    · exact iff_false_intro hnc
    · exact iff_false_intro hnd
  · rintro rfl
    ext i
    cases i
    · change (pulse ∨ True) ↔ True
      simp
    · exact Iff.rfl
    · change (¬ True ∧ ¬ False) ↔ False
      simp
    · exact Iff.rfl

/-- At the empty input there is no first status to settle. Indeed,
the all-off trial causes every output to disagree with the report
except d, which changes under an all-on trial. -/
theorem no_first (i : Port) : ¬ Forced (reaction False) report Set.univ i := by
  intro h
  have off := h ∅ (by simp)
  have on := h Set.univ (by simp)
  cases i
  · change (False ∨ b ∈ (∅ : Set Port)) ↔ True at off
    simp at off
  · exact (Set.notMem_empty a) (off.mpr trivial)
  · change (a ∉ (∅ : Set Port) ∧ d ∉ (∅ : Set Port)) ↔ False at off
    simp at off
  · exact on.mp (Set.mem_univ c)

theorem ungrounded (i : Port) : ¬ Grounded (reaction False) report i := by
  intro h
  obtain ⟨j, _, hj⟩ := h Set.univ (Set.mem_univ i)
  exact no_first j hj

/-- With the pulse, the order a,b,c,d suffices to justify every status. -/
theorem grounded (i : Port) : Grounded (reaction True) report i := by
  classical
  intro U hi
  by_cases ha : a ∈ U
  · refine ⟨a, ha, ?_⟩
    intro Y _
    change (True ∨ b ∈ Y) ↔ True
    simp
  by_cases hb : b ∈ U
  · exact ⟨b, hb, fun _ h => h a ha⟩
  by_cases hc : c ∈ U
  · refine ⟨c, hc, ?_⟩
    intro Y h
    have hya : a ∈ Y := (h a ha).mpr trivial
    change (a ∉ Y ∧ d ∉ Y) ↔ False
    exact iff_false_intro (fun hv => hv.1 hya)
  have hd : d ∈ U := by
    cases i
    · exact (ha hi).elim
    · exact (hb hi).elim
    · exact (hc hi).elim
    · exact hi
  exact ⟨d, hd, fun _ h => h c hc⟩

end Downstream

end SignalGrounds
