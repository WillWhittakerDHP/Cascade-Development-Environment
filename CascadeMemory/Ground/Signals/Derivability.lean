import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Statuses established without assuming the signal itself

A response is a set of signals, with external inputs already fixed, and a reaction `F` gives the outputs for each
response.  A status is `Grounded` at a response iff it is `Derivable` by an inductive proof whose steps are forced by
statuses already proved (`grounded_iff_derivable`).  Grounded statuses agree across all consistent responses
(`grounded_determined`), and for a monotone reaction the converse holds at a consistent response
(`grounded_iff_determined`).  Without monotonicity it fails: `Downstream.reaction` has exactly one consistent response
with or without the pulse (`Downstream.same_solutions`), and without the pulse no status is grounded
(`Downstream.ungrounded`).  When two reactions agree on a part that each computes from itself, a status of the part
grounded for one is grounded for the other, at responses that agree on the part (`transfer`).
-/

namespace Cascade.Ground.Signals

variable {ι : Type*}

/-- The status of `q` in `X` is its status in every consistent response.  Vacuous if there is none. -/
def Determined (F : Set ι → Set ι) (X : Set ι) (q : ι) : Prop :=
  ∀ Y : Set ι, F Y = Y → (q ∈ Y ↔ q ∈ X)

/-- The output `i` has its status in `X` at every input that agrees with `X` outside `U`.  The inputs need not be
consistent. -/
def Forced (F : Set ι → Set ι) (X U : Set ι) (i : ι) : Prop :=
  ∀ Y : Set ι, (∀ j, j ∉ U → (j ∈ Y ↔ j ∈ X)) → (i ∈ F Y ↔ i ∈ X)

/-- In every set `U` of withheld statuses containing `q`, some member is forced by the statuses outside `U`. -/
def Grounded (F : Set ι → Set ι) (X : Set ι) (q : ι) : Prop :=
  ∀ U : Set ι, q ∈ U → ∃ i ∈ U, Forced F X U i

/-- Derivability from statuses already derived; a step may have infinitely many premises. -/
inductive Derivable (F : Set ι → Set ι) (X : Set ι) : ι → Prop where
  | step (i : ι) (U : Set ι) (force : Forced F X U i)
      (premises : ∀ j, j ∉ U → Derivable F X j) : Derivable F X i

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

namespace Downstream

inductive Port where
  | a | b | c | d
open Port

/-- `c` and `d` read `a`; neither `a` nor `b` reads `c` or `d`. -/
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

end Cascade.Ground.Signals
