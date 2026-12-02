import ASIDyn.Dynamics02.Math.Assemble

/-!
# ASIDyn.Dynamics02.Math.Partition — one segment on one partition: the earlier special case

Module path `ASIDyn.Dynamics02.Math.Partition` (Governor layout clarification for Dynamics02, so that the private leaves lie
outside the accepted library's `ASIMath.+` glob).  Declarations stay in the namespace `ASIMath.Dynamics.TimeSubdivision`.

STATUS: Private candidate of the isolated ASI extension (Dynamics02; not accepted, not promoted; Cascade
unchanged).  Real time; generic.  No events.

The MathDev20 comparison source (`ASIMath/CoupledResponse/History.lean`, provisional, not part of the accepted
base and not imported) starts from ONE partition and an ALREADY admissible joint segment: `segs`, `Asc`,
`realizes_segs`, `partition_run`, `segs_align`, `components_assemble`.  That situation is the special case
of this development in which a carrier is given and the two cut lists coincide.  It is recovered here in the
accepted vocabulary (`constWord q bs` plays the role of `segs q a bs`; the correspondence of the two
recursions is by inspection, not a Lean map, because the comparison source is outside the base):

* `segment_carries`, `segment_partition_run` (cf. `realizes_segs`, `partition_run`): an admissible segment
  carries its own retained profile on every strictly increasing partition of its span, for ANY retained
  description `π` (the comparison source has the identity key), and is a run.
* `joint_segment_partition` (cf. `segs_align`, `segs_jcompat`, `components_assemble`): for an admissible
  joint segment of `pairDyn` and one partition, the joint word on the common cells IS the single paired
  profile on that partition (`cPair_common_const`), the existing `Align` and `JCompat` hold for it, and the
  components and the joint word are realized through the segment's own presents, by the same route as the
  general case (`common_assemble_same_cuts`, hence the existing `pair_assemble`).

Width.  The comparison source's `Asc` is NON-strict (`a ≤ b`), so its results also cover repeated cut
times.  The recovery here is stated for strictly increasing partitions (`AscL`), which is what the common
subdivision uses; repeated cuts are not covered.  The `Run` conjunct of `segment_partition_run` needs no
partition at all (`Run.seg`); it is kept for parity with `partition_run`.

What the special case does not reach, and `Assemble` supplies: two DIFFERENT cut lists, component
realizations supplied separately, and a connector premise instead of a given admissible joint profile.
The comparison source's `cut_rejoin` corresponds to `carries_refines_iff` with a one-cut subdivision; its
`join_determined` joins separately obtained pieces under a determination law, which is outside this file
(here separately obtained pieces need equal full presents at the cut, or fitting).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TimeSubdivision

open ASIMath ASIMath.TimedInput

noncomputable section

section OneSegment

variable {V K : Type} {D : Dyn ℝ V} {π : V → K}

/-- **An admissible segment carries its own profile on every partition of its span.** -/
theorem segment_carries {A c : ℝ} {p : ℝ → V} (hp : D.L.Adm A c p) :
    ∀ {bs : List ℝ} {a : ℝ}, A ≤ a → AscL a bs → endL a bs = c →
      Carries D π p a (constWord (fun t => π (p t)) bs)
  | [], a, hA, _, he => D.formed hp a hA (le_of_eq he)
  | _ :: _, _, hA, h, he =>
      ⟨le_of_lt h.1, D.L.mono hA (le_of_lt h.1) (le_trans (ascL_le_endL h.2) (le_of_eq he)) hp,
        fun _ _ _ => rfl, segment_carries hp (le_trans hA (le_of_lt h.1)) h.2 he⟩

/-- **Every finite partition of an admissible segment is a realization and a run** through the segment's
own presents at the cuts. -/
theorem segment_partition_run {a c : ℝ} {p : ℝ → V} (hp : D.L.Adm a c p) {bs : List ℝ}
    (h : AscL a bs) (he : endL a bs = c) :
    Realizes D π (pieces a (constWord (fun t => π (p t)) bs)) (p a) (p c) ∧ Run D a c (p a) (p c) := by
  have hc : Carries D π p a (constWord (fun t => π (p t)) bs) :=
    segment_carries hp (le_refl a) h he
  have hE : endT a (constWord (fun t => π (p t)) bs) = c := by
    show endL a (cuts (constWord (fun t => π (p t)) bs)) = c
    rw [cuts_constWord]
    exact he
  have hR := carries_realizes hc
  rw [hE] at hR
  refine ⟨hR, ?_⟩
  have hrun := word_run hR
  rw [hE] at hrun
  exact hrun

end OneSegment

section JointSegment

variable {V₁ V₂ K₁ K₂ : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂}
  {C : K₁ → K₂ → Prop}

/-- **An admissible joint segment on one partition** (the earlier supplied-partition case).  The two
component words have the same cuts; the joint word on the common cells is the single paired profile on that
partition; the existing `Align` and `JCompat` hold for it; and the components and the joint word are
realized through the segment's own presents. -/
theorem joint_segment_partition {a c : ℝ} {p : ℝ → V₁ × V₂}
    (hp : (pairDyn D₁ D₂ π₁ π₂ C).L.Adm a c p) {bs : List ℝ} (h : AscL a bs) (he : endL a bs = c) :
    cPair (common (constWord (fun t => π₁ (p t).1) bs) (constWord (fun t => π₂ (p t).2) bs)) =
        constWord (fun t => (π₁ (p t).1, π₂ (p t).2)) bs ∧
      Align (π₁ (p a).1) (π₂ (p a).2) (π₁ (p c).1) (π₂ (p c).2)
        (pieces a (constWord (fun t => π₁ (p t).1) bs)) (pieces a (constWord (fun t => π₂ (p t).2) bs))
        (pieces a (constWord (fun t => (π₁ (p t).1, π₂ (p t).2)) bs)) ∧
      JCompat C (pieces a (constWord (fun t => (π₁ (p t).1, π₂ (p t).2)) bs)) ∧
      Realizes D₁ π₁ (pieces a (constWord (fun t => π₁ (p t).1) bs)) (p a).1 (p c).1 ∧
      Realizes D₂ π₂ (pieces a (constWord (fun t => π₂ (p t).2) bs)) (p a).2 (p c).2 ∧
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂)
        (pieces a (constWord (fun t => (π₁ (p t).1, π₂ (p t).2)) bs))
        ((p a).1, (p a).2) ((p c).1, (p c).2) := by
  have hac : a ≤ c := le_trans (ascL_le_endL h) (le_of_eq he)
  have r₁ := (segment_partition_run (D := D₁) (π := π₁) (p := fun t => (p t).1) hp.1 h he).1
  have r₂ := (segment_partition_run (D := D₂) (π := π₂) (p := fun t => (p t).2) hp.2.1 h he).1
  have hA₁ : Asc a (constWord (fun t => π₁ (p t).1) bs) := by
    show AscL a (cuts (constWord (fun t => π₁ (p t).1) bs))
    rw [cuts_constWord]
    exact h
  have hA₂ : Asc a (constWord (fun t => π₂ (p t).2) bs) := by
    show AscL a (cuts (constWord (fun t => π₂ (p t).2) bs))
    rw [cuts_constWord]
    exact h
  have hcuts : cuts (constWord (fun t => π₁ (p t).1) bs) = cuts (constWord (fun t => π₂ (p t).2) bs) := by
    rw [cuts_constWord, cuts_constWord]
  have hE : endT a (constWord (fun t => π₁ (p t).1) bs) = c := by
    show endL a (cuts (constWord (fun t => π₁ (p t).1) bs)) = c
    rw [cuts_constWord]
    exact he
  have hP : PCompat C a (constWord (fun t => π₁ (p t).1) bs) (constWord (fun t => π₂ (p t).2) bs) :=
    pcompat_of_carriers (segment_carries (D := D₁) (π := π₁) (p := fun t => (p t).1) hp.1 (le_refl a) h he)
      (segment_carries (D := D₂) (π := π₂) (p := fun t => (p t).2) hp.2.1 (le_refl a) h he)
      (fun t h1 h2 => hp.2.2 t h1 (by rw [hE] at h2; exact h2))
  obtain ⟨-, -, hal, hjc, hJ⟩ :=
    common_assemble_same_cuts hA₁ hA₂ hcuts r₁ r₂ hP (hp.2.2 a (le_refl a) hac)
  have ec := cPair_common_const (fun t => π₁ (p t).1) (fun t => π₂ (p t).2) bs
  rw [ec] at hal hjc hJ
  exact ⟨ec, hal, hjc, r₁, r₂, hJ⟩

end JointSegment

end

end ASIMath.Dynamics.TimeSubdivision
