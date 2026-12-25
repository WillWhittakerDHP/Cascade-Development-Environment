import CascadeMemory.Support.Separation.Gluing

/-!
# Answers read from a separated block

`blockValues` is the set of values of an output variable over the solutions of the constraints inside a block, whether
or not the rest can be satisfied.  It contains every answer of the whole system and only shrinks when constraints are
added or the block grows (`blockValues_anti`).  For an output variable in the block, it is the set of answers of any
system that has the same inside constraints, is separated by the block and has a satisfiable outside
(`values_eq_blockValues`).  It is not a function of the solutions of the whole system: two systems without any can have
different block answers (`blockValues_not_of_solutions`).

One solution of the whole system makes the outside of every block satisfiable (`outsideSat_of_sol`).  On an input whose
containment is acyclic, once a question has a verdict other than `noAdmissible`, the outside is satisfiable for every
other question, also after a certified fixing (`reducedOutsideSat_of_answered`); and once one has the verdict
`noAdmissible`, all have (`Cascade.semanticAnswer_noAdmissible_iff`).  A satisfiable outside of one block gives that of
every larger block over the same constraints (`outsideSat_mono`), but not of every other block
(`Cascade.Support.Separation.Examples.outsideSat_depends_on_question`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Locality

open _root_.Inquiry G Support.Separation

/-- The values of `u0` over the solutions of the constraints inside `P`; the other constraints are ignored. -/
def blockValues (vs : List GV) (dom : GV → List ℕ) (cs : List G) (P : GV → Bool) (u0 : GV) : Set ℕ :=
  {k | ∃ w, Sol (vs.filter P) dom (cs.filter (inside P)) w ∧ w u0 = k}

variable {vs vs' : List GV} {dom : GV → List ℕ} {cs cs' : List G} {P P' : GV → Bool} {u0 : GV}

theorem blockValues_true : blockValues vs dom cs (fun _ => true) u0 = {k | ∃ w, Sol vs dom cs w ∧ w u0 = k} := by
  have : inside (fun _ => true) = fun _ => true := funext fun c => by simp [inside]
  simp [blockValues, this]

theorem blockValues_anti (hv : vs ⊆ vs') (hc : cs ⊆ cs') (hP : ∀ u, P u = true → P' u = true) :
    blockValues vs' dom cs' P' u0 ⊆ blockValues vs dom cs P u0 := by
  rintro _ ⟨w, ⟨hd, hw⟩, rfl⟩
  refine ⟨w, ⟨fun u hu => ?_, fun c hc' => ?_⟩, rfl⟩
  · rw [List.mem_filter] at hu
    exact hd u (List.mem_filter.2 ⟨hv hu.1, hP u hu.2⟩)
  · rw [List.mem_filter, inside, List.all_eq_true] at hc'
    exact hw c (List.mem_filter.2 ⟨hc hc'.1, List.all_eq_true.2 fun u hu => hP u (hc'.2 u hu)⟩)

theorem values_eq_blockValues (hsep : Separated P cs') (hin : ∀ c, inside P c = true → (c ∈ cs' ↔ c ∈ cs))
    (hu0 : P u0 = true) (hout : OutsideSat vs dom cs' P) :
    {k | ∃ w, Sol vs dom cs' w ∧ w u0 = k} = blockValues vs dom cs P u0 := by
  ext k
  have e (c : G) : c ∈ cs'.filter (inside P) ↔ c ∈ cs.filter (inside P) := by
    simp only [List.mem_filter]; exact and_congr_left (hin c)
  rw [Set.mem_ofPred_eq, sol_split vs dom cs' P hsep u0 hu0 k]
  refine (and_iff_left hout).trans ?_
  simp only [blockValues, Sol, e, Set.mem_ofPred_eq]

theorem blockValues_not_of_solutions :
    let bad : G := .and (.bit (.aux 0)) (.not (.bit (.aux 0)))
    let vs : List GV := [.ans, .aux 0]
    let dom : GV → List ℕ := fun _ => [0, 1]
    let P : GV → Bool := (· == .ans)
    (∀ w, ¬ Sol vs dom [.bit .ans, bad] w) ∧ (∀ w, ¬ Sol vs dom [.and (.bit .ans) bad] w) ∧
      Separated P [.bit .ans, bad] ∧ blockValues vs dom [.bit .ans, bad] P .ans = {1} ∧
      ∀ P' : GV → Bool, P' .ans = true → Separated P' [.and (.bit .ans) bad] →
        blockValues vs dom [.and (.bit .ans) bad] P' .ans = ∅ := by
  intro bad vs dom P
  refine ⟨fun w h => ?_, fun w h => ?_, ?_, ?_, fun P' h0 hs => ?_⟩
  · simpa [bad, eval] using h.2 bad (by simp)
  · simpa [bad, eval] using h.2 _ (List.mem_singleton_self _)
  · simp [Separated, bad, vars, P]
  · ext k
    constructor
    · rintro ⟨w, ⟨hd, hc⟩, rfl⟩
      have h1 := hd .ans (by decide)
      have h2 := hc (.bit .ans) (by simp [inside, vars, P])
      simp only [dom, List.mem_cons, List.not_mem_nil, or_false, eval, bne_iff_ne] at h1 h2
      exact h1.resolve_left h2
    · rintro rfl
      refine ⟨fun _ => 1, ⟨fun u _ => by simp [dom], fun c hc => ?_⟩, rfl⟩
      have : c = .bit .ans := by
        rw [List.mem_filter] at hc
        rcases List.mem_pair.1 hc.1 with rfl | rfl
        · rfl
        · exact absurd hc.2 (by decide)
      subst this; rfl
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨w, ⟨-, hc⟩, -⟩
    have hP : inside P' (.and (.bit .ans) bad) = true := by
      rcases hs _ (List.mem_singleton_self _) with h | h
      · exact List.all_eq_true.2 h
      · exact absurd (h .ans (by simp [vars])) (by simp [h0])
    simpa [bad, eval] using hc _ (List.mem_filter.2 ⟨List.mem_singleton_self _, hP⟩)

/-! ## Reusing the check of the outside -/

theorem outsideSat_mono (hP : ∀ u, P u = true → P' u = true) (h : OutsideSat vs dom cs P) :
    OutsideSat vs dom cs P' := by
  obtain ⟨w, hd, hc⟩ := h
  have hP' (u : GV) (h : P' u = false) : P u = false := by
    cases e : P u
    · rfl
    · rw [hP u e] at h; exact h
  refine ⟨w, fun u hu => ?_, fun c hc' => ?_⟩
  · simp only [List.mem_filter, Bool.not_eq_true'] at hu
    exact hd u (by simp [hu.1, hP' u hu.2])
  · simp only [List.mem_filter, inside, Bool.not_eq_true', List.all_eq_false] at hc'
    obtain ⟨h1, u, hu, h2⟩ := hc'
    refine hc c (List.mem_filter.2 ⟨h1, ?_⟩)
    simp only [inside, Bool.not_eq_true', List.all_eq_false]
    exact ⟨u, hu, by simp [hP' u (by simpa using h2)]⟩

theorem outsideSat_of_sol (h : ∃ w, Sol vs dom cs w) (P : GV → Bool) : OutsideSat vs dom cs P :=
  let ⟨w, hd, hc⟩ := h
  ⟨w, fun u hu => hd u (List.mem_filter.1 hu).1, fun c hc' => hc c (List.mem_filter.1 hc').1⟩

theorem reducedOutsideSat_of_answered {I : Input} {q q' : Question} {σ : Fixing}
    (hc : I.org.H.acyclicCheck = true) (h : semanticAnswer I q ≠ .noAdmissible) (hσ : FixOK I.gdom σ)
    (hm : ∀ c ∈ I.constraintsG2 q', monoOK σ true c = true) (P : GV → Bool) :
    ReducedOutsideSat (I.allVars2 q') I.gdom (I.constraintsG2 q') P σ := by
  obtain ⟨W, hW⟩ := not_not.1 (mt (semanticAnswer_noAdmissible_iff I q).2 h)
  obtain ⟨w, hd, hcs, -⟩ := (I.ground2_iff_semantic q' _ (fun _ hu => hu) hc _).2 ⟨W, hW, rfl⟩
  obtain ⟨w', hd', hcs'⟩ := (fix_sat_iff I.gdom _ _ σ hσ (allVars2_cover I q') hm).1 ⟨w, hd, hcs⟩
  exact ⟨w', fun u hu _ hu' => hd' u (List.mem_filter.2 ⟨hu, by simp [hu']⟩),
    fun c hc' _ => hcs' _ (List.mem_map_of_mem hc')⟩

end Cascade.Inquiry.Locality
