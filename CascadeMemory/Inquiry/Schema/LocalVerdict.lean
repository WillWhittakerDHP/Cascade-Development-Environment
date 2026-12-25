import CascadeMemory.FinHigraph.Descendants.Cyclic
import Cascade.Alternatives
import Inquiry.Locality
import Organization.Supplier

/-!
# Soundness of the local procedure

A verdict of the local procedure is the semantic answer for every input, question and part, cyclic containment
included (`localVerdict_sound`).  The ground constraints state the possible answers (`ground2_iff_possibleAns`), and a
completed local run on a separated part finds exactly these when some interpretation is admissible
(`localRun_poss_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema
open Cascade _root_.Inquiry Cascade.Frontier Cascade.G Cascade.Frontier.Problem

theorem ground2_iff_possibleAns (I : Input) (q : Question) (vs : List GV) (hvs : ∀ u ∈ I.allVars2 q, u ∈ vs)
    (a : Ans) : (∃ w, (∀ u ∈ vs, w u ∈ I.gdom u) ∧ (∀ c ∈ I.constraintsG2 q, c.eval w = true) ∧ w .ans = a.code) ↔
      PossibleAns I q a := by
  rw [Organization.Supplier.constraintsG2_eq, Organization.Supplier.gdom_eq]
  rw [Organization.Supplier.allVars2_eq] at hvs
  rw [Supplied.ground2_iff_semantic I.toA _ (FinHigraph.Descendants.decider_decides I.org) q vs hvs a,
    ← possSem_has, ← Reference.possSemA_has]
  have h := Organization.Atoms.semanticAnswer_eq I q
  have h' : possSem I q = Reference.possSemA I.org.atoms I.toA q := by
    rw [← Cascade.Alternatives.toPoss_ofPoss (possSem I q),
      ← Cascade.Alternatives.toPoss_ofPoss (Reference.possSemA _ _ q)]
    exact congrArg _ h
  rw [h']

theorem localProblemOn_poss_iff (I : Input) (q : Question) (P : GV → Bool)
    (hs : sepOK I q P = true) (hne : ∃ W, Admissible I W) (vs : List GV)
    (hcov : ∀ u ∈ (I.allVars2 q).filter P, u ∈ vs) (hP : ∀ u ∈ vs, P u = true)
    {pos lastPos : GV → Nat} (hpos : (localProblemOn I q P vs).PosOK pos lastPos)
    {b F S ops mx} (h : (localProblemOn I q P vs).run pos lastPos b = .done F S ops mx) (a : Ans) :
    (Reference.possOf F S).has a = true ↔ PossibleAns I q a := by
  classical
  obtain ⟨hsep, hans⟩ := separated_of_sepOK I hs
  have hansA : GV.ans ∈ I.allVars2 q := by simp [Input.allVars2]
  have hansv : GV.ans ∈ (localProblemOn I q P vs).vars :=
    hcov _ (List.mem_filter.mpr ⟨hansA, hans⟩)
  rw [Reference.possOf_has hpos h rfl hansv a]
  rw [← ground2_iff_possibleAns I q (I.allVars2 q) (fun u hu => hu) a]
  have hsplit := sol_split (I.allVars2 q) I.gdom (I.constraintsG2 q) P hsep .ans hans a.code
  simp only [Sol] at hsplit
  have hout : ∃ w, (∀ u ∈ (I.allVars2 q).filter (fun u => !P u), w u ∈ I.gdom u) ∧
      ∀ c ∈ (I.constraintsG2 q).filter (fun c => !inside P c), c.eval w = true := by
    obtain ⟨W, hW⟩ := hne
    obtain ⟨w, hd, hcs, _⟩ := (ground2_iff_possibleAns I q (I.allVars2 q) (fun u hu => hu)
      (answerOf I q W)).mpr ⟨W, hW, rfl⟩
    exact ⟨w, fun u hu => hd u (List.mem_filter.mp hu).1,
      fun c hc' => hcs c (List.mem_filter.mp hc').1⟩
  constructor
  · rintro ⟨w, hd, hcs, hk⟩
    obtain ⟨w', ⟨h1, h2⟩, h3⟩ :=
      hsplit.mpr ⟨⟨w, ⟨fun u hu => hd u (hcov u hu), hcs⟩, hk⟩, hout⟩
    exact ⟨w', h1, h2, h3⟩
  · rintro ⟨w0, h1, h2, h3⟩
    obtain ⟨⟨w, ⟨hd, hcs⟩, hk⟩, _⟩ := hsplit.mp ⟨w0, ⟨h1, h2⟩, h3⟩
    let w' : GV → Nat := fun u => if u ∈ I.allVars2 q then w u else (I.gdom u).headD 0
    have hag : ∀ c ∈ (I.constraintsG2 q).filter (inside P), c.eval w' = c.eval w := fun c hc' =>
      eval_congr c (fun u hu => by
        simp [w', allVars2_cover I q c (List.mem_filter.mp hc').1 u hu])
    refine ⟨w', fun u hu => ?_, fun c hc' => (hag c hc').trans (hcs c hc'), by simp [w', hansA, hk]⟩
    by_cases hA : u ∈ I.allVars2 q
    · simp only [w', hA, if_true]
      exact hd u (List.mem_filter.mpr ⟨hA, hP u hu⟩)
    · simp only [w', hA, if_false]
      have := gdom_ne_nil_of_not_mem I q hA
      cases e : I.gdom u with
      | nil => exact absurd e this
      | cons x l => show _ ∈ I.gdom u; rw [e]; simp [List.headD]

theorem localRun_poss_iff (I : Input) (q : Question) (P : GV → Bool)
    (hs : sepOK I q P = true) (hne : ∃ W, Admissible I W) {b F S ops mx}
    (h : localRun I q P b = .done F S ops mx) (a : Ans) :
    (Reference.possOf F S).has a = true ↔ PossibleAns I q a := by
  unfold localRun at h
  simp only at h
  split at h
  · rename_i hfast
    simp only [Bool.and_eq_true, List.all_eq_true] at hfast
    obtain ⟨hf, hP⟩ := hfast
    refine localProblemOn_poss_iff I q P hs hne _ (fastOK_cover hf) hP ?_ h a
    apply posOK_of_fastOK hf
    intro c hc' u hu
    have hm := List.mem_filter.mp hc'
    exact List.mem_filter.mpr ⟨allVars2_cover I q c hm.1 u hu, List.all_eq_true.mp hm.2 u hu⟩
  · refine localProblemOn_poss_iff I q P hs hne _ (fun u hu => List.mem_dedup.mpr hu)
      (fun u hu => (List.mem_filter.mp (List.mem_dedup.mp hu)).2) ?_ h a
    apply posOK_slow _ (List.nodup_dedup _)
    intro c hc' u hu
    have hm := List.mem_filter.mp hc'
    exact List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨allVars2_cover I q c hm.1 u hu, List.all_eq_true.mp hm.2 u hu⟩)

theorem localVerdict_sound {I : Input} {q : Question} {P : GV → Bool} {b : Option ℕ} {v : Verdict}
    (h : localVerdict I q P b = some (.verdict v)) : v = semanticAnswer I q := by
  unfold localVerdict at h
  split_ifs at h with hs
  split at h
  · rename_i v0 e
    have hg := FinHigraph.Descendants.runPolar_sound e
    split_ifs at h with h0
    · cases h
      exact ((semanticAnswer_noAdmissible_iff I q).2 ((guard_noAdmissible_iff I).1 (hg.symm.trans h0))).symm
    · have hne : ∃ W, Admissible I W := by_contra fun hn => h0 (hg.trans ((guard_noAdmissible_iff I).2 hn))
      split at h <;> cases h
      rename_i F S _ _ er
      have key a := Bool.eq_iff_iff.2 ((localRun_poss_iff I q P hs hne er a).trans (possSem_has I q a).symm)
      have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
      rw [semanticAnswer]
      congr 1
      cases h' : Reference.possOf F S; cases h'' : possSem I q
      simp_all [Poss.has]
  · rename_i hn
    exact absurd (Option.some.inj h) (hn v)

end Cascade.Inquiry.Schema
