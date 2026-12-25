import CascadeMemory.Answer.Scope.Converse.Instances
import CascadeMemory.Support.Separation.Gluing

/-!
# Separated premises of a polar question

The relevance closure confines supports of the ground problem to the constraints inside a separated part
(`Cascade.Support.Separation.gluable_fix`).  Under the same hypotheses, and when the organization is acyclic, the
premises of the polar question whose ground forms are inside after the fixing are gluable in its catalogue of
constraints and reports (`gluable_polar`).  So they contain every support of every exclusion the semantic verdict
makes, no other premise is relevant, and they exclude the answers that all the premises exclude
(`Gluable.support_subset`, `Gluable.not_relevant`, `Gluable.excludes_iff`).  The candidate lists, existence, the laws
and the source policies are background here, not premises.
-/

set_option autoImplicit false

namespace Cascade.Answer.Polar.SeparatedPremises
open Cascade Cascade.Answer Cascade.Support Cascade.Support.Separation Cascade.Answer.Scope.Converse _root_.Inquiry

section Premises
variable (I : Input) (cs : List Fml) (rs : List Report)

theorem compile_premises (L : List Law) (env : List ℕ) (φ : Fml) :
    compile { I with constraints := cs, reports := rs } L env φ = compile I L env φ := by
  induction L, env, φ using compile.induct (I := I) <;> simp_all [compile] <;> first | rfl | (split <;> simp_all)

theorem mem_constraintsG2 (q : Question) (c : G) :
    c ∈ ({ I with constraints := cs, reports := rs } : Input).constraintsG2 q ↔
      c ∈ ({ I with constraints := [], reports := [] } : Input).constraintsG2 q ∨
        (∃ φ ∈ cs, compile I I.laws [] φ = c) ∨ ∃ r ∈ rs, I.reportG r = c := by
  have hb (cs rs) : ({ I with constraints := cs, reports := rs } : Input).chainParts q = I.chainParts q := by
    simp only [Input.chainParts, Input.bodyParts, compile_premises]
  have he (cs rs) : ({ I with constraints := cs, reports := rs } : Input).existList = I.existList := rfl
  have hr (cs rs) : ({ I with constraints := cs, reports := rs } : Input).reportG = I.reportG := rfl
  have hc (cs rs) : compile ({ I with constraints := cs, reports := rs } : Input) = compile I := by
    funext L env φ; exact compile_premises ..
  simp only [Input.constraintsG2, hb]
  split <;> simp only [Input.constraintsG, Input.restG, he, hr, hc, List.mem_cons, List.mem_append, List.mem_map,
    List.map_nil, List.not_mem_nil, or_false, or_assoc]

theorem mem_allVars2 {q : Question} (hc : ∀ φ ∈ cs, φ ∈ I.constraints) (hr : ∀ r ∈ rs, r ∈ I.reports) {u : GV}
    (hu : u ∈ ({ I with constraints := cs, reports := rs } : Input).allVars2 q) : u ∈ I.allVars2 q := by
  have h2 (c) (h : c ∈ ({ I with constraints := cs, reports := rs } : Input).constraintsG2 q) :
      c ∈ I.constraintsG2 q := by
    rw [mem_constraintsG2] at h
    refine (mem_constraintsG2 I I.constraints I.reports q c).2 (h.imp_right (Or.imp ?_ ?_))
    · exact fun ⟨φ, hφ, e⟩ => ⟨φ, hc φ hφ, e⟩
    · exact fun ⟨r, h, e⟩ => ⟨r, hr r h, e⟩
  have h1 (c) (h : c ∈ ({ I with constraints := cs, reports := rs } : Input).constraintsG q) :
      c ∈ I.constraintsG q := by
    simp only [Input.constraintsG, compile_premises, List.mem_cons, List.mem_append, List.mem_map] at h ⊢
    rcases h with h | (h | ⟨φ, h, e⟩) | ⟨r, h, e⟩
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr ⟨φ, hc φ h, e⟩))
    · exact .inr (.inr ⟨r, hr r h, e⟩)
  simp only [Input.allVars2, List.mem_cons, List.mem_append, List.mem_flatMap] at hu ⊢
  rcases hu with h | (⟨c, h, hu⟩ | ⟨c, h, hu⟩) | h
  · exact .inl h
  · exact .inr (.inl (.inl ⟨c, h2 c h, hu⟩))
  · exact .inr (.inl (.inr ⟨c, h1 c h, hu⟩))
  · exact .inr (.inr h)

end Premises

/-- The ground form of premise `i` of a polar question: its constraints compiled, then its reports. -/
def groundPremise (I : Input) (i : ℕ) : G :=
  (I.constraints.map (compile I I.laws []) ++ I.reports.map I.reportG)[i]?.getD .tt

theorem mem_ground_keep (a : PolarAsk) (K : ℕ → Bool) (c : G) :
    c ∈ (a.keepPremises K).I.constraintsG2 a.q ↔
      c ∈ (a.keepPremises fun _ => false).I.constraintsG2 a.q ∨
        ∃ i < a.premiseCount, K i = true ∧ groundPremise a.I i = c := by
  have h0 : (a.keepPremises fun _ => false).I = { a.I with constraints := [], reports := [] } := by
    have h (α) (n) (l : List α) : keepFrom (fun _ => false) n l = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (mem_keepFrom _ _).1 hx
    simp only [PolarAsk.keepPremises, h]
  rw [h0]
  refine (mem_constraintsG2 a.I _ _ a.q c).trans (or_congr_right ?_)
  simp only [mem_keepFrom]
  constructor
  · rintro (⟨_, ⟨i, hi, hK, rfl⟩, rfl⟩ | ⟨_, ⟨j, hj, hK, rfl⟩, rfl⟩)
    · exact ⟨i, by unfold PolarAsk.premiseCount; omega, by simpa using hK, by
        rw [groundPremise, List.getElem?_append_left (by simpa using hi)]; simp [hi]⟩
    · exact ⟨_, by unfold PolarAsk.premiseCount; omega, hK, by simp [groundPremise, hj]⟩
  · rintro ⟨i, hi, hK, rfl⟩
    by_cases h : i < a.I.constraints.length
    · exact .inl ⟨_, ⟨i, h, by simpa using hK, rfl⟩, by
        rw [groundPremise, List.getElem?_append_left (by simpa using h)]; simp [h]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      have hj : j < a.I.reports.length := by unfold PolarAsk.premiseCount at hi; omega
      exact .inr ⟨_, ⟨j, hj, hK, rfl⟩, by simp [groundPremise, hj]⟩

theorem gluable_polar (a : PolarAsk) (hac : a.I.org.H.acyclicCheck = true) {P : GV → Bool} {σ : Fixing}
    (hbool : ∀ u k, σ u = some k → a.I.gdom u = [0, 1] ∧ k ≤ 1)
    (hm : ∀ c ∈ a.I.constraintsG2 a.q, inside P (fixG σ c) = true → monoOK σ true c = true)
    (hsep : Separated P ((a.I.constraintsG2 a.q).map (fixG σ))) (hP : P .ans = true) (hσ : σ .ans = none)
    (hout : ReducedOutsideSat (a.I.allVars2 a.q) a.I.gdom (a.I.constraintsG2 a.q) P σ) :
    Gluable (polarFamCat.base a) (polarFamCat.prem a) (polarFamCat.ask a) {i | i < a.premiseCount}
      {i | inside P (fixG σ (groundPremise a.I i)) = true} := by
  have hg := gluable_fix _ _ _ P σ hbool (allVars2_cover a.I a.q) hm hsep .ans hP hσ hout
  have key (K : ℕ → Bool) (b : Ans) :
      (∃ W ∈ fam (polarFamCat.base a) (polarFamCat.prem a) {i | i < a.premiseCount ∧ K i = true},
        polarFamCat.ask a W = b) ↔
      ∃ w ∈ fam (base (a.I.allVars2 a.q) a.I.gdom) prem (cat ((a.keepPremises K).I.constraintsG2 a.q)),
        qv .ans w = b.code := by
    have h := (a.keepPremises K).I.ground2_iff_semantic a.q (a.I.allVars2 a.q)
      (fun u => mem_allVars2 a.I _ _ (fun _ h => keepFrom_sublist _ _ h) (fun _ h => keepFrom_sublist _ _ h)) hac b
    refine .trans (exists_congr fun W => and_congr (mem_fam_polar a K W) ?_)
      (h.symm.trans (exists_congr fun w => and_assoc.symm))
    change answerOf a.I a.q W = b ↔ answerOf (a.keepPremises K).I a.q W = b
    unfold answerOf
    rw [propext (fsem_keepPremises a K W _ [] a.q.presup), propext (fsem_keepPremises a K W _ [] a.q.body)]
    rfl
  intro S hS W hW
  let k (T : Set ℕ) (i : ℕ) : Bool := @decide (i ∈ T) (Classical.propDecidable _)
  have hk {T : Set ℕ} {i : ℕ} : k T i = true ↔ i ∈ T := @decide_eq_true_iff _ (Classical.propDecidable _)
  have hK {T : Set ℕ} (hT : T ⊆ S) : {i | i < a.premiseCount ∧ k T i = true} = T :=
    Set.ext fun i => ⟨fun h => hk.1 h.2, fun h => ⟨hS (hT h), hk.2 h⟩⟩
  obtain ⟨w, hw, hq⟩ := (key (k _) _).1 ⟨W, (hK Set.inter_subset_left).symm ▸ hW, rfl⟩
  have hsub : cat ((a.keepPremises (k S)).I.constraintsG2 a.q) ⊆ cat (a.I.constraintsG2 a.q) := fun c hc => by
    have := (mem_ground_keep a (fun _ => true) c).2
      (((mem_ground_keep ..).1 hc).imp_right fun ⟨i, hi, _, e⟩ => ⟨i, hi, rfl, e⟩)
    rwa [show a.keepPremises (fun _ => true) = a from polarCatalogue.keep_all a] at this
  obtain ⟨w', hw', hq'⟩ := hg _ hsub w ⟨hw.1, fun c ⟨hc, hin⟩ => hw.2 c ((mem_ground_keep ..).2
    (((mem_ground_keep ..).1 hc).imp_right fun ⟨i, hi, hiS, e⟩ => ⟨i, hi, hk.2 ⟨hk.1 hiS, by subst e; exact hin⟩, e⟩))⟩
  obtain ⟨W', hW', h'⟩ := (key (k S) _).2 ⟨w', hw', hq'.trans hq⟩
  exact ⟨W', hK subset_rfl ▸ hW', h'⟩

end Cascade.Answer.Polar.SeparatedPremises
