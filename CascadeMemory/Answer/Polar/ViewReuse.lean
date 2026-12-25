import Cascade.Answer.View
import Inquiry.Basic

/-!
# When stored answers of the mention view may be reused

Take two inputs with one organization, neither with constraints or binding reports, and let every description of the
first have a candidate.  The answers to all questions of the mention fragment about the descriptions in `D` agree
exactly when every description of the second has a candidate and each description in `D` has the same candidates in
both, order and repetition aside (`reuse_iff`).  So the sufficient conditions of `semanticAnswer_reuse` are also
necessary for the questions about `D` together, up to order and repetition.  They are not for a single question: a
tautology about `d` keeps its answer when the candidates of `d` change (`reuse_without_same_candidates`).
-/

set_option autoImplicit false

namespace Cascade.Answer

open Cascade

private theorem possible_of_same {I J : Input} {q : Question} (hfI : freeFamily I = true) (hfJ : freeFamily J = true)
    (hgJ : globalGuard J = true) (hq : qfQ q = true) (ho : J.org = I.org)
    (hc : ∀ d ∈ menQ q, ∀ r ∈ I.candOf d, r ∈ J.candOf d) {a : Ans} : PossibleAns I q a → PossibleAns J q a := by
  classical
  rintro ⟨W, hW, rfl⟩
  rw [admissible_freeFamily_iff hfI] at hW
  let W' : World := ⟨fun d => if d ∈ menQ q then W.ref d else pick J d, fun _ => true, W.val⟩
  refine ⟨W', (admissible_freeFamily_iff hfJ W').2 ⟨fun d => ?_, fun _ _ _ _ => rfl⟩,
    answerOf_transfer ho q hq W W' (fun d hd => by simp [W', hd]) rfl⟩
  by_cases hd : d ∈ menQ q
  · simpa [W', hd] using hc d hd _ (hW.1 d)
  · simpa [W', hd] using pick_mem hgJ d

theorem reuse_iff {I J : Input} (D : Set ℕ) (hfI : freeFamily I = true) (hfJ : freeFamily J = true)
    (hgI : globalGuard I = true) (ho : J.org = I.org) :
    (∀ q, qfQ q = true → (∀ d ∈ menQ q, d ∈ D) → semanticAnswer J q = semanticAnswer I q) ↔
      globalGuard J = true ∧ ∀ d ∈ D, ∀ r, r ∈ J.candOf d ↔ r ∈ I.candOf d := by
  classical
  constructor
  · intro h
    have hgJ : globalGuard J = true := by
      by_contra hg
      have h1 := h ⟨.tt, .tt⟩ rfl (by simp [menQ, men])
      rw [semanticAnswer_guard_false (by simpa using hg)] at h1
      refine (semanticAnswer_noAdmissible_iff _ _).1 h1.symm ⟨⟨pick I, fun _ => true, fun _ _ => true⟩, ?_⟩
      exact (admissible_freeFamily_iff hfI _).2 ⟨pick_mem hgI, fun _ _ _ _ => rfl⟩
    refine ⟨hgJ, fun d hd r => ?_⟩
    let φ : Fml := r.elim (.not (.denotes (.d d))) (.refIs (.d d))
    have hφ (K : Input) (W : World) : fsem K W K.laws [] φ ↔ W.ref d = r := by
      cases r <;> simp [φ, fsem, Tm.eval]
    have key {K : Input} (hf : freeFamily K = true) (hg : globalGuard K = true) :
        PossibleAns K ⟨.tt, φ⟩ .yes ↔ r ∈ K.candOf d := by
      simp only [PossibleAns, answerOf, hφ, fsem, if_true]
      constructor
      · rintro ⟨W, hW, h⟩
        have : W.ref d = r := by by_contra hn; simp [hn] at h
        exact this ▸ hW.dom d
      · intro hr
        refine ⟨⟨Function.update (pick K) d r, fun _ => true, fun _ _ => true⟩,
          (admissible_freeFamily_iff hf _).2 ⟨fun x => ?_, fun _ _ _ _ => rfl⟩, by simp⟩
        by_cases hx : x = d
        · subst hx; simpa using hr
        · simpa [hx] using pick_mem hg x
    rw [← key hfJ hgJ, ← key hfI hgI, ← _root_.Inquiry.semanticAnswer_poss_has,
      ← _root_.Inquiry.semanticAnswer_poss_has,
      h ⟨.tt, φ⟩ (by cases r <;> rfl) (by cases r <;> simp [φ, menQ, men, tmDesc, hd])]
  · rintro ⟨hgJ, hc⟩ q hq hD
    have e : possSem J q = possSem I q := by
      have key (a) : PossibleAns J q a ↔ PossibleAns I q a :=
        ⟨possible_of_same hfJ hfI hgI hq ho.symm fun d hd r => (hc d (hD d hd) r).1,
          possible_of_same hfI hfJ hgJ hq ho fun d hd r => (hc d (hD d hd) r).2⟩
      unfold possSem; congr 1 <;> exact decide_eq_decide.2 (key _)
    rw [semanticAnswer, semanticAnswer, e]

theorem reuse_without_same_candidates :
    let I (c : Option ℕ) : Input := ⟨1, [[c]], ⟨0, ⟨(·.elim0), (·.elim0), []⟩, (·.elim0)⟩, [], [], [], []⟩
    let q : Question := ⟨.tt, .or (.denotes (.d 0)) (.not (.denotes (.d 0)))⟩
    (I none).candOf 0 ≠ (I (some 0)).candOf 0 ∧ semanticAnswer (I none) q = semanticAnswer (I (some 0)) q := by
  intro I q
  have key (c) : semanticAnswer (I c) q = .determined .yes := by
    have ans (W : World) : answerOf (I c) q W = .yes := by simp [answerOf, q, fsem]
    have adm : ∃ W, Admissible (I c) W :=
      ⟨⟨pick (I c), fun _ => true, fun _ _ => true⟩,
        (admissible_freeFamily_iff rfl _).2 ⟨pick_mem rfl, fun _ _ _ _ => rfl⟩⟩
    simp [semanticAnswer, possSem, PossibleAns, ans, adm, Verdict.ofPoss]
  exact ⟨by decide, (key _).trans (key _).symm⟩

end Cascade.Answer
