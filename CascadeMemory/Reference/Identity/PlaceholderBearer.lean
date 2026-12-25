import CascadeMemory.Reference.Identity.JointReference

/-!
# A placeholder for a bearer that no list names

`I.addCandidate d (some t)`, with `t` in no candidate list, lets `d` denote an existing bearer that no list names.

* The addition can reopen a question that does not mention `d`, through a constraint, a report on a bearer that two
  descriptions share, or the existence that reference carries (`placeholder_reopens`).
* Without constraints and reports, and if no description lacks candidates, two different descriptions take all pairs
  of their candidates (`refPairs_eq_prod`).
* A strict report about `d`, with no constraint and no other report, leaves every listed bearer possible for `d` and
  gives it the attribute, and `d` cannot denote nothing.  The same report about a bearer that is not a candidate of
  `d` leaves every candidate of `d` possible, `none` included, and each bearer among them with or without the
  attribute (`strict_report_on_bearer_or_place`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.PlaceholderBearer

open Cascade.Answer JointReference

theorem placeholder_reopens (A : Atoms) :
    let Γ (I : InputA) : Set World := {W | AdmissibleA A I W}
    let reopens (I : InputA) (φ : Fml) (a : Ans) : Prop :=
      Field.Determined (Γ I) (answerOfA A I ⟨.tt, φ⟩) a ∧
        Field.Underdetermined (Γ (I.addCandidate 0 (some 2))) (answerOfA A (I.addCandidate 0 (some 2)) ⟨.tt, φ⟩)
    reopens ⟨2, [[some 0], [some 0, some 1]], [], [], [.or (.not (.refIs (.d 0) 0)) (.refIs (.d 1) 0)], []⟩
        (.refIs (.d 1) 1) .no ∧
      reopens ⟨2, [[some 0], [some 0]], [⟨0, 0, 0, true⟩], [(0, .strict)], [], []⟩ (.attrIs 0 (.d 1) true) .yes ∧
      reopens ⟨1, [[some 0]], [], [], [], []⟩ (.exists_ 0) .yes := by
  intro Γ reopens
  let V (l : List (Option ℕ)) (e v : ℕ → Bool) : World := ⟨fun d => l.getD d none, e, fun _ => v⟩
  have key {I φ a} (W₀ W₂ : World) (h₀ : AdmissibleA A I W₀) (h : ∀ W ∈ Γ I, answerOfA A I ⟨.tt, φ⟩ W = a)
      (h₂ : AdmissibleA A (I.addCandidate 0 (some 2)) W₂) (hne : answerOfA A I ⟨.tt, φ⟩ W₂ ≠ a) : reopens I φ a :=
    ⟨⟨⟨W₀, h₀⟩, h⟩, W₀, admissibleA_addCandidate 0 _ h₀, W₂, h₂, fun e => hne (e.symm.trans (h W₀ h₀))⟩
  refine ⟨key (V [some 0, some 0] (fun _ => true) fun _ => true) (V [some 2, some 1] (fun _ => true) fun _ => true)
      ⟨?_, ?_, ?_, ?_⟩ (fun W hW => ?_) ⟨?_, ?_, ?_, ?_⟩ ?_,
    key (V [some 0, some 0] (fun _ => true) fun _ => true) (V [some 2, some 0] (fun _ => true) (· == 2))
      ⟨?_, ?_, ?_, ?_⟩ (fun W hW => ?_) ⟨?_, ?_, ?_, ?_⟩ ?_,
    key (V [some 0] (fun _ => true) fun _ => true) (V [some 2] (· == 2) fun _ => true)
      ⟨?_, ?_, ?_, ?_⟩ (fun W hW => ?_) ⟨?_, ?_, ?_, ?_⟩ ?_⟩
  case refine_5 | refine_15 | refine_25 =>
    have h₀ := hW.dom 0
    have h₁ := hW.dom 1
    have he := hW.exist 0 0
    have hc := hW.cons
    have hr := hW.rep
    simp_all [InputA.candOf, InputA.policyOf, fsemA, answerOfA, Tm.eval, reportHolds]
  all_goals first
    | (rintro (_ | _ | d) <;> simp [V, InputA.candOf, InputA.addCandidate]; done)
    | simp [V, InputA.addCandidate, InputA.policyOf, fsemA, answerOfA, Tm.eval, reportHolds]

theorem refPairs_eq_prod {A : Atoms} {I : InputA} {d e : ℕ} (hde : d ≠ e) (hc : I.constraints = [])
    (hr : I.reports = []) (hne : ∀ k, I.candOf k ≠ []) :
    refPairs A I d e = {o | o ∈ I.candOf d} ×ˢ {o | o ∈ I.candOf e} := by
  ext ⟨o, o'⟩
  refine ⟨fun ⟨W, hW, h⟩ => by cases h; exact ⟨hW.dom d, hW.dom e⟩, fun ⟨h, h'⟩ =>
    ⟨_, (admissible_free hc hr (fun k => if k = d then o else if k = e then o' else (I.candOf k).head (hne k))
      fun _ _ => false).2 fun k => ?_, by simp [hde.symm]⟩⟩
  split_ifs with h1 h2
  exacts [h1 ▸ h, h2 ▸ h', List.head_mem _]

/-- Description 0 has the candidates `c` and description 1 is the place `p`.  One strict report says of description `r`
that it has attribute `a`. -/
def observed (c : List (Option ℕ)) (p a r : ℕ) : InputA := ⟨2, [c, [some p]], [⟨0, r, a, true⟩], [(0, .strict)], [], []⟩

theorem strict_report_on_bearer_or_place (A : Atoms) (c : List (Option ℕ)) (p a : ℕ) (hp : some p ∉ c) :
    let bearer (W : World) : Option ℕ × Prop := (W.ref 0, ∃ b, W.ref 0 = some b ∧ W.val a b = true)
    Field {W | AdmissibleA A (observed c p a 0) W} bearer = {x | x.1 ∈ c ∧ x.1 ≠ none ∧ x.2} ∧
      Field {W | AdmissibleA A (observed c p a 1) W} bearer = {x | x.1 ∈ c ∧ (x.1 = none → ¬ x.2)} ∧
      ∀ W, AdmissibleA A (observed c p a 1) W → W.ref 1 = some p ∧ W.val a p = true := by
  intro bearer
  have adm {o : Option ℕ} {v : ℕ → Bool} {r} (ho : o ∈ c)
      (hr : reportHolds ⟨fun d => [o, some p].getD d none, fun _ => true, fun _ => v⟩ ⟨0, r, a, true⟩ .strict) :
      AdmissibleA A (observed c p a r) ⟨fun d => [o, some p].getD d none, fun _ => true, fun _ => v⟩ :=
    ⟨by rintro (_ | _ | d) <;> simp [observed, InputA.candOf, ho], fun _ _ _ _ => rfl, by simp [observed],
      by simpa [observed, InputA.policyOf] using hr⟩
  have dom {r W} (h : AdmissibleA A (observed c p a r) W) :
      W.ref 0 ∈ c ∧ W.ref 1 = some p ∧ reportHolds W ⟨0, r, a, true⟩ .strict :=
    ⟨by simpa [observed, InputA.candOf] using h.dom 0, by simpa [observed, InputA.candOf] using h.dom 1,
      by simpa [observed, InputA.policyOf] using h.rep ⟨0, r, a, true⟩ (by simp [observed])⟩
  refine ⟨Set.ext fun ⟨o, P⟩ => ⟨?_, ?_⟩, Set.ext fun ⟨o, P⟩ => ⟨?_, ?_⟩, fun W hW => ?_⟩
  · rintro ⟨W, hW, h⟩
    cases h
    obtain ⟨h, -, b, hb, hv⟩ := dom hW
    exact ⟨h, by simp [hb], b, hb, hv⟩
  · rintro ⟨h, hn, hP⟩
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hn
    exact ⟨_, adm (v := fun _ => true) h ⟨b, rfl, rfl⟩, by simpa [bearer] using hP⟩
  · rintro ⟨W, hW, h⟩
    cases h
    exact ⟨(dom hW).1, fun h => by simp [show W.ref 0 = none from h]⟩
  · classical
    rintro ⟨h, hP⟩
    refine ⟨_, adm (v := fun b => decide (b = p ∨ P)) h ⟨p, rfl, by simp⟩, ?_⟩
    cases o with
    | none => simpa [bearer] using hP
    | some b =>
      have : b ≠ p := fun e => hp (e ▸ h)
      simp [bearer, this]
  · obtain ⟨-, h, b, hb, hv⟩ := dom hW
    cases h.symm.trans hb
    exact ⟨h, hv⟩

end Cascade.Reference.Identity.PlaceholderBearer
