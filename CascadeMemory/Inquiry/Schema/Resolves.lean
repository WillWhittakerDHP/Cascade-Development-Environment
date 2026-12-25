import Inquiry.Countermodels
import Cascade.Observation

/-!
# Observation schemas and `Resolves`

An observation schema (`Inquiry.Obs`) is a *relation* between admissible worlds and outcomes (`Inquiry.Obs.Predicts`):
a world can predict several outcomes or none.  The observation of `Cascade.Observation.Resolves` is a *function*.

`Rel` compares the two for any admissibility predicate, any relation of worlds and outcomes, and any answer function.
Semantic `allResolve` says that the question resolves on the worlds that predict something, through *every* function
that selects a predicted outcome (`Rel.allResolve_iff_selections`); one such function is not enough
(`Examples.SeparatingWitnesses.witness_c`).  It is `Resolves` on the whole admissible family when
every admissible world predicts exactly one outcome (`Rel.allResolve_iff_resolves_of_exact`), and not in general
(`Examples.SeparatingWitnesses.witness_a`, `Limits.resolves_covers_not_answered`).

For an input `I`, a question `q` and a schema `m`, `Inquiry.Field I q m` is by definition `Rel.Fld (Admissible I)
(m.Predicts I) (answerOf I q)`, so the theorems of `Rel` apply to the statements of `Inquiry.analysis_sound` as they
stand, and through it to the computed flags (`allResolve_flag_iff_selections`, `covers_flag_iff_image`).
-/

namespace Cascade.Inquiry.Schema.Bridge

open Cascade.Observation (Resolves)

namespace Rel

variable {W O A : Type} (Adm : W → Prop) (P : W → O → Prop) (ans : W → A)

/-- The answer–outcome field: some admissible world with answer `a` predicts `o`. -/
def Fld (a : A) (o : O) : Prop := ∃ w, Adm w ∧ ans w = a ∧ P w o

/-- Semantic `allResolve`: each outcome leaves at most one answer. -/
def AllResolve : Prop := ∀ o a a', Fld Adm P ans a o → Fld Adm P ans a' o → a = a'

/-- Semantic `covers`: every answer taken on an admissible world is taken on one that predicts an outcome. -/
def Covers : Prop := ∀ a, (∃ w, Adm w ∧ ans w = a) → ∃ o, Fld Adm P ans a o

/-- The predicting subfamily: admissible worlds that predict some outcome. -/
def Dom : Set W := {w | Adm w ∧ ∃ o, P w o}

/-- A selection function: on every admissible predicting world it picks a predicted outcome
(unconstrained elsewhere). -/
def Selection (obs : W → O) : Prop := ∀ w, Adm w → (∃ o, P w o) → P w (obs w)

theorem allResolve_iff_selections :
    AllResolve Adm P ans ↔
      ∀ obs : W → O, Rel.Selection Adm P obs → Resolves (Dom Adm P) obs ans := by
  classical
  constructor
  · rintro h obs hsel w ⟨hw, hpw⟩ w' ⟨hw', hpw'⟩ he
    exact h (obs w) _ _ ⟨w, hw, rfl, hsel w hw hpw⟩ ⟨w', hw', rfl, he ▸ hsel w' hw' hpw'⟩
  · rintro h o a a' ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
    let obs : W → O := fun v =>
      if v = w ∨ v = w' then o else if hv : ∃ o', P v o' then hv.choose else o
    have hsel : Rel.Selection Adm P obs := by
      intro v _ hv
      by_cases h1 : v = w ∨ v = w'
      · simp only [obs, h1, ite_true]
        rcases h1 with rfl | rfl
        · exact hp
        · exact hp'
      · simp only [obs, h1, ite_false, hv, dite_true]
        exact hv.choose_spec
    refine h obs hsel w ⟨hw, o, hp⟩ w' ⟨hw', o, hp'⟩ ?_
    simp [obs]

theorem resolves_congr {Γ : Set W} {obs obs' : W → O} (h : ∀ w ∈ Γ, obs w = obs' w) :
    Resolves Γ obs ans ↔ Resolves Γ obs' ans := by
  constructor
  · intro hr w hw w' hw' he
    exact hr w hw w' hw' (by rw [h w hw, h w' hw', he])
  · intro hr w hw w' hw' he
    exact hr w hw w' hw' (by rw [← h w hw, ← h w' hw', he])

theorem allResolve_iff_resolves_of_exact (obs : W → O)
    (hsel : ∀ w, Adm w → P w (obs w)) (huniq : ∀ w, Adm w → ∀ o, P w o → o = obs w) :
    AllResolve Adm P ans ↔ Resolves {w | Adm w} obs ans := by
  have hDom : Dom Adm P = {w | Adm w} :=
    Set.ext fun w => ⟨fun h => h.1, fun h => ⟨h, obs w, hsel w h⟩⟩
  rw [Rel.allResolve_iff_selections, ← hDom]
  constructor
  · intro h; exact h obs fun w hw _ => hsel w hw
  · intro h obs' hsel'
    refine (resolves_congr ans fun w hw => ?_).mpr h
    exact huniq w hw.1 _ (hsel' w hw.1 hw.2)

theorem covers_iff_image :
    Covers Adm P ans ↔ ans '' {w | Adm w} = ans '' Dom Adm P := by
  constructor
  · intro h
    refine Set.Subset.antisymm ?_ (Set.image_mono fun w hw => hw.1)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨o, w', hw', he, hp⟩ := h (ans w) ⟨w, hw, rfl⟩
    exact ⟨w', ⟨hw', o, hp⟩, he⟩
  · intro h a ⟨w, hw, ha⟩
    have : a ∈ ans '' Dom Adm P := h ▸ ⟨w, hw, ha⟩
    obtain ⟨w', ⟨hw', o, hp⟩, he⟩ := this
    exact ⟨o, w', hw', he, hp⟩

theorem covers_of_total (ht : ∀ w, Adm w → ∃ o, P w o) : Covers Adm P ans := by
  rintro a ⟨w, hw, rfl⟩
  obtain ⟨o, ho⟩ := ht w hw
  exact ⟨o, w, hw, rfl, ho⟩

end Rel

/-! ## Schemas of an input -/

open Cascade _root_.Inquiry

/-- The predicting subfamily of a schema, over Cascade worlds. -/
abbrev PredDom (I : Input) (m : Obs) : Set World := Rel.Dom (Admissible I) (m.Predicts I)

/-- Selection functions for a schema. -/
abbrev Selection (I : Input) (m : Obs) (obs : World → Nat) : Prop :=
  Rel.Selection (Admissible I) (m.Predicts I) obs

theorem allResolve_flag_iff_selections {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question}
    {m : Obs} (hr : Ready I q m) {b : Option Nat} {base : Poss}
    (hbase : ∀ a, base.has a = true ↔ PossibleAns I q a)
    (hall : (analyzeObs σ I q m b base).allComputed = true) :
    (analyzeObs σ I q m b base).allResolve = true ↔
      ∀ obs : World → Nat, Selection I m obs → Resolves (PredDom I m) obs (answerOf I q) :=
  (analysis_sound hσ hr hbase hall).2.2.1.trans (Rel.allResolve_iff_selections _ _ _)

theorem covers_flag_iff_image {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question}
    {m : Obs} (hr : Ready I q m) {b : Option Nat} {base : Poss}
    (hbase : ∀ a, base.has a = true ↔ PossibleAns I q a)
    (hall : (analyzeObs σ I q m b base).allComputed = true) :
    (analyzeObs σ I q m b base).covers = true ↔
      answerOf I q '' {W | Admissible I W} = answerOf I q '' PredDom I m :=
  (analysis_sound hσ hr hbase hall).2.2.2.trans (Rel.covers_iff_image _ _ _)

end Cascade.Inquiry.Schema.Bridge
