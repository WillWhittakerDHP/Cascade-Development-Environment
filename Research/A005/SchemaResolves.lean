import Inquiry.Countermodels
import Cascade.Observation

/-!
# A005 — Book II observation schemas against Book I's `Resolves`

A Book II schema (`Inquiry.Obs`) is a *relation* between admissible worlds and outcomes
(`Inquiry.Obs.Predicts`); Book I's observation (`Cascade.Observation.Resolves`) is a *function*.

* Abstract layer (`SchemaBridge.Rel`): any admissibility predicate, any world–outcome relation,
  any answer function.
* Cascade instance (`SchemaBridge`): `Inquiry.Field I q m a o` is definitionally the abstract
  field with `Adm := Admissible I`, `P := m.Predicts I`, `ans := answerOf I q`; the abstract
  theorems specialise, and the executable flag (via `Inquiry.analysis_sound`) is attached.
* Witnesses (`SchemaBridge.Witness`): concrete Cascade inputs from `Inquiry.Examples`.

Book I's `Resolves` is used as is (M := Cascade.World, O := ℕ, A := Cascade.Ans).
-/

namespace SchemaBridge

open Cascade.Observation (Resolves)

namespace Rel

variable {W O A : Type} (Adm : W → Prop) (P : W → O → Prop) (ans : W → A)

/-- Abstract answer–outcome field. -/
def Fld (a : A) (o : O) : Prop := ∃ w, Adm w ∧ ans w = a ∧ P w o

/-- Semantic `allResolve`. -/
def AllResolve : Prop := ∀ o a a', Fld Adm P ans a o → Fld Adm P ans a' o → a = a'

/-- Semantic `covers`. -/
def Covers : Prop := ∀ a, (∃ w, Adm w ∧ ans w = a) → ∃ o, Fld Adm P ans a o

/-- The predicting subfamily: admissible worlds that predict some outcome. -/
def Dom : Set W := {w | Adm w ∧ ∃ o, P w o}

/-- A selection function: on every admissible predicting world it picks a predicted outcome
(unconstrained elsewhere). -/
def Selection (obs : W → O) : Prop := ∀ w, Adm w → (∃ o, P w o) → P w (obs w)

/-- **(1) Bridge.**  Semantic `allResolve` holds iff the question resolves (Book I) on the
predicting subfamily through *every* selection function. -/
theorem allResolve_iff_selections :
    AllResolve Adm P ans ↔
      ∀ obs : W → O, Selection Adm P obs → Resolves (Dom Adm P) obs ans := by
  classical
  constructor
  · rintro h obs hsel w ⟨hw, hpw⟩ w' ⟨hw', hpw'⟩ he
    exact h (obs w) _ _ ⟨w, hw, rfl, hsel w hw hpw⟩ ⟨w', hw', rfl, he ▸ hsel w' hw' hpw'⟩
  · rintro h o a a' ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
    let obs : W → O := fun v =>
      if v = w ∨ v = w' then o else if hv : ∃ o', P v o' then hv.choose else o
    have hsel : Selection Adm P obs := by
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

/-- Resolving depends only on the observation's values on the family. -/
theorem resolves_congr {Γ : Set W} {obs obs' : W → O} (h : ∀ w ∈ Γ, obs w = obs' w) :
    Resolves Γ obs ans ↔ Resolves Γ obs' ans := by
  constructor
  · intro hr w hw w' hw' he
    exact hr w hw w' hw' (by rw [h w hw, h w' hw', he])
  · intro hr w hw w' hw' he
    exact hr w hw w' hw' (by rw [← h w hw, ← h w' hw', he])

/-- **(2) Exclusive and exhaustive schemas.**  If `obs` gives, at every admissible world, the
unique outcome it predicts, then `allResolve` is Book I's `Resolves` on the whole admissible
family through `obs`.  (Corollary of (1).) -/
theorem allResolve_iff_resolves_of_exact (obs : W → O)
    (hsel : ∀ w, Adm w → P w (obs w)) (huniq : ∀ w, Adm w → ∀ o, P w o → o = obs w) :
    AllResolve Adm P ans ↔ Resolves {w | Adm w} obs ans := by
  have hDom : Dom Adm P = {w | Adm w} :=
    Set.ext fun w => ⟨fun h => h.1, fun h => ⟨h, obs w, hsel w h⟩⟩
  rw [allResolve_iff_selections, ← hDom]
  constructor
  · intro h; exact h obs fun w hw _ => hsel w hw
  · intro h obs' hsel'
    refine (resolves_congr ans fun w hw => ?_).mpr h
    exact huniq w hw.1 _ (hsel' w hw.1 hw.2)

/-- (2) with the `∃!` hypothesis: the canonical "unique predicted outcome" observation. -/
theorem allResolve_iff_resolves_of_existsUnique [Inhabited O]
    (h : ∀ w, Adm w → ∃! o, P w o) :
    AllResolve Adm P ans ↔
      Resolves {w | Adm w}
        (fun w => by classical exact if hw : ∃ o, P w o then hw.choose else default) ans := by
  classical
  apply allResolve_iff_resolves_of_exact
  · intro w hw
    have hex : ∃ o, P w o := (h w hw).exists
    simp only [hex, dite_true]; exact hex.choose_spec
  · intro w hw o ho
    have hex : ∃ o, P w o := ⟨o, ho⟩
    simp only [hex, dite_true]
    exact (h w hw).unique ho hex.choose_spec

/-- **(4) `covers` in Book I terms**: every answer taken on the admissible family is taken on
the predicting subfamily (the reverse inclusion is trivial, so the images are equal). -/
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

/-- A total schema covers. -/
theorem covers_of_total (ht : ∀ w, Adm w → ∃ o, P w o) : Covers Adm P ans := by
  rintro a ⟨w, hw, rfl⟩
  obtain ⟨o, ho⟩ := ht w hw
  exact ⟨o, w, hw, rfl, ho⟩

end Rel

/-! ## Cascade instance -/

open Cascade Inquiry

/-- The predicting subfamily of a schema, over Cascade worlds. -/
abbrev PredDom (I : Input) (m : Obs) : Set World := Rel.Dom (Admissible I) (m.Predicts I)

/-- Selection functions for a schema. -/
abbrev Selection (I : Input) (m : Obs) (obs : World → Nat) : Prop :=
  Rel.Selection (Admissible I) (m.Predicts I) obs

theorem field_iff_fld (I : Input) (q : Question) (m : Obs) (a : Ans) (o : Nat) :
    Inquiry.Field I q m a o ↔ Rel.Fld (Admissible I) (m.Predicts I) (answerOf I q) a o := Iff.rfl

/-- **(1), Cascade.**  The semantic `allResolve` statement of `Inquiry.analysis_sound` holds iff
for every selection function the question resolves (Book I) on the predicting subfamily. -/
theorem allResolve_iff_selections (I : Input) (q : Question) (m : Obs) :
    (∀ o a a', Inquiry.Field I q m a o → Inquiry.Field I q m a' o → a = a') ↔
      ∀ obs : World → Nat, Selection I m obs → Resolves (PredDom I m) obs (answerOf I q) :=
  Rel.allResolve_iff_selections _ _ _

/-- **(2), Cascade.**  If every admissible world predicts exactly the outcome `obs W`, semantic
`allResolve` is Book I's `Resolves` on the admissible family through `obs`. -/
theorem allResolve_iff_resolves_of_exact (I : Input) (q : Question) (m : Obs) (obs : World → Nat)
    (hsel : ∀ W, Admissible I W → m.Predicts I W (obs W))
    (huniq : ∀ W, Admissible I W → ∀ o, m.Predicts I W o → o = obs W) :
    (∀ o a a', Inquiry.Field I q m a o → Inquiry.Field I q m a' o → a = a') ↔
      Resolves {W | Admissible I W} obs (answerOf I q) :=
  Rel.allResolve_iff_resolves_of_exact _ _ _ obs hsel huniq

/-- (2), Cascade, `∃!` form. -/
theorem allResolve_iff_resolves_of_existsUnique (I : Input) (q : Question) (m : Obs)
    (h : ∀ W, Admissible I W → ∃! o, m.Predicts I W o) :
    (∀ o a a', Inquiry.Field I q m a o → Inquiry.Field I q m a' o → a = a') ↔
      Resolves {W | Admissible I W}
        (fun W => by classical exact if hw : ∃ o, m.Predicts I W o then hw.choose else 0)
        (answerOf I q) :=
  Rel.allResolve_iff_resolves_of_existsUnique _ _ _ h

/-- **The executable flag**, through `Inquiry.analysis_sound`: under its hypotheses the computed
`allResolve` flag is `true` iff every selection resolves on the predicting subfamily. -/
theorem allResolve_flag_iff_selections {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question}
    {m : Obs} (hr : Ready I q m) {b : Option Nat} {base : Poss}
    (hbase : ∀ a, base.has a = true ↔ PossibleAns I q a)
    (hall : (analyzeObs σ I q m b base).allComputed = true) :
    (analyzeObs σ I q m b base).allResolve = true ↔
      ∀ obs : World → Nat, Selection I m obs → Resolves (PredDom I m) obs (answerOf I q) :=
  (analysis_sound hσ hr hbase hall).2.2.1.trans (allResolve_iff_selections I q m)

/-- **(4), Cascade.**  Semantic `covers` iff the predicting subfamily realises every answer the
admissible family does. -/
theorem covers_iff_image (I : Input) (q : Question) (m : Obs) :
    (∀ a, PossibleAns I q a → ∃ o, Inquiry.Field I q m a o) ↔
      answerOf I q '' {W | Admissible I W} = answerOf I q '' PredDom I m :=
  Rel.covers_iff_image _ _ _

theorem covers_flag_iff_image {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question}
    {m : Obs} (hr : Ready I q m) {b : Option Nat} {base : Poss}
    (hbase : ∀ a, base.has a = true ↔ PossibleAns I q a)
    (hall : (analyzeObs σ I q m b base).allComputed = true) :
    (analyzeObs σ I q m b base).covers = true ↔
      answerOf I q '' {W | Admissible I W} = answerOf I q '' PredDom I m :=
  (analysis_sound hσ hr hbase hall).2.2.2.trans (covers_iff_image I q m)

end SchemaBridge
