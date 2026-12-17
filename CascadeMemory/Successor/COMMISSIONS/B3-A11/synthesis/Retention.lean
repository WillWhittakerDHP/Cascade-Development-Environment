import COMMISSIONS.«B3-A10».histories.Revision
import Cascade.Observation
import Cascade.Agreement
import Research.Choice.Redescription

/-!
# B3-A11 · Retention — what must be kept for a declared class of later questions

Nothing here is adopted.  This module imports locked N-r2 (`Cascade.Observation`) and the returned
A10 module `Revision.lean` **unchanged, by its qualified identity** (A10's `Fut`, `le_fut`,
`fut_act`, `fut_mono`, `summary_suffices_iff` are used, not re-proved).  It is a **candidate Book I
development**: retention relative to a declared class of consumers, stated with Book I's `Resolves`.

**1. Book I already has the construction** (`answers`, `resolves_answers_iff`, `answers_coarsest`).
N-r2 Book I §6.2 defines a *question language* `obs : ι → M → α`, its **joint observation view**
`Cascade.Agreement.view` and agreement.  Here `answers` *is* that view (an abbreviation, not a new
definition).  What this module adds at that level is family-relative: the view resolves every question
of the language on a family and is resolved by every summary that resolves them all — Book I's
`restates_iff_coarsest` applied to the language.

**2. A09 and A10 at matching data are the same thing** (`a09_fut_eq_iff_a10_fut`).  A09's critic
defined a *function* — the future-answer map `fut q U` — and A10 a *relation* — future equivalence
`Fut act obs Ω`.  The managing review observed analytically that equality of A09 maps is A10's
relation with every operation allowed.  Here that is a theorem, with A09's definitions ported
verbatim (origin recorded below) and A10's imported unchanged; the scoped version for an operation
class `Ω` is `futMap_eq_iff`.  Both are instances of §1 with `Q` the admissible operation words
(`futMap_eq_answers`).

**3. Recursion is what operations add** (`agree_words_iff_fut`, `fut_respects`, `futMap_descends`,
`refines_futMap`).  A10's future equivalence is Book I agreement for the *word-closed* language
"the present answer after each admissible word".  That language is closed under prefixing an
operation, so every admissible operation **respects** the agreement and therefore **descends to the
views** — N-r2's own `Respects` and `respects_iff_descends`.  This is the sense in which the canonical
summary updates itself exactly.  Every exact self-updating summary answering the present question
refines it (the Nerode statement, A09 critic's `refines_fut`, here with Book I's `Resolves` on a family
closed under the operations).

**4. Mixtures** (`fut_union_iff`, `fut_union_of_commute`, `Mixed.separate_not_joint`,
`Mixed.summary_separate_not_joint`).  Sufficiency for two operation classes separately is not
sufficiency for their interleavings.  The exact criterion — the meet of the two separate equivalences
is future equivalence for `Ω₁ ∪ Ω₂` iff the meet is preserved by every operation — is close to
definitional (the independent critic's point: it is A10's greatest-post-fixed-point argument).  The
informative condition, added after that criticism, is `fut_union_of_commute`: if every `Ω₂` operation
commutes with every `Ω₁` operation and acts through the present answer (respects its kernel), then
retention for `Ω₁` alone already suffices for every interleaving.  The counterexample keeps two
presents alike under every word of either class and separates them by one interleaving; it violates
the kernel condition.  Its two operation classes act on one carrier, so it does not by itself model
physical change against change of information (the critic's repair: a product carrier).

**Scope: deterministic, total operations.**  `act : S → Op → S`.  For relational operations (A08's
`Sys`, A10's `Formation`) the retained record depends on a further semantic choice — may, must,
failures, bisimulation; see the critic's `Branch.may_equiv` and `Branch.must_separates`.

What this does not supply: a finite representation, an effective minimizer, a physical meaning for
the retained classes, or a probability model.  Those are different demands (see the synthesis).
-/

set_option autoImplicit false

namespace B3A11.Retention

open Cascade.Observation
open CascadeResearch.Revision
open EntryLedger (runOps Fut le_fut fut_mono)

/-! ## 1. Retention for a declared class of questions -/

section Class
variable {S Q O T : Type}

/-- **The canonical record for a class of questions**: every answer in the class.  This is N-r2's
joint observation view `Cascade.Agreement.view` (Book I §6.2), not a new construction. -/
abbrev answers (ask : Q → S → O) : S → Q → O := Cascade.Agreement.view ask

/-- A summary suffices for every question of the class exactly when it resolves the canonical
record. -/
theorem resolves_answers_iff {Γ : Set S} {ask : Q → S → O} {σ : S → T} :
    Resolves Γ σ (answers ask) ↔ ∀ q, Resolves Γ σ (ask q) := by
  constructor
  · intro h q m hm m' hm' he
    exact congrFun (h m hm m' hm' he) q
  · intro h m hm m' hm' he
    funext q
    exact h q m hm m' hm' he

/-- The canonical record answers every question of the class. -/
theorem answers_resolves (Γ : Set S) (ask : Q → S → O) (q : Q) : Resolves Γ (answers ask) (ask q) :=
  resolves_answers_iff.1 (resolves_self _) q

/-- **The canonical record is the coarsest sufficient summary** (Book I's `restates_iff_coarsest`,
for a class): a summary restates it iff it is sufficient for the class and every sufficient summary
resolves it. -/
theorem answers_coarsest {Γ : Set S} {ask : Q → S → O} {σ : S → T} :
    Restates Γ σ (answers ask) ↔
      (∀ q, Resolves Γ σ (ask q)) ∧
        ∀ (T' : Type) (σ' : S → T'), (∀ q, Resolves Γ σ' (ask q)) → Resolves Γ σ' σ := by
  rw [restates_iff_coarsest]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨resolves_answers_iff.1 h₁, fun T' σ' h => h₂ T' σ' (resolves_answers_iff.2 h)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨resolves_answers_iff.2 h₁, fun T' σ' h => h₂ T' σ' (resolves_answers_iff.1 h)⟩

/-- Sufficiency for a larger class implies sufficiency for a smaller one. -/
theorem resolves_answers_comap {Q' : Type} {Γ : Set S} {ask : Q → S → O} (f : Q' → Q) {σ : S → T}
    (h : Resolves Γ σ (answers ask)) : Resolves Γ σ (answers fun q' => ask (f q')) :=
  resolves_answers_iff.2 fun q' => resolves_answers_iff.1 h (f q')

end Class

/-! ## 2. A09's future-answer map and A10's future equivalence -/

/-! **Ported from A09** (`COMMISSIONS/B3-A09/inquiry/critic/CriticProbe.lean`, at
`8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd`): `runU` and `fut`, with identical bodies.  That module
cannot be imported beside other returns: it imports A09's local modules by short names.  The port is
recorded in `B3-A11/PORTS.md`. -/

section A09Port
variable {I O S : Type}


/-- The future-answer map (A09, verbatim). -/
def fut (q : I → S) (U : O → I → I) (Γ : I) : List O → S := fun ys => q (Choice.Redescription.run U ys Γ)

end A09Port

section Future
variable {S Op O : Type} {act : S → Op → S} {obs : S → O}

theorem runU_eq_runOps (U : Op → S → S) (w : List Op) (s : S) :
    Choice.Redescription.run U w s = runOps (fun s o => U o s) s w := by
  induction w generalizing s with
  | nil => rfl
  | cons o w ih => simp only [Choice.Redescription.run, runOps, List.foldl_cons] at ih ⊢; exact ih (U o s)

/-- **A09 = A10 at matching data.**  Two information states have the same A09 future-answer map iff
they are A10-future-equivalent with every operation allowed. -/
theorem a09_fut_eq_iff_a10_fut (U : Op → S → S) (q : S → O) (s s' : S) :
    fut q U s = fut q U s' ↔ Fut (fun s o => U o s) q Set.univ s s' := by
  constructor
  · intro h w _
    have := congrFun h w
    simpa only [fut, runU_eq_runOps] using this
  · intro h
    funext w
    simp only [fut, runU_eq_runOps]
    exact h w fun _ _ => trivial

/-- Admissible operation words of a class `Ω`. -/
abbrev Words (Ω : Set Op) := {w : List Op // ∀ o ∈ w, o ∈ Ω}

/-- **The scoped future-answer map**: the answer after every admissible word. -/
def futMap (act : S → Op → S) (obs : S → O) (Ω : Set Op) (s : S) : Words Ω → O :=
  fun w => obs (runOps act s w.1)

/-- The scoped map is the canonical record of §1 for the class of admissible words. -/
theorem futMap_eq_answers (Ω : Set Op) :
    futMap act obs Ω = answers (fun (w : Words Ω) s => obs (runOps act s w.1)) := rfl

/-- **Its kernel is A10's future equivalence.** -/
theorem futMap_eq_iff {Ω : Set Op} {s s' : S} :
    futMap act obs Ω s = futMap act obs Ω s' ↔ Fut act obs Ω s s' := by
  constructor
  · intro h w hw; exact congrFun h ⟨w, hw⟩
  · intro h; funext w; exact h w.1 w.2

theorem futMap_resolves_obs (Γ : Set S) (Ω : Set Op) : Resolves Γ (futMap act obs Ω) obs :=
  fun _ _ _ _ h => fut_obs (futMap_eq_iff.1 h)

/-- **The canonical map updates itself exactly** under every admissible operation. -/
theorem futMap_succ (Γ : Set S) {Ω : Set Op} {o : Op} (ho : o ∈ Ω) :
    Resolves Γ (futMap act obs Ω) (futMap act obs Ω ∘ fun s => act s o) :=
  fun _ _ _ _ h => futMap_eq_iff.2 (fut_act (futMap_eq_iff.1 h) ho)

/-- The word language whose agreement is future equivalence. -/
def wordLang (act : S → Op → S) (obs : S → O) (Ω : Set Op) : Words Ω → S → O :=
  fun w s => obs (runOps act s w.1)

/-- **A10's future equivalence is Book I agreement on the word language.** -/
theorem agree_words_iff_fut {Ω : Set Op} {s s' : S} :
    Cascade.Agreement.Agree (wordLang act obs Ω) s s' ↔ Fut act obs Ω s s' :=
  ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w.1 w.2⟩

/-- **Every admissible operation respects that agreement** (Book I's `Respects`). -/
theorem fut_respects {Ω : Set Op} {o : Op} (ho : o ∈ Ω) :
    Cascade.Agreement.Respects (wordLang act obs Ω) (fun s => act s o) := fun _ _ h =>
  agree_words_iff_fut.2 (fut_act (agree_words_iff_fut.1 h) ho)

/-- **…and therefore descends to the views** (Book I's `respects_iff_descends`): the canonical
record updates itself by a function of the record alone. -/
theorem futMap_descends {Ω : Set Op} {o : Op} (ho : o ∈ Ω) :
    ∃ F : (Words Ω → O) → (Words Ω → O), ∀ s,
      Cascade.Agreement.view (wordLang act obs Ω) (act s o) =
        F (Cascade.Agreement.view (wordLang act obs Ω) s) :=
  (Cascade.Agreement.respects_iff_descends _ _).1 (fut_respects ho)

/-- **Nerode, with Book I's `Resolves`.**  On a family closed under the admissible operations, every
summary that answers the present question and updates itself exactly refines the canonical map.
The proof is A10's `le_fut`, applied to the relation "same summary, both in the family". -/
theorem refines_futMap {Γ : Set S} {Ω : Set Op} {T : Type} {σ : S → T}
    (hclosed : ∀ o ∈ Ω, ∀ s ∈ Γ, act s o ∈ Γ) (hq : Resolves Γ σ obs)
    (hself : ∀ o ∈ Ω, Resolves Γ σ (σ ∘ fun s => act s o)) :
    Resolves Γ σ (futMap act obs Ω) := by
  intro s hs s' hs' he
  apply futMap_eq_iff.2
  refine le_fut (fun s s' => s ∈ Γ ∧ s' ∈ Γ ∧ σ s = σ s') (fun s s' ⟨h1, h2, h3⟩ => hq s h1 s' h2 h3)
    (fun s s' o ho ⟨h1, h2, h3⟩ => ⟨hclosed o ho s h1, hclosed o ho s' h2, hself o ho s h1 s' h2 h3⟩)
    ⟨hs, hs', he⟩

end Future

/-! ## 4. Mixtures of operation classes -/

section Mixture
variable {S Op O : Type} {act : S → Op → S} {obs : S → O}

/-- **Exact criterion for interleaving.**  Future equivalence for `Ω₁ ∪ Ω₂` is the meet of the two
separate equivalences iff that meet is preserved by every operation of `Ω₁ ∪ Ω₂`. -/
theorem fut_union_iff {Ω₁ Ω₂ : Set Op} :
    (∀ s s', Fut act obs (Ω₁ ∪ Ω₂) s s' ↔ Fut act obs Ω₁ s s' ∧ Fut act obs Ω₂ s s') ↔
      ∀ s s' o, o ∈ Ω₁ ∪ Ω₂ → Fut act obs Ω₁ s s' → Fut act obs Ω₂ s s' →
        Fut act obs Ω₁ (act s o) (act s' o) ∧ Fut act obs Ω₂ (act s o) (act s' o) := by
  constructor
  · intro h s s' o ho h₁ h₂
    exact (h _ _).1 (fut_act ((h s s').2 ⟨h₁, h₂⟩) ho)
  · intro h s s'
    refine ⟨fun hu => ⟨fut_mono Set.subset_union_left hu, fut_mono Set.subset_union_right hu⟩,
      fun ⟨h₁, h₂⟩ => ?_⟩
    exact le_fut (fun s s' => Fut act obs Ω₁ s s' ∧ Fut act obs Ω₂ s s')
      (fun s s' hr => fut_obs hr.1) (fun s s' o ho hr => h s s' o ho hr.1 hr.2) ⟨h₁, h₂⟩

/-- A sufficient condition: each class preserves the other's equivalence. -/
theorem fut_union_of_cross {Ω₁ Ω₂ : Set Op}
    (h₁₂ : ∀ o ∈ Ω₁, ∀ s s', Fut act obs Ω₂ s s' → Fut act obs Ω₂ (act s o) (act s' o))
    (h₂₁ : ∀ o ∈ Ω₂, ∀ s s', Fut act obs Ω₁ s s' → Fut act obs Ω₁ (act s o) (act s' o))
    {s s' : S} (h₁ : Fut act obs Ω₁ s s') (h₂ : Fut act obs Ω₂ s s') :
    Fut act obs (Ω₁ ∪ Ω₂) s s' := by
  refine ((fut_union_iff (act := act) (obs := obs) (Ω₁ := Ω₁) (Ω₂ := Ω₂)).2 ?_ s s').2 ⟨h₁, h₂⟩
  rintro s s' o (ho | ho) hs₁ hs₂
  · exact ⟨fut_act hs₁ ho, h₁₂ o ho s s' hs₂⟩
  · exact ⟨h₂₁ o ho s s' hs₁, fut_act hs₂ ho⟩

/-- An operation commutes with every word of a class. -/
theorem runOps_commute {Ω₁ : Set Op} {b : Op}
    (hc : ∀ a ∈ Ω₁, ∀ x, act (act x a) b = act (act x b) a) :
    ∀ (u : List Op), (∀ a ∈ u, a ∈ Ω₁) → ∀ x, runOps act (act x b) u = act (runOps act x u) b := by
  intro u
  induction u with
  | nil => intro _ x; rfl
  | cons a u ih =>
    intro hu x
    simp only [List.mem_cons, forall_eq_or_imp] at hu
    simp only [runOps, List.foldl_cons] at ih ⊢
    rw [← hc a hu.1 x]
    exact ih hu.2 (act x a)

/-- **Commuting operations that act through the present answer add nothing to retain.**  If every
`Ω₂` operation commutes with every `Ω₁` operation and respects the kernel of the present answer, then
future equivalence for `Ω₁` alone implies future equivalence for every interleaving of `Ω₁` and `Ω₂`. -/
theorem fut_union_of_commute {Ω₁ Ω₂ : Set Op}
    (hc : ∀ a ∈ Ω₁, ∀ b ∈ Ω₂, ∀ x, act (act x a) b = act (act x b) a)
    (hk : ∀ b ∈ Ω₂, ∀ x y, obs x = obs y → obs (act x b) = obs (act y b))
    {s s' : S} (h : Fut act obs Ω₁ s s') : Fut act obs (Ω₁ ∪ Ω₂) s s' := by
  refine le_fut (Fut act obs Ω₁) (fun x y hxy => fut_obs hxy) ?_ h
  rintro x y o (ho | ho) hxy
  · exact fut_act hxy ho
  · intro u hu
    have hcu := runOps_commute (act := act) (Ω₁ := Ω₁) (b := o) (fun a ha x => hc a ha o ho x) u hu
    rw [hcu x, hcu y]
    exact hk o ho _ _ (hxy u hu)

end Mixture

namespace Mixed

/-- Two classes of operation, `true` and `false`, on one carrier.  (They are not modelled as physical
change versus change of information: both act on the same states.) -/
def act : Fin 5 → Bool → Fin 5
  | 0, true => 2 | 1, true => 3 | 2, true => 2 | 3, true => 3 | 4, true => 4
  | 0, false => 0 | 1, false => 1 | 2, false => 4 | 3, false => 3 | 4, false => 4

def obs : Fin 5 → Bool := fun s => decide (s = 4)

theorem fut_a : Fut act obs {true} 0 1 := by
  refine le_fut (fun s s' => (s = 0 ∧ s' = 1) ∨ (s = 2 ∧ s' = 3) ∨ s = s') ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
  · intro s s' h; revert s s'; decide
  · intro s s' o ho h
    rw [Set.mem_singleton_iff] at ho; subst ho
    revert s s'; decide

theorem fut_b : Fut act obs {false} 0 1 := by
  refine le_fut (fun s s' => (s = 0 ∧ s' = 1) ∨ s = s') ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
  · intro s s' h; revert s s'; decide
  · intro s s' o ho h
    rw [Set.mem_singleton_iff] at ho; subst ho
    revert s s'; decide

theorem not_fut_ab : ¬ Fut act obs ({true} ∪ {false}) 0 1 := by
  intro h
  have := h [true, false] (by simp)
  simp [runOps, act, obs] at this

/-- **Separate sufficiency is not joint sufficiency**: the presents `0` and `1` agree after every
word of either class alone and differ after `true` followed by `false`. -/
theorem separate_not_joint :
    Fut act obs {true} 0 1 ∧ Fut act obs {false} 0 1 ∧ ¬ Fut act obs ({true} ∪ {false}) 0 1 :=
  ⟨fut_a, fut_b, not_fut_ab⟩

/-- The same failure for a retained summary: the summary that forgets the difference between `0` and
`1` and between `2` and `3` suffices for each class separately, through A10's `summary_suffices_iff`,
and fails for the mixture. -/
def κ : Fin 5 → Fin 3 := fun s => if s.val ≤ 1 then 0 else if s.val ≤ 3 then 1 else 2

theorem summary_separate_not_joint :
    (∃ r : Fin 3 → List Bool → Bool, ∀ s w, (∀ o ∈ w, o ∈ ({true} : Set Bool)) →
        obs (runOps act s w) = r (κ s) w) ∧
      ¬ (∃ r : Fin 3 → List Bool → Bool, ∀ s w, (∀ o ∈ w, o ∈ ({true} ∪ {false} : Set Bool)) →
        obs (runOps act s w) = r (κ s) w) := by
  constructor
  · rw [summary_suffices_iff]
    intro s s' hk
    refine le_fut (fun s s' => κ s = κ s') ?_ ?_ hk
    · intro s s' h; revert s s'; decide
    · intro s s' o ho h
      rw [Set.mem_singleton_iff] at ho; subst ho
      revert s s'; decide
  · rw [summary_suffices_iff]
    intro h
    exact not_fut_ab (h 0 1 rfl)

end Mixed

end B3A11.Retention
