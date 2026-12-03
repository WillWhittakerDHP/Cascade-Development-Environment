import Cascade.Support
import Cascade.Supply
import Mathlib.Tactic

/-!
# B3-A10 · Revision: what an inquiry must retain, and what its acts do

Nothing here is adopted.  This module imports locked N-r2 and Mathlib.

PA-E asks what admitting, withdrawing, correcting, objecting, corroborating and reconstructing do to an
inquiry.  Book I already supplies the two main instruments: premise catalogues with supports
(`Cascade.Support`) and acts with traces (`Cascade.Supply`, including `no_withdraw_on_families`).  This
module puts them to work on inquiry states and adds the general theory of *retention*.

**1. Retention relative to a consumer** (`§1`).  For any class `Ω` of operations on inquiry states and
any present answer `obs`, two states are *future-equivalent* (`Fut`) when every sequence of operations
from `Ω` leads to the same answer.  This is the Myhill–Nerode equivalence of automata theory.  It is the
coarsest relation that refines the present answer and is preserved by the operations (`le_fut`), and a
retained summary suffices for every future answer exactly when its kernel lies inside it
(`summary_suffices_iff`).  More operations mean a finer equivalence (`fut_anti`).  So there *is* a
smallest retained information for each class of consumers, but it depends on the class: no summary is
smallest for every use (`§3`).

**2. Sourced entries and dependence** (`§2`).  An inquiry has tokens with contents, a relation saying
which entries rest on which (a copy rests on its original; an inference on its premises), and an active
set.  Withdrawing tokens removes everything that rests on them.  A determination or exclusion survives
a withdrawal exactly when one of its Book I supports avoids everything withdrawn
(`exclusion_survives_iff`, through `Cascade.Support.recorded_iff_support`).

**3. What must be kept** (`§3`).  The formed family suffices for admissions (`fam_admit`) and fails for
withdrawals: an independent corroboration and a copy have the same tokens, contents, active set and
family, and withdraw differently (`Copy.copy_vs_independent`).  This strengthens A02's
`no_withdraw_on_contents`: the content catalogue is not enough either; dependence is retained
information.  For withdrawal consumers the exact retained record is the *withdrawal profile*
`W ↦ fam (withdraw W)` (`fut_withdraw_iff_profile`); it can forget differences between contents that
the base family already settles (`Redundant.profile_forgets_content`), so retaining every original
constraint verbatim is sufficient, not necessary.

**4. Objection** (`§4`).  An objection may be unresolved, upheld or defeated.  Under a skeptical policy an
unresolved objection suspends its target; under a credulous one it does not.  Credulous fields lie
inside skeptical ones (`credulous_sub_skeptical`).  Under either policy the family with an unresolved
objection coincides with one of the resolved families (`unresolved_coincides`), yet the three statuses
are three different inquiry states: resolution distinguishes them (`Objection.three_states`).

**5. Correction** (`§5`).  Correcting an entry changes its content and keeps what rests on it, which is
not withdrawal followed by admission (`Correct.correction_not_withdraw_admit`).  Whether a copy follows
its corrected original (reference) or keeps what it said (snapshot) is a supplied policy that changes
the answer (`Correct.reference_vs_snapshot`).

**6. Answers as of a stage, and physical change** (`§6`).  An inquiry log determines the answer as of
any earlier stage (`asOf_prefix`); the present state does not (`AsOf.present_forgets_past_answer`).
Admitting evidence, including evidence that the subject itself changed, never reopens any question
(`evidence_never_reopens`); a correction can (`AsOf.correction_reopens`).  "The subject changed" and
"we were wrong" give the same present answer and are separated only by a second index: the valid time
of the question together with the admission stage (`AsOf.changed_vs_wrong`).
-/

set_option autoImplicit false

namespace CascadeResearch.Revision

open Cascade.Answer Cascade.Family

/-! ## §1 Retention relative to a class of operations -/

section Retention
variable {S Op O : Type} (act : S → Op → S) (obs : S → O)

/-- Run a sequence of operations. -/
def runOps (s : S) (w : List Op) : S := w.foldl act s

/-- **Future equivalence** for the operations in `Ω`: every admissible sequence of operations leads to
the same answer. -/
def Fut (Ω : Set Op) (s s' : S) : Prop :=
  ∀ w : List Op, (∀ o ∈ w, o ∈ Ω) → obs (runOps act s w) = obs (runOps act s' w)

variable {act obs}

theorem fut_obs {Ω : Set Op} {s s' : S} (h : Fut act obs Ω s s') : obs s = obs s' := h [] (by simp)

theorem fut_act {Ω : Set Op} {s s' : S} (h : Fut act obs Ω s s') {o : Op} (ho : o ∈ Ω) :
    Fut act obs Ω (act s o) (act s' o) := fun w hw =>
  h (o :: w) (by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨ho, hw⟩)

theorem fut_equivalence (Ω : Set Op) : Equivalence (Fut act obs Ω) :=
  ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm, fun h h' w hw => (h w hw).trans (h' w hw)⟩

/-- **Future equivalence is the coarsest relation that refines the present answer and is preserved by
the operations.** -/
theorem le_fut {Ω : Set Op} (R : S → S → Prop) (hobs : ∀ s s', R s s' → obs s = obs s')
    (hact : ∀ s s' o, o ∈ Ω → R s s' → R (act s o) (act s' o)) {s s' : S} (h : R s s') :
    Fut act obs Ω s s' := by
  intro w hw
  induction w generalizing s s' with
  | nil => exact hobs s s' h
  | cons o w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    exact ih (hact s s' o hw.1 h) hw.2

/-- **A retained summary suffices for every future answer exactly when its kernel lies inside future
equivalence.** -/
theorem summary_suffices_iff {K : Type} (Ω : Set Op) (κ : S → K) [Nonempty O] :
    (∃ r : K → List Op → O, ∀ s w, (∀ o ∈ w, o ∈ Ω) → obs (runOps act s w) = r (κ s) w) ↔
      ∀ s s', κ s = κ s' → Fut act obs Ω s s' := by
  classical
  constructor
  · rintro ⟨r, hr⟩ s s' hk w hw
    rw [hr s w hw, hr s' w hw, hk]
  · intro h
    refine ⟨fun k w => if hk : ∃ s, κ s = k then obs (runOps act (Classical.choose hk) w)
      else Classical.arbitrary O, fun s w hw => ?_⟩
    have hk : ∃ s', κ s' = κ s := ⟨s, rfl⟩
    simp only [dif_pos hk]
    exact h s _ (Classical.choose_spec hk).symm w hw

/-- **More operations, finer equivalence.** -/
theorem fut_anti {Ω Ω' : Set Op} (hΩ : Ω ⊆ Ω') {s s' : S} (h : Fut act obs Ω' s s') :
    Fut act obs Ω s s' := fun w hw => h w fun o ho => hΩ (hw o ho)

end Retention

/-! ## §2 Sourced entries, dependence and withdrawal -/

/-- An inquiry with tokens `Tok` over situations `M`. -/
structure Inquiry (M Tok : Type) where
  base : Set M
  content : Tok → M → Prop
  /-- `rests t s`: entry `t` rests on entry `s` (copied from it, inferred from it). -/
  rests : Tok → Tok → Prop
  active : Set Tok

variable {M Tok : Type}

namespace Inquiry

/-- The admitted family: Book I's family of a premise set. -/
def fam (I : Inquiry M Tok) : Set M := Cascade.Support.fam I.base I.content I.active

/-- `t` depends on `s`: a chain of resting from `t` reaches `s`. -/
def Depends (I : Inquiry M Tok) (t s : Tok) : Prop := Relation.ReflTransGen I.rests t s

/-- Withdraw the tokens `W`, and everything that rests on them. -/
def withdraw (I : Inquiry M Tok) (W : Set Tok) : Inquiry M Tok :=
  { I with active := {t | t ∈ I.active ∧ ∀ s ∈ W, ¬ I.Depends t s} }

/-- Admit a fresh token with its content, resting on nothing. -/
def admit [DecidableEq Tok] (I : Inquiry M Tok) (t : Tok) (c : M → Prop) : Inquiry M Tok :=
  ⟨I.base, Function.update I.content t c, fun u s => I.rests u s ∧ u ≠ t, insert t I.active⟩

theorem withdraw_withdraw (I : Inquiry M Tok) (W W' : Set Tok) :
    (I.withdraw W).withdraw W' = I.withdraw (W ∪ W') := by
  simp only [withdraw, Inquiry.mk.injEq, true_and]
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨ha, h1⟩, h2⟩; exact ⟨ha, fun s hs => hs.elim (h1 s) (h2 s)⟩
  · rintro ⟨ha, h⟩; exact ⟨⟨ha, fun s hs => h s (Or.inl hs)⟩, fun s hs => h s (Or.inr hs)⟩

/-- **Withdrawals commute.** -/
theorem withdraw_comm (I : Inquiry M Tok) (W W' : Set Tok) :
    (I.withdraw W).withdraw W' = (I.withdraw W').withdraw W := by
  rw [withdraw_withdraw, withdraw_withdraw, Set.union_comm]

/-- **Admitting an independent fresh entry restricts the family by its content.** -/
theorem fam_admit [DecidableEq Tok] (I : Inquiry M Tok) (t : Tok) (c : M → Prop) (ht : t ∉ I.active) :
    (I.admit t c).fam = restrict I.fam c := by
  ext m
  simp only [fam, admit, Cascade.Support.fam, restrict, Set.mem_ofPred_eq, Set.mem_insert_iff,
    forall_eq_or_imp, Function.update_self]
  constructor
  · rintro ⟨hb, hc, h⟩
    refine ⟨⟨hb, fun p hp => ?_⟩, hc⟩
    have := h p hp
    rwa [Function.update_of_ne (by rintro rfl; exact ht hp)] at this
  · rintro ⟨⟨hb, h⟩, hc⟩
    refine ⟨hb, hc, fun p hp => ?_⟩
    rw [Function.update_of_ne (by rintro rfl; exact ht hp)]; exact h p hp

end Inquiry

/-- **An exclusion survives a withdrawal exactly when one of its Book I supports avoids everything the
withdrawal removes** (finite active catalogue). -/
theorem exclusion_survives_iff {A : Type} [DecidableEq Tok] (I : Inquiry M Tok) (C : Finset Tok)
    (hC : I.active = ↑C) (q : M → A) (X : Set A) (W : Set Tok) :
    Cascade.Support.Excludes I.base I.content q X (I.withdraw W).active ↔
      ∃ S, Cascade.Support.IsSupport I.base I.content q X ↑C S ∧ ∀ s ∈ S, ∀ u ∈ W, ¬ I.Depends s u := by
  classical
  have e : (I.withdraw W).active = ↑(C.filter fun t => ∀ u ∈ W, ¬ I.Depends t u) := by
    ext t; simp [Inquiry.withdraw, hC]
  rw [e, Cascade.Support.recorded_iff_support C _ (Finset.filter_subset _ _)]
  constructor
  · rintro ⟨S, hS, hSR⟩
    exact ⟨S, hS, fun s hs => (Finset.mem_filter.1 (hSR hs)).2⟩
  · rintro ⟨S, hS, hav⟩
    exact ⟨S, hS, fun s hs => Finset.mem_filter.2 ⟨by exact_mod_cast hS.1 hs, hav s hs⟩⟩

/-! ## §3 What must be kept -/

namespace Copy

/-- Two entries both saying "the valve leaks" (`true`).  In `indep` they are independent reports; in
`copied` the second is a copy of the first. -/
def indep : Inquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun _ _ => False, Set.univ⟩
def copied : Inquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun t s => t = 1 ∧ s = 0, Set.univ⟩

theorem fam_eq (I : Inquiry Bool (Fin 2)) (hc : I.content = fun _ m => m = true) (hb : I.base = Set.univ)
    (ha : I.active = Set.univ) : I.fam = {true} := by
  ext m; simp [Inquiry.fam, Cascade.Support.fam, hc, hb, ha]

/-- **Corroboration and copying agree on everything but dependence, and withdraw differently.**
Withdrawing the first report leaves "it leaks" determined when the second was independent and reopens
it when the second was a copy. -/
theorem copy_vs_independent :
    indep.base = copied.base ∧ indep.content = copied.content ∧ indep.active = copied.active ∧
      indep.fam = copied.fam ∧ (indep.withdraw {0}).fam = {true} ∧ (copied.withdraw {0}).fam = Set.univ := by
  refine ⟨rfl, rfl, rfl, by rw [fam_eq indep rfl rfl rfl, fam_eq copied rfl rfl rfl], ?_, ?_⟩
  · ext m
    simp only [Inquiry.fam, Inquiry.withdraw, Cascade.Support.fam, indep, Set.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      apply h 1
      intro s hs hd
      subst hs
      rcases Relation.ReflTransGen.cases_head hd with h | ⟨_, h, _⟩
      · exact absurd h (by decide)
      · exact h
    · rintro rfl p _; rfl
  · ext m
    simp only [Inquiry.fam, Inquiry.withdraw, Cascade.Support.fam, copied, Set.mem_univ, true_and,
      Set.mem_ofPred_eq, iff_true]
    intro p hp
    exfalso
    have d : ∀ p : Fin 2, copied.Depends p 0 := by
      intro p; fin_cases p
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨rfl, rfl⟩
    exact hp 0 rfl (d p)

/-- The same report alone. -/
def sole : Inquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun _ _ => False, {0}⟩

/-- **The PA-E02 discriminator.**  The withdrawn entry is the sole support: the field reopens.  A second,
independent entry: it stays determined.  An apparent second entry that copies the first: it reopens,
because withdrawing an entry withdraws what rests on it. -/
theorem discriminator :
    sole.fam = {true} ∧ (sole.withdraw {0}).fam = Set.univ ∧
      (indep.withdraw {0}).fam = {true} ∧ (copied.withdraw {0}).fam = Set.univ := by
  refine ⟨?_, ?_, copy_vs_independent.2.2.2.2.1, copy_vs_independent.2.2.2.2.2⟩
  · ext m; simp [Inquiry.fam, Cascade.Support.fam, sole]
  · ext m
    simp only [Inquiry.fam, Inquiry.withdraw, Cascade.Support.fam, sole, Set.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
    rintro p ⟨rfl, hp⟩
    exact absurd Relation.ReflTransGen.refl (hp 0 rfl)

/-- **No function of base, contents, active set and family computes withdrawal.** -/
theorem dependence_is_retained :
    ¬ ∃ f : Set Bool → (Fin 2 → Bool → Prop) → Set (Fin 2) → Set Bool → Set (Fin 2) → Set Bool,
      ∀ I : Inquiry Bool (Fin 2), (I.withdraw {0}).fam = f I.base I.content I.active I.fam {0} := by
  rintro ⟨f, hf⟩
  obtain ⟨hb, hc, ha, hfam, h1, h2⟩ := copy_vs_independent
  have := hf indep
  rw [hb, hc, ha, hfam, ← hf copied, h1, h2] at this
  exact absurd (this ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)

end Copy

/-- **Withdrawal-future equivalence is equality of withdrawal profiles.**  For the consumer that
withdraws token sets and reads the family, the exact retained record is `W ↦ fam (withdraw W)`. -/
theorem fut_withdraw_iff_profile (I J : Inquiry M Tok) :
    Fut (fun K W => Inquiry.withdraw K W) Inquiry.fam Set.univ I J ↔
      ∀ W, (I.withdraw W).fam = (J.withdraw W).fam := by
  have run : ∀ (K : Inquiry M Tok) (ws : List (Set Tok)),
      runOps (fun K W => Inquiry.withdraw K W) K ws = K.withdraw (⋃ W ∈ ws, W) := by
    intro K ws
    induction ws generalizing K with
    | nil =>
      simp only [runOps, List.foldl_nil, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty]
      cases K; simp [Inquiry.withdraw]
    | cons W ws ih =>
      simp only [runOps, List.foldl_cons] at ih ⊢
      rw [ih, Inquiry.withdraw_withdraw]
      congr 1; ext t; simp
  constructor
  · intro h W
    have := h [W] (by simp)
    simpa [run] using this
  · intro h ws _
    rw [run, run]; exact h _

namespace Redundant

/-- Two inquiries whose single entries differ as predicates, but agree on the base family. -/
def I : Inquiry ℕ Unit := ⟨{m | m < 5}, fun _ m => m < 3, fun _ _ => False, Set.univ⟩
def J : Inquiry ℕ Unit := ⟨{m | m < 5}, fun _ m => m < 3 ∨ 7 ≤ m, fun _ _ => False, Set.univ⟩

/-- The two contents really are different predicates. -/
theorem contents_differ : I.content () ≠ J.content () := by
  intro h
  have := congrFun h 8
  simp [I, J] at this

/-- **The exact retained record can forget content the base already settles.**  The entries differ as
predicates, and no sequence of withdrawals ever tells the two inquiries apart. -/
theorem profile_forgets_content :
    I.content () ≠ J.content () ∧ Fut (fun K W => Inquiry.withdraw K W) Inquiry.fam Set.univ I J := by
  refine ⟨contents_differ, (fut_withdraw_iff_profile I J).2 fun W => ?_⟩
  ext m
  simp only [Inquiry.fam, Inquiry.withdraw, Cascade.Support.fam, I, J, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, h⟩; exact ⟨hb, fun p hp => Or.inl (h p hp)⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun p hp => ?_⟩
    have := h p hp
    have hb' : m < 5 := hb
    omega

end Redundant

/-! ## §4 Objection -/

/-- The standing of an objection against an entry. -/
inductive Status
  | none | unresolved | upheld | defeated
  deriving DecidableEq

/-- Whether a policy keeps the target of an objection active. -/
def keeps (skeptical : Bool) : Status → Prop
  | .none => True
  | .unresolved => skeptical = false
  | .upheld => False
  | .defeated => True

/-- The family under objections and a policy. -/
def famObj (I : Inquiry M Tok) (obj : Tok → Status) (skeptical : Bool) : Set M :=
  Cascade.Support.fam I.base I.content {t | t ∈ I.active ∧ keeps skeptical (obj t)}

/-- **Credulous families lie inside skeptical ones.** -/
theorem credulous_sub_skeptical (I : Inquiry M Tok) (obj : Tok → Status) :
    famObj I obj false ⊆ famObj I obj true :=
  by
  rintro m ⟨hb, h⟩
  exact ⟨hb, fun t ⟨ha, hk⟩ => h t ⟨ha, by cases e : obj t <;> simp_all [keeps]⟩⟩

/-- **An unresolved objection coincides with a resolved one under each policy.** -/
theorem unresolved_coincides [DecidableEq Tok] (I : Inquiry M Tok) (obj : Tok → Status) (t : Tok) :
    famObj I (Function.update obj t .unresolved) true = famObj I (Function.update obj t .upheld) true ∧
    famObj I (Function.update obj t .unresolved) false = famObj I (Function.update obj t .defeated) false := by
  constructor <;>
  · unfold famObj; congr 1; ext u
    simp only [Set.mem_ofPred_eq]
    by_cases hu : u = t
    · subst hu; simp [keeps]
    · simp [Function.update_of_ne hu]

namespace Objection

/-- One entry "it leaks". -/
def I : Inquiry Bool Unit := ⟨Set.univ, fun _ m => m = true, fun _ _ => False, Set.univ⟩

/-- Resolve every unresolved objection in favour of the entry. -/
def resolveFor (obj : Unit → Status) : Unit → Status := fun t => if obj t = .unresolved then .defeated else obj t

/-- Resolve every unresolved objection against the entry. -/
def resolveAgainst (obj : Unit → Status) : Unit → Status :=
  fun t => if obj t = .unresolved then .upheld else obj t

/-- **Three statuses, three states.**  Under the skeptical policy unresolved and upheld give the same
family, and resolving in favour separates them.  Under the credulous policy unresolved and defeated
give the same family, and resolving against separates them. -/
theorem three_states :
    famObj I (fun _ => .unresolved) true = famObj I (fun _ => .upheld) true ∧
    famObj I (resolveFor fun _ => .unresolved) true ≠ famObj I (resolveFor fun _ => .upheld) true ∧
    famObj I (fun _ => .unresolved) false = famObj I (fun _ => .defeated) false ∧
    famObj I (resolveAgainst fun _ => .unresolved) false ≠ famObj I (resolveAgainst fun _ => .defeated) false := by
  have upd : ∀ s : Status, (fun _ : Unit => s) = Function.update (fun _ => Status.none) () s := by
    intro s; funext u; cases u; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [upd .unresolved, upd .upheld]; exact (unresolved_coincides I _ ()).1
  · intro h
    have : false ∈ famObj I (resolveFor fun _ => .upheld) true := by
      simp [famObj, Cascade.Support.fam, I, resolveFor, keeps]
    rw [← h] at this
    simp [famObj, Cascade.Support.fam, I, resolveFor, keeps] at this
  · rw [upd .unresolved, upd .defeated]; exact (unresolved_coincides I _ ()).2
  · intro h
    have : false ∈ famObj I (resolveAgainst fun _ => .unresolved) false := by
      simp [famObj, Cascade.Support.fam, I, resolveAgainst, keeps]
    rw [h] at this
    simp [famObj, Cascade.Support.fam, I, resolveAgainst, keeps] at this

end Objection

/-! ## §5 Correction -/

/-- Correct the content of an entry, keeping what rests on it. -/
def Inquiry.correct [DecidableEq Tok] (I : Inquiry M Tok) (t : Tok) (c : M → Prop) : Inquiry M Tok :=
  { I with content := Function.update I.content t c }

namespace Correct

/-- An original `0` ("the reading was 7", situations are readings) and an inference `1` resting on it
("so the reading exceeds 5"). -/
def I : Inquiry ℕ (Fin 2) :=
  ⟨Set.univ, fun t m => if t = 0 then m = 7 else 5 < m, fun t s => t = 1 ∧ s = 0, Set.univ⟩

/-- Correction to "the reading was 3": the inference is kept (its warrant is now a policy question). -/
def corrected : Inquiry ℕ (Fin 2) := I.correct 0 (fun m => m = 3)

/-- Withdrawal followed by a fresh admission: the inference goes with its premise. -/
def withdrawnReadmitted : Set ℕ := restrict (I.withdraw {0}).fam (fun m => m = 3)

/-- **Correction is not withdrawal followed by admission.**  Keeping the inference over a corrected
premise empties the family; removing it with its premise leaves the corrected reading. -/
theorem correction_not_withdraw_admit : corrected.fam = ∅ ∧ withdrawnReadmitted = {3} := by
  constructor
  · ext m
    simp only [Inquiry.fam, corrected, Inquiry.correct, I, Cascade.Support.fam, Set.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases h : m = 3
    · exact ⟨1, trivial, by simp [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), h]⟩
    · exact ⟨0, trivial, by simp [h]⟩
  · ext m
    simp only [withdrawnReadmitted, restrict, Inquiry.fam, Inquiry.withdraw, I, Cascade.Support.fam,
      Set.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl
      refine ⟨fun p hp => ?_, rfl⟩
      exfalso
      have d : ∀ p : Fin 2, I.Depends p 0 := by
        intro p; fin_cases p
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨rfl, rfl⟩
      exact hp 0 rfl (d p)

/-- A copy that follows its original (reference) or keeps what it said (snapshot). -/
def withCopy (reference : Bool) (orig : ℕ → Prop) (said : ℕ → Prop) : Inquiry ℕ (Fin 2) :=
  ⟨Set.univ, fun t => if t = 0 then orig else if reference then orig else said, fun t s => t = 1 ∧ s = 0,
    Set.univ⟩

/-- **Reference and snapshot copies answer differently after a correction.**  The original said 7 and
was corrected to 3; a referring copy now says 3, a snapshot copy still says 7. -/
theorem reference_vs_snapshot :
    (withCopy true (· = 3) (· = 7)).fam = {3} ∧ (withCopy false (· = 3) (· = 7)).fam = ∅ := by
  constructor
  · ext m; simp [Inquiry.fam, withCopy, Cascade.Support.fam]
  · ext m
    simp only [Inquiry.fam, withCopy, Cascade.Support.fam, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases h : m = 3
    · exact ⟨1, trivial, by simp [h]⟩
    · exact ⟨0, trivial, by simp [h]⟩

end Correct

/-! ## §6 Answers as of a stage; physical change against inquiry change -/

section AsOfGeneral
variable {S Op O : Type} (act : S → Op → S) (obs : S → O)

/-- The answer as of stage `k` of a log. -/
def asOf (s₀ : S) (log : List Op) (k : ℕ) : O := obs (runOps act s₀ (log.take k))

/-- **A log determines every earlier answer, whatever is appended later.** -/
theorem asOf_prefix (s₀ : S) (log more : List Op) {k : ℕ} (hk : k ≤ log.length) :
    asOf act obs s₀ (log ++ more) k = asOf act obs s₀ log k := by
  simp [asOf, List.take_append_of_le_length hk]

end AsOfGeneral

/-- **Admitting evidence never reopens a question** — whatever the evidence says, including that the
subject was changed. -/
theorem evidence_never_reopens {A : Type} (Γ : Set M) (e : M → Prop) (q : M → A) :
    Field (restrict Γ e) q ⊆ Field Γ q := restrict_field_sub Γ e q

namespace AsOf

/-- A subject observed at two valid times: was it leaking at time `0`, and at time `1`? -/
abbrev H := Bool × Bool

/-- Inquiry acts on families of two-time histories. -/
inductive Act
  | admit (e : H → Prop)
  /-- Replace the whole body of admitted evidence (a correction of what was said). -/
  | rebase (e : H → Prop)

/-- The inquiry state: the evidence admitted so far, as one constraint. -/
def act : (H → Prop) → Act → (H → Prop)
  | ev, .admit e => fun h => ev h ∧ e h
  | _, .rebase e => e

/-- The family admitted by the state. -/
def fam (ev : H → Prop) : Set H := {h | ev h}

/-- "Leaking at time 0?" asked of the admitted family. -/
def leak0 (ev : H → Prop) : Set Bool := Field (fam ev) Prod.fst

/-- "Leaking at time 1?" -/
def leak1 (ev : H → Prop) : Set Bool := Field (fam ev) Prod.snd

/-- **The subject changed.**  Reported leaking at time `0`; later reported repaired and not leaking at
time `1`. -/
def changed : List Act := [.admit (fun h => h.1 = true), .admit (fun h => h.2 = false)]

/-- **We were wrong.**  Reported leaking at time `0`; then corrected: it was not leaking at time `0` and
is not at time `1`. -/
def wrong : List Act := [.admit (fun h => h.1 = true), .rebase (fun h => h.1 = false ∧ h.2 = false)]

theorem field_pin (P : H → Prop) (f : H → Bool) (b : Bool) (h₀ : H) (hP : P h₀) (hf : f h₀ = b)
    (hall : ∀ h, P h → f h = b) : Field (fam P) f = {b} := by
  ext c; simp only [Cascade.Answer.Field, fam, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact hall h hh
  · rintro rfl; exact ⟨h₀, hP, hf⟩

/-- **Changed against wrong.**  Both inquiries now answer "not leaking at time 1", and both answered
"leaking at time 0" as of stage `1`.  Only the valid-time-`0` question asked now separates them. -/
theorem changed_vs_wrong :
    asOf act leak1 (fun _ => True) changed 2 = {false} ∧ asOf act leak1 (fun _ => True) wrong 2 = {false} ∧
    asOf act leak0 (fun _ => True) changed 1 = {true} ∧ asOf act leak0 (fun _ => True) wrong 1 = {true} ∧
    asOf act leak0 (fun _ => True) changed 2 = {true} ∧ asOf act leak0 (fun _ => True) wrong 2 = {false} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [asOf, changed, wrong, runOps, List.take, List.foldl, act, leak0, leak1]
  · exact field_pin _ _ _ (true, false) ⟨⟨trivial, rfl⟩, rfl⟩ rfl fun h hh => hh.2
  · exact field_pin _ _ _ (false, false) ⟨rfl, rfl⟩ rfl fun h hh => hh.2
  · exact field_pin _ _ _ (true, false) ⟨trivial, rfl⟩ rfl fun h hh => hh.2
  · exact field_pin _ _ _ (true, false) ⟨trivial, rfl⟩ rfl fun h hh => hh.2
  · exact field_pin _ _ _ (true, false) ⟨⟨trivial, rfl⟩, rfl⟩ rfl fun h hh => hh.1.2
  · exact field_pin _ _ _ (false, false) ⟨rfl, rfl⟩ rfl fun h hh => hh.1

/-- **A correction can reopen**: rebasing on weaker evidence widens a determined field. -/
theorem correction_reopens :
    leak0 (act (fun h => h.1 = true) (.rebase fun _ => True)) = Set.univ ∧ leak0 (fun h => h.1 = true) = {true} := by
  constructor
  · ext b; simp only [leak0, act, fam, Cascade.Answer.Field, Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨(b, false), trivial, rfl⟩
  · exact field_pin _ _ _ (true, false) rfl rfl fun h hh => hh

/-- **The present state forgets the earlier answer.**  Admitting and then retracting leaves the same
present state as doing nothing; the answer as of stage `1` differs. -/
theorem present_forgets_past_answer :
    runOps act (fun _ => True) [.admit (fun h => h.1 = true), .rebase (fun _ => True)] =
      runOps act (fun _ => True) [] ∧
    asOf act leak0 (fun _ => True) [.admit (fun h => h.1 = true), .rebase (fun _ => True)] 1 = {true} ∧
    asOf act leak0 (fun _ => True) [] 1 = Set.univ := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [asOf, runOps, List.take, List.foldl, act, leak0]
    exact field_pin _ _ _ (true, false) ⟨trivial, rfl⟩ rfl fun h hh => hh.2
  · ext b; simp only [asOf, runOps, List.take, List.foldl, leak0, fam, Cascade.Answer.Field, Set.mem_image,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨(b, false), trivial, rfl⟩

end AsOf

end CascadeResearch.Revision
