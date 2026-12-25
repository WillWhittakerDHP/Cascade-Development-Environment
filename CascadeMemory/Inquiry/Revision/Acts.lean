import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import Cascade.Support
import Cascade.Supply
import Mathlib.Tactic
import Cascade.Family

/-!
# Acts on inquiry states: withdrawal, admission, objection and correction

**Future equivalence.**  `Fut act obs Ω` relates two states from which every sequence of operations of `Ω` leads to
the same answer.  It is the Myhill–Nerode equivalence: an equivalence preserved by the operations of `Ω`
(`fut_equivalence`, `fut_act`), and the coarsest relation so preserved that refines the present answer (`le_fut`).
When there is some answer, a function of the state determines the answers after all such sequences
exactly when states at which it has the same value are future-equivalent (`summary_suffices_iff`).  States with the
same summary have the same summary after every sequence of acts of a repertoire exactly when each act taken singly
carries equal summaries to equal summaries (`family_suffices_iff`).  Widening the base does not carry equal families to
equal families (`Counterexamples.law_revision_separates`), nor does correcting an entry (`correct_not_on_families`).

**Entries and dependence.**  An `Inquiry` has a base set of situations, entries with contents, a relation saying which
entry rests on which, and a set of active entries; its family is that of `Cascade.Support` for the active entries.
Withdrawing entries removes everything that depends on them (`Inquiry.withdraw`), and withdrawals compose by union
(`Inquiry.withdraw_withdraw`).  Admitting an entry restricts the family of the other active entries by its content
(`Inquiry.fam_admit`).

**What withdrawal depends on.**  Two inquiries with the same base, contents, active set and family can have different
families after a withdrawal, when the second entry copies the first in one and is independent of it in the other
(`Copy.copy_vs_independent`); so no function of those four gives the family after a withdrawal
(`Copy.dependence_is_retained`).  Two inquiries are future-equivalent for all withdrawals exactly when they have the
same family after each single one (`fut_withdraw_iff_profile`), and they can be so with different contents
(`Redundant.profile_forgets_content`).

**Objection.**  The skeptical policy suspends the target of an unresolved objection and the credulous one keeps it, so
the credulous family lies inside the skeptical one (`credulous_sub_skeptical`).  Under each policy the family with an
unresolved objection is that with a resolved one (`unresolved_coincides`), and in an example a resolution of the
unresolved objection separates the two (`Objection.three_states`).

**Correction.**  Correcting an entry changes its content and keeps what rests on it.  In an example this empties the
family, while withdrawing the entry and restricting by the new content does not
(`Correct.correction_not_withdraw_admit`).

**Answers as of a stage.**  The answer as of a stage of a log does not change when the log is extended
(`asOf_prefix`).  Two logs with the same present state can differ in an earlier answer
(`AsOf.present_forgets_past_answer`); in the example a correction enlarges the set of answers.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Cascade.Answer Cascade.Family
open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut fut_act fut_equivalence fut_mono)

/-! ## Future equivalence -/

section Retention
variable {S Op O : Type*} (act : S → Op → S) (obs : S → O)

variable {act obs}

theorem fut_obs {Ω : Set Op} {s s' : S} (h : Fut act obs Ω s s') : obs s = obs s' := h [] (by simp)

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

end Retention

theorem family_suffices_iff {S Op K : Type} {act : S → Op → S} {κ : S → K} {Ω : Set Op} :
    (∀ s s', κ s = κ s' → Fut act κ Ω s s') ↔ ∀ o ∈ Ω, ∀ s s', κ s = κ s' → κ (act s o) = κ (act s' o) :=
  ⟨fun h o ho s s' e => h s s' e [o] (by simpa using ho),
    fun h _ _ => le_fut (fun s s' => κ s = κ s') (fun _ _ e => e) fun s s' o ho => h o ho s s'⟩

/-! ## Sourced entries, dependence and withdrawal -/

/-- An inquiry with tokens `Tok` over situations `M`. -/
structure Inquiry (M Tok : Type) where
  base : Set M
  content : Tok → M → Prop
  /-- `rests t s`: entry `t` rests on entry `s` (copied from it, inferred from it). -/
  rests : Tok → Tok → Prop
  active : Set Tok

variable {M Tok : Type}

namespace Inquiry

/-- The admitted family: the base situations that satisfy the contents of the active entries. -/
def fam (I : Inquiry M Tok) : Set M := Cascade.Support.fam I.base I.content I.active

/-- `t` depends on `s`: a chain of resting from `t` reaches `s`. -/
def Depends (I : Inquiry M Tok) (t s : Tok) : Prop := Relation.ReflTransGen I.rests t s

/-- Withdraw the tokens `W`, and everything that rests on them. -/
def withdraw (I : Inquiry M Tok) (W : Set Tok) : Inquiry M Tok :=
  { I with active := {t | t ∈ I.active ∧ ∀ s ∈ W, ¬ I.Depends t s} }

/-- Admit a token with its content, resting on nothing.  A token already present gets the new content and loses what it
rested on. -/
def admit [DecidableEq Tok] (I : Inquiry M Tok) (t : Tok) (c : M → Prop) : Inquiry M Tok :=
  ⟨I.base, Function.update I.content t c, fun u s => I.rests u s ∧ u ≠ t, insert t I.active⟩

theorem withdraw_withdraw (I : Inquiry M Tok) (W W' : Set Tok) :
    (I.withdraw W).withdraw W' = I.withdraw (W ∪ W') := by
  simp only [withdraw, Inquiry.mk.injEq, true_and]
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨ha, h1⟩, h2⟩; exact ⟨ha, fun s hs => hs.elim (h1 s) (h2 s)⟩
  · rintro ⟨ha, h⟩; exact ⟨⟨ha, fun s hs => h s (Or.inl hs)⟩, fun s hs => h s (Or.inr hs)⟩

theorem withdraw_comm (I : Inquiry M Tok) (W W' : Set Tok) :
    (I.withdraw W).withdraw W' = (I.withdraw W').withdraw W := by
  rw [withdraw_withdraw, withdraw_withdraw, Set.union_comm]

theorem fam_admit [DecidableEq Tok] (I : Inquiry M Tok) (t : Tok) (c : M → Prop) :
    (I.admit t c).fam = restrict { I with active := I.active \ {t} }.fam c := by
  ext m
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨⟨hb, fun p hp => by simpa [admit, Function.update_of_ne hp.2] using h p (.inr hp.1)⟩,
      by simpa [admit] using h t (.inl rfl)⟩
  · rintro ⟨⟨hb, h⟩, hc⟩
    refine ⟨hb, fun p hp => ?_⟩
    by_cases e : p = t
    · subst e; simpa [admit] using hc
    · simpa [admit, e] using h p ⟨hp.resolve_left e, e⟩

end Inquiry

/-! ## What withdrawal depends on -/

namespace Copy

/-- Two entries both saying "the valve leaks" (`true`): independent reports in `indep`, and in `copied` the second a
copy of the first. -/
def indep : Inquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun _ _ => False, Set.univ⟩
def copied : Inquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun t s => t = 1 ∧ s = 0, Set.univ⟩

theorem fam_eq (I : Inquiry Bool (Fin 2)) (hc : I.content = fun _ m => m = true) (hb : I.base = Set.univ)
    (ha : I.active = Set.univ) : I.fam = {true} := by
  ext m; simp [Inquiry.fam, Cascade.Support.fam, hc, hb, ha]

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

theorem dependence_is_retained :
    ¬ ∃ f : Set Bool → (Fin 2 → Bool → Prop) → Set (Fin 2) → Set Bool → Set (Fin 2) → Set Bool,
      ∀ I : Inquiry Bool (Fin 2), (I.withdraw {0}).fam = f I.base I.content I.active I.fam {0} := by
  rintro ⟨f, hf⟩
  obtain ⟨hb, hc, ha, hfam, h1, h2⟩ := copy_vs_independent
  have := hf indep
  rw [hb, hc, ha, hfam, ← hf copied, h1, h2] at this
  exact absurd (this ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)

end Copy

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

theorem contents_differ : I.content () ≠ J.content () := by
  intro h
  have := congrFun h 8
  simp [I, J] at this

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

/-! ## Objection -/

/-- The standing of an objection against an entry, supplied and not derived. -/
inductive Status
  | none | unresolved | upheld | defeated
  deriving DecidableEq

/-- Whether a policy keeps the target of an objection active; `skeptical = false` is the credulous policy. -/
def keeps (skeptical : Bool) : Revision.Status → Prop
  | .none => True
  | .unresolved => skeptical = false
  | .upheld => False
  | .defeated => True

/-- The family under objections and a policy. -/
def famObj (I : Inquiry M Tok) (obj : Tok → Revision.Status) (skeptical : Bool) : Set M :=
  Cascade.Support.fam I.base I.content {t | t ∈ I.active ∧ keeps skeptical (obj t)}

theorem credulous_sub_skeptical (I : Inquiry M Tok) (obj : Tok → Revision.Status) :
    famObj I obj false ⊆ famObj I obj «true» :=
  by
  rintro m ⟨hb, h⟩
  exact ⟨hb, fun t ⟨ha, hk⟩ => h t ⟨ha, by cases e : obj t <;> simp_all [keeps]⟩⟩

theorem unresolved_coincides [DecidableEq Tok] (I : Inquiry M Tok) (obj : Tok → Revision.Status) (t : Tok) :
    famObj I (Function.update obj t .unresolved) true = famObj I (Function.update obj t .upheld) true ∧
    famObj I (Function.update obj t .unresolved) false = famObj I (Function.update obj t .defeated) «false» := by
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
def resolveFor (obj : Unit → Revision.Status) : Unit → Revision.Status :=
  fun t => if obj t = .unresolved then .defeated else obj t

/-- Resolve every unresolved objection against the entry. -/
def resolveAgainst (obj : Unit → Revision.Status) : Unit → Revision.Status :=
  fun t => if obj t = .unresolved then .upheld else obj t

theorem three_states :
    famObj I (fun _ => .unresolved) true = famObj I (fun _ => .upheld) true ∧
    famObj I (resolveFor fun _ => .unresolved) true ≠ famObj I (resolveFor fun _ => .upheld) true ∧
    famObj I (fun _ => .unresolved) false = famObj I (fun _ => .defeated) false ∧
    famObj I (resolveAgainst fun _ => .unresolved) false ≠ famObj I (resolveAgainst fun _ => .defeated) «false» := by
  have upd : ∀ s : Revision.Status, (fun _ : Unit => s) = Function.update (fun _ => Status.none) () s := by
    intro s; funext u; cases u; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [upd .unresolved, upd .upheld]; exact (unresolved_coincides I _ ()).1
  · intro h
    have : false ∈ famObj I (resolveFor fun _ => .upheld) «true» := by
      simp [famObj, Cascade.Support.fam, I, resolveFor, keeps]
    rw [← h] at this
    simp [famObj, Cascade.Support.fam, I, resolveFor, keeps] at this
  · rw [upd .unresolved, upd .defeated]; exact (unresolved_coincides I _ ()).2
  · intro h
    have : false ∈ famObj I (resolveAgainst fun _ => .unresolved) «false» := by
      simp [famObj, Cascade.Support.fam, I, resolveAgainst, keeps]
    rw [h] at this
    simp [famObj, Cascade.Support.fam, I, resolveAgainst, keeps] at this

end Objection

/-! ## Correction -/

/-- Correct the content of an entry, keeping what rests on it. -/
def Inquiry.correct [DecidableEq Tok] (I : Inquiry M Tok) (t : Tok) (c : M → Prop) : Inquiry M Tok :=
  { I with content := Function.update I.content t c }

namespace Correct

/-- An original `0` ("the reading was 7", situations are readings) and an inference `1` resting on it
("so the reading exceeds 5"). -/
def I : Inquiry ℕ (Fin 2) :=
  ⟨Set.univ, fun t m => if t = 0 then m = 7 else 5 < m, fun t s => t = 1 ∧ s = 0, Set.univ⟩

/-- The original is corrected to "the reading was 3", and the inference is kept. -/
def corrected : Inquiry ℕ (Fin 2) := I.correct 0 (fun m => m = 3)

/-- The original is withdrawn, the inference with it, and "the reading was 3" is admitted. -/
def withdrawnReadmitted : Set ℕ := restrict (I.withdraw {0}).fam (fun m => m = 3)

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

end Correct

/-! ## Answers as of a stage -/

section AsOfGeneral
variable {S Op O : Type} (act : S → Op → S) (obs : S → O)

/-- The answer as of stage `k` of a log. -/
def asOf (s₀ : S) (log : List Op) (k : ℕ) : O := obs (runOps act s₀ (log.take k))

theorem asOf_prefix (s₀ : S) (log more : List Op) {k : ℕ} (hk : k ≤ log.length) :
    asOf act obs s₀ (log ++ more) k = asOf act obs s₀ log k := by
  simp [asOf, List.take_append_of_le_length hk]

end AsOfGeneral

namespace AsOf

/-- A subject observed at two valid times: was it leaking at time `0`, and at time `1`? -/
abbrev H := Bool × Bool

/-- Inquiry acts on families of two-time histories. -/
inductive Act
  | admit (e : H → Prop)
  /-- Replace the whole body of admitted evidence (a correction of what was said). -/
  | rebase (e : H → Prop)

/-- The state is the evidence admitted so far, as one constraint. -/
def act : (H → Prop) → Act → (H → Prop)
  | ev, .admit e => fun h => ev h ∧ e h
  | _, .rebase e => e

/-- The family admitted by the state. -/
def fam (ev : H → Prop) : Set H := {h | ev h}

/-- "Leaking at time 0?" asked of the admitted family. -/
def leak0 (ev : H → Prop) : Set Bool := Field (fam ev) Prod.fst

theorem field_pin (P : H → Prop) (f : H → Bool) (b : Bool) (h₀ : H) (hP : P h₀) (hf : f h₀ = b)
    (hall : ∀ h, P h → f h = b) : Field (fam P) f = {b} := by
  ext c; simp only [Cascade.Answer.Field, fam, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact hall h hh
  · rintro rfl; exact ⟨h₀, hP, hf⟩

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

end Cascade.Inquiry.Revision
