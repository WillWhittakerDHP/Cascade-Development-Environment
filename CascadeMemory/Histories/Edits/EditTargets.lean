import Cascade.Support
import Cascade.Answer.Field
import CascadeMemory.Inquiry.Revision.Justification
import Mathlib.Tactic

/-!
# Edits of event histories: occurrence, standing, content and law

A history is a list of events (`Ev`): `assert e c law` (an occurrence with content `c` read through `law`, adding one
admitted occurrence of `e`), `infer e c law` (an occurrence with content but no admitted occurrence: its standing comes
only from justifications), `withdraw e` and `readmit e` (remove or add one admitted occurrence), `correct e c` (new
content; dependents treated by a `Policy`), `relaw e law` (an objection to the law), and `reply a` (an answer given, as
an occurrence).  The state (`St`) keeps the counts of admitted occurrences, the contents and the laws; the
justifications are fixed in a `Setup`.  The entries in (`In`) are the least set that contains the asserted entries and
every entry all of whose antecedents, in one of its justifications, are in it; unasserted entries whose only
justifications are by each other are not in.  `fam` is `Cascade.Support.fam` of the entries in.  `Warranted S R s a`:
`a` is an acceptable reply in every admitted situation (mention-some, with response relation `R`).

* `Q1 h k` reads the occurrence at position `k`: which answer was named.
* `Q2 h k`: that reply was warranted by the state of the history before it.  `Q2reread` evaluates it against the present
  state.
* `Q3 h`: the replies warranted now.

Later events change neither `Q1` nor `Q2` at an earlier position (`Q1_append_lt`, `Q2_append_lt`; at a new position they
can, `Q1_append_reply_new`), and can change `Q3` and `Q2reread` (`Examples.Valves.frozen_vs_reread_withdraw`).  An
objection to a law keeps occurrence, content and standing (`step_relaw`).  Withdrawing and readmitting an entry restores
the state exactly when the entry was admitted (`step_withdraw_readmit_iff`; otherwise the family can change,
`Examples.Duplicates.withdraw_readmit_needs_standing`), and only the history then shows it
(`Examples.Valves.history_sees_withdrawal`).  Withdrawing an entry also takes out a copy that rests on it and leaves an
entry with the same content asserted independently (`Examples.Duplicates.copy_vs_independent`).  A correction needs a
policy for the dependents (`Correct.correction_needs_policy`); without corrections the policy does not matter
(`run_policy_irrelevant`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Cascade.Histories.Edits

open Classical

/-! ## The model -/

/-- The events of a history.  Discounting a reading for a possible fault of its measurement is a `relaw`, to the law
that holds under some possible extent of the fault; the entry keeps its standing.  A `withdraw` keeps the law. -/
inductive Ev (M E C A : Type) where
  | assert (e : E) (c : C) (law : C → M → Prop)
  | infer (e : E) (c : C) (law : C → M → Prop)
  | withdraw (e : E)
  | readmit (e : E)
  | correct (e : E) (c : C)
  | relaw (e : E) (law : C → M → Prop)
  | reply (a : A)

abbrev History (M E C A : Type) := List (Ev M E C A)

structure St (M E C : Type) where
  cnt : E → ℕ
  content : E → Option C
  law : E → C → M → Prop

structure Setup (M E : Type) where
  base : Set M
  just : E → Set (Set E)

abbrev Policy (E C : Type) := E → C → C → C

variable {M E C A : Type} [DecidableEq E]

def St.init : St M E C := ⟨fun _ => 0, fun _ => none, fun _ _ _ => True⟩

def Setup.Dep (S : Setup M E) (d e : E) : Prop := ∃ B ∈ S.just d, e ∈ B

noncomputable def step (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) : Ev M E C A → St M E C
  | .assert e c L => ⟨Function.update s.cnt e (s.cnt e + 1), Function.update s.content e (some c),
      Function.update s.law e L⟩
  | .infer e c L => ⟨s.cnt, Function.update s.content e (some c), Function.update s.law e L⟩
  | .withdraw e => { s with cnt := Function.update s.cnt e (s.cnt e - 1) }
  | .readmit e => { s with cnt := Function.update s.cnt e (s.cnt e + 1) }
  | .correct e c => { s with content := fun d =>
      (if d = e then some c else (if S.Dep d e then (s.content d).map (pol d c) else s.content d)) }
  | .relaw e L => { s with law := Function.update s.law e L }
  | .reply _ => s

noncomputable def run (S : Setup M E) (pol : Edits.Policy E C) (h : History M E C A) : St M E C :=
  h.foldl (step S pol) St.init

def env (s : St M E C) : Set E := {t | 0 < s.cnt t}

/-- The entries in when those of `D` are asserted.  It is `Inquiry.Revision.Justification.In` for any contents. -/
abbrev In (S : Setup M E) (D : Set E) : E → Prop := Inquiry.Revision.Justification.Derives S.just D

def cond (s : St M E C) (t : E) (m : M) : Prop := ∀ c, s.content t = some c → s.law t c m

def fam (S : Setup M E) (s : St M E C) : Set M :=
  Cascade.Support.fam S.base (Edits.cond s) {t | In S (env s) t}

def Warranted (S : Setup M E) (R : M → A → Prop) (s : St M E C) (a : A) : Prop := ∀ m ∈ fam S s, R m a

def Resolved (S : Setup M E) (R : M → A → Prop) (s : St M E C) : Prop := ∃ a, Warranted S R s a

def replyOf : Ev M E C A → Option A
  | .reply a => some a
  | _ => none

def Q1 (h : History M E C A) (k : ℕ) : Option A := h[k]?.bind replyOf

/-- The reply at `k` was warranted by the history before it.  The setup, the policy and the response relation are
arguments and not part of the history. -/
def Q2 (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop) (h : History M E C A) (k : ℕ) : Prop :=
  ∃ a, Q1 h k = some a ∧ Warranted S R (run S pol (h.take k)) a

/-- The reply at `k` is warranted by the present state, under the same response relation as in `Q2`. -/
def Q2reread (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop) (h : History M E C A) (k : ℕ) :
    Prop :=
  ∃ a, Q1 h k = some a ∧ Warranted S R (run S pol h) a

def Q3 (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop) (h : History M E C A) : Set A :=
  {a | Warranted S R (run S pol h) a}

/-! ## General facts -/

theorem mem_fam (S : Setup M E) (s : St M E C) (m : M) :
    m ∈ fam S s ↔ m ∈ S.base ∧ ∀ t, In S (env s) t → Edits.cond s t m := Iff.rfl

theorem in_iff_of_flat (S : Setup M E) (hflat : ∀ t B, B ∈ S.just t → ∀ u ∈ B, S.just u = ∅)
    (D : Set E) (t : E) : In S D t ↔ t ∈ D ∨ ∃ B ∈ S.just t, B ⊆ D := by
  constructor
  · intro h
    induction h with
    | asserted hm => exact Or.inl hm
    | @derived t B hB _ ih =>
      refine Or.inr ⟨B, hB, fun u hu => ?_⟩
      rcases ih u hu with h | ⟨B', hB', -⟩
      · exact h
      · rw [hflat t B hB u hu] at hB'; exact absurd hB' (Set.notMem_empty _)
  · rintro (h | ⟨B, hB, hBD⟩)
    · exact .asserted h
    · exact .derived hB fun u hu => .asserted (hBD hu)

theorem run_append (S : Setup M E) (pol : Edits.Policy E C) (h more : History M E C A) :
    run S pol (h ++ more) = more.foldl (step S pol) (run S pol h) := by
  simp [run, List.foldl_append]

/-! ## Later events and earlier positions -/

theorem Q1_append_lt (h more : History M E C A) {k : ℕ} (hk : k < h.length) :
    Q1 (h ++ more) k = Q1 h k := by
  simp [Q1, List.getElem?_append_left hk]

theorem Q1_append_noReply (h more : History M E C A) (hm : ∀ ev ∈ more, replyOf ev = none) (k : ℕ) :
    Q1 (h ++ more) k = Q1 h k := by
  by_cases hk : k < h.length
  · exact Q1_append_lt h more hk
  · have hk' : h.length ≤ k := Nat.le_of_not_lt hk
    simp only [Q1, List.getElem?_append_right hk', List.getElem?_eq_none hk', Option.bind_none]
    cases hx : more[k - h.length]? with
    | none => rfl
    | some ev => exact hm ev (List.mem_of_getElem? hx)

theorem Q2_append_lt (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop) (h more : History M E C A)
    {k : ℕ} (hk : k < h.length) : Q2 S pol R (h ++ more) k ↔ Q2 S pol R h k := by
  simp only [Q2, Q1_append_lt h more hk, List.take_append_of_le_length hk.le]

theorem Q2_append_noReply (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop) (h more : History M E C A)
    (hm : ∀ ev ∈ more, replyOf ev = none) (k : ℕ) : Q2 S pol R (h ++ more) k ↔ Q2 S pol R h k := by
  by_cases hk : k < h.length
  · exact Q2_append_lt S pol R h more hk
  · have hk' : h.length ≤ k := Nat.le_of_not_lt hk
    have h0 : Q1 h k = none := by simp [Q1, List.getElem?_eq_none hk']
    simp only [Q2, Q1_append_noReply h more hm k, h0, reduceCtorEq, false_and, exists_false]

theorem run_append_reply (S : Setup M E) (pol : Edits.Policy E C) (h : History M E C A) (a : A) :
    run S pol (h ++ [.reply a]) = run S pol h := by
  simp [run_append, step]

theorem Q1_append_reply_new (a : A) : Q1 ([] : History M E C A) 0 = none ∧
    Q1 (([] : History M E C A) ++ [.reply a]) 0 = some a := by
  simp [Q1, replyOf]

/-! ## Withdraw, then readmit -/

theorem step_withdraw_readmit_iff (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (e : E) :
    step (A := A) S pol (step (A := A) S pol s (.withdraw e)) (.readmit e) = s ↔ 0 < s.cnt e := by
  refine ⟨fun h => ?_, fun hpos => ?_⟩
  · have := congrArg (fun s => s.cnt e) h
    simp only [step, Function.update_self] at this
    omega
  · obtain ⟨cnt, content, law⟩ := s
    simp only [step, Function.update_self, Function.update_idem, St.mk.injEq, and_true]
    rw [Nat.sub_add_cancel hpos]
    exact Function.update_eq_self e cnt

theorem run_withdraw_readmit (S : Setup M E) (pol : Edits.Policy E C) (h : History M E C A) (e : E)
    (hpos : 0 < (run S pol h).cnt e) :
    run S pol (h ++ [.withdraw e, .readmit e]) = run S pol h := by
  rw [run_append]
  exact (step_withdraw_readmit_iff S pol _ e).2 hpos

theorem withdraw_readmit_invisible (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop)
    (h : History M E C A) (e : E) (hpos : 0 < (run S pol h).cnt e) :
    fam S (run S pol (h ++ [.withdraw e, .readmit e])) = fam S (run S pol h) ∧
      Q3 S pol R (h ++ [.withdraw e, .readmit e]) = Q3 S pol R h ∧
      (∀ t, In S (env (run S pol (h ++ [.withdraw e, .readmit e]))) t ↔ In S (env (run S pol h)) t) := by
  simp only [Q3, run_withdraw_readmit S pol h e hpos, implies_true, and_self]

theorem withdraw_one_occurrence (S : Setup M E) (pol : Edits.Policy E C) (h : History M E C A) (e : E) (c : C)
    (L : C → M → Prop) :
    0 < (run S pol (h ++ [.assert e c L, .assert e c L, .withdraw e])).cnt e := by
  simp [run_append, step]

/-! ## Objections to a law -/

theorem step_relaw (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (e : E) (L : C → M → Prop) :
    (step (A := A) S pol s (.relaw e L)).cnt = s.cnt ∧
      (step (A := A) S pol s (.relaw e L)).content = s.content ∧
      (step (A := A) S pol s (.relaw e L)).law e = L := by
  simp [step]

/-! ## Policies matter only through corrections -/

def isCorrect : Ev M E C A → Bool
  | .correct _ _ => true
  | _ => false

theorem step_policy_irrelevant (S : Setup M E) (pol pol' : Edits.Policy E C) (s : St M E C) (ev : Ev M E C A)
    (hev : isCorrect ev = false) : step S pol s ev = step S pol' s ev := by
  cases ev <;> simp_all [step, isCorrect]

theorem run_policy_irrelevant (S : Setup M E) (pol pol' : Edits.Policy E C) (h : History M E C A)
    (hh : ∀ ev ∈ h, isCorrect ev = false) : run S pol h = run S pol' h := by
  unfold run
  generalize (St.init : St M E C) = s
  induction h generalizing s with
  | nil => rfl
  | cons ev h ih =>
    simp only [List.foldl_cons]
    rw [step_policy_irrelevant S pol pol' s ev (hh ev (by simp))]
    exact ih (fun ev' hev' => hh ev' (by simp [hev'])) _

/-! ## Two valves -/

namespace Examples.Valves

abbrev VM := Fin 2 → Bool

def S : Setup VM (Fin 2) := ⟨Set.univ, fun _ => ∅⟩

def ind (i : Fin 2) : Bool → VM → Prop := fun c m => m i = c

def R : VM → Fin 2 → Prop := fun m a => m a = true

def pol : Edits.Policy (Fin 2) Bool := fun _ _ o => o

theorem in_S (D : Set (Fin 2)) (t : Fin 2) : In S D t ↔ t ∈ D := by
  rw [in_iff_of_flat S (by simp [S]) D t]; simp [S]

theorem mem_famS (s : St VM (Fin 2) Bool) (m : VM) :
    m ∈ fam S s ↔ ∀ t, 0 < s.cnt t → Edits.cond s t m := by
  rw [mem_fam]; simp only [in_S, env, Set.mem_ofPred_eq]; simp [S]

theorem dep_S (d e : Fin 2) : ¬ S.Dep d e := by simp [Setup.Dep, S]

abbrev H := History VM (Fin 2) Bool (Fin 2)

def h0 : H := [.assert 0 true (ind 0), .assert 1 true (ind 1), .reply 0]
def hW : H := h0 ++ [.withdraw 0]
def hC : H := h0 ++ [.correct 0 false]

theorem fam_h0 : fam S (run S pol h0) = {m | m 0 = true ∧ m 1 = true} := by
  ext m
  simp [mem_famS, h0, run, step, St.init, Function.update_apply, Edits.cond, ind, Fin.forall_fin_two]

theorem fam_hW : fam S (run S pol hW) = {m | m 1 = true} := by
  ext m
  simp [mem_famS, hW, h0, run, step, St.init, Function.update_apply, Edits.cond, ind, Fin.forall_fin_two]

theorem fam_hC : fam S (run S pol hC) = {m | m 0 = false ∧ m 1 = true} := by
  ext m
  simp [mem_famS, hC, h0, run, step, St.init, Function.update_apply, Edits.cond, ind, Fin.forall_fin_two, dep_S]

theorem Q3_h0 : Q3 S pol R h0 = Set.univ := by
  ext a
  simp only [Q3, Warranted, fam_h0, Set.mem_ofPred_eq, Set.mem_univ, iff_true, R]
  intro m hm; fin_cases a
  · exact hm.1
  · exact hm.2

theorem Q3_of_fam (h : H) (P : VM → Prop) (hP : fam S (run S pol h) = {m | P m ∧ m 1 = true})
    (hx : P ![false, true]) : Q3 S pol R h = {1} := by
  ext a
  simp only [Q3, Warranted, hP, Set.mem_ofPred_eq, Set.mem_singleton_iff, R]
  constructor
  · intro hw; fin_cases a
    · exact absurd (hw ![false, true] ⟨hx, rfl⟩) (by simp)
    · rfl
  · rintro rfl m hm; exact hm.2

theorem Q3_hW : Q3 S pol R hW = {1} :=
  Q3_of_fam hW (fun _ => True) (by rw [fam_hW]; simp) trivial

theorem Q3_hC : Q3 S pol R hC = {1} :=
  Q3_of_fam hC (fun m => m 0 = false) fam_hC rfl

theorem Q3_not_invariant_withdraw : Q3 S pol R (h0 ++ [.withdraw 0]) ≠ Q3 S pol R h0 := by
  change Q3 S pol R hW ≠ _
  rw [Q3_hW, Q3_h0]
  intro h
  have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ Set.mem_univ _
  simp at this

theorem Q2_h0 : Q2 S pol R h0 2 := by
  refine ⟨0, rfl, ?_⟩
  have e : run S pol (h0.take 2) = run S pol h0 :=
    (show run S pol (h0.take 2 ++ [.reply 0]) = run S pol (h0.take 2) from
      run_append_reply S pol (h0.take 2) 0).symm
  have hq := Q3_h0
  rw [e]
  have : (0 : Fin 2) ∈ Q3 S pol R h0 := by rw [hq]; trivial
  exact this

theorem frozen_vs_reread_withdraw : Q2 S pol R hW 2 ∧ ¬ Q2reread S pol R hW 2 := by
  refine ⟨(Q2_append_lt S pol R h0 _ (by simp [h0])).2 Q2_h0, ?_⟩
  rintro ⟨a, ha, hw⟩
  have ha' : a = 0 := by simp [Q1, hW, h0, replyOf] at ha; exact ha.symm
  subst ha'
  have : (0 : Fin 2) ∈ Q3 S pol R hW := hw
  rw [Q3_hW] at this; simp at this

theorem correction_keeps_resolution :
    Resolved S R (run S pol h0) ∧ Resolved S R (run S pol hC) ∧
      Q3 S pol R h0 = Set.univ ∧ Q3 S pol R hC = {1} ∧
      Q1 hC 2 = some 0 ∧ Q2 S pol R hC 2 ∧ ¬ Q2reread S pol R hC 2 := by
  have r0 : (0 : Fin 2) ∈ Q3 S pol R h0 := by rw [Q3_h0]; trivial
  have r1 : (1 : Fin 2) ∈ Q3 S pol R hC := by rw [Q3_hC]; rfl
  refine ⟨⟨0, r0⟩, ⟨1, r1⟩, Q3_h0, Q3_hC, rfl, (Q2_append_lt S pol R h0 _ (by simp [h0])).2 Q2_h0, ?_⟩
  rintro ⟨a, ha, hw⟩
  have ha' : a = 0 := by simp [Q1, hC, h0, replyOf] at ha; exact ha.symm
  subst ha'
  have : (0 : Fin 2) ∈ Q3 S pol R hC := hw
  rw [Q3_hC] at this; simp at this

/-! ### Dropping and replacing a law -/

def hL : H := [.assert 0 true (ind 0), .reply 0]
/-- The law of entry 0 is dropped: the reading constrains nothing. -/
def hLdrop : H := hL ++ [.relaw 0 (fun _ _ => True)]
/-- The law of entry 0 is replaced: the reading is about valve 1. -/
def hLswap : H := hL ++ [.relaw 0 (ind 1)]

theorem fam_hL : fam S (run S pol hL) = {m | m 0 = true} := by
  ext m; simp [mem_famS, hL, run, step, St.init, Function.update_apply, Edits.cond, ind, Fin.forall_fin_two]

theorem fam_hLdrop : fam S (run S pol hLdrop) = Set.univ := by
  ext m; simp [mem_famS, hLdrop, hL, run, step, St.init, Function.update_apply, Edits.cond]

theorem fam_hLswap : fam S (run S pol hLswap) = {m | m 1 = true} := by
  ext m
  simp [mem_famS, hLswap, hL, run, step, St.init, Function.update_apply, Edits.cond, ind, Fin.forall_fin_two]

theorem law_vs_reading :
    Q1 hLdrop 1 = Q1 hL 1 ∧ Q1 hLswap 1 = Q1 hL 1 ∧
      (run S pol hLdrop).content = (run S pol hL).content ∧
      (run S pol hLswap).content = (run S pol hL).content ∧
      (run S pol hLdrop).cnt = (run S pol hL).cnt ∧
      (run S pol hLswap).cnt = (run S pol hL).cnt ∧
      fam S (run S pol hLdrop) ≠ fam S (run S pol hL) ∧
      fam S (run S pol hLswap) ≠ fam S (run S pol hL) := by
  have c1 := step_relaw (A := Fin 2) S pol (run S pol hL) 0 (fun _ _ => True)
  have c2 := step_relaw (A := Fin 2) S pol (run S pol hL) 0 (ind 1)
  have e1 : run S pol hLdrop = step (A := Fin 2) S pol (run S pol hL) (.relaw 0 (fun _ _ => True)) := by
    simp [hLdrop, run_append]
  have e2 : run S pol hLswap = step (A := Fin 2) S pol (run S pol hL) (.relaw 0 (ind 1)) := by
    simp [hLswap, run_append]
  refine ⟨Q1_append_lt _ _ (by simp [hL]), Q1_append_lt _ _ (by simp [hL]),
    by rw [e1]; exact c1.2.1, by rw [e2]; exact c2.2.1, by rw [e1]; exact c1.1, by rw [e2]; exact c2.1,
    ?_, ?_⟩
  · rw [fam_hLdrop, fam_hL]; intro h
    have : (fun _ => false : VM) ∈ ({m | m 0 = true} : Set VM) := h ▸ Set.mem_univ _
    simp at this
  · rw [fam_hLswap, fam_hL]; intro h
    have : (![false, true] : VM) ∈ ({m | m 1 = true} : Set VM) := rfl
    rw [h] at this; simp at this

/-! ### A withdrawal that was undone -/

/-- Entry 0 is withdrawn before the reply and readmitted after it.  The history `hL` never withdraws. -/
def hI : H := [.assert 0 true (ind 0), .withdraw 0, .reply 0, .readmit 0]

theorem fam_hI : fam S (run S pol hI) = {m | m 0 = true} := by
  ext m; simp [mem_famS, hI, run, step, St.init, Function.update_apply, Edits.cond, ind, Fin.forall_fin_two]

theorem history_sees_withdrawal :
    fam S (run S pol hI) = fam S (run S pol hL) ∧ Q3 S pol R hI = Q3 S pol R hL ∧
      Q1 hI 2 = Q1 hL 1 ∧ Q2 S pol R hL 1 ∧ ¬ Q2 S pol R hI 2 := by
  refine ⟨by rw [fam_hI, fam_hL], by simp only [Q3, Warranted, fam_hI, fam_hL], rfl, ?_, ?_⟩
  · refine ⟨0, rfl, fun m hm => ?_⟩
    have e : run S pol (hL.take 1 ++ [.reply 0]) = run S pol (hL.take 1) := run_append_reply S pol _ 0
    change m ∈ fam S (run S pol (hL.take 1)) at hm
    rw [← e] at hm
    change m ∈ fam S (run S pol hL) at hm
    rw [fam_hL] at hm; exact hm
  · rintro ⟨a, ha, hw⟩
    have ha' : a = 0 := by simp [Q1, hI, replyOf] at ha; exact ha.symm
    subst ha'
    have hm : (fun _ => false : VM) ∈ fam S (run S pol (hI.take 2)) := by
      simp [mem_famS, hI, run, step, St.init, Function.update_apply, Fin.forall_fin_two]
    exact absurd (hw _ hm) (by simp [R])

end Examples.Valves

/-! ## Copy against independent grounds -/

namespace Examples.Duplicates

def S : Setup Bool (Fin 3) := ⟨Set.univ, fun t => if t = 1 then {{0}} else ∅⟩

def L : Bool → Bool → Prop := fun c m => m = c

def pol : Edits.Policy (Fin 3) Bool := fun _ _ o => o

abbrev H := History Bool (Fin 3) Bool Unit

theorem in_S (D : Set (Fin 3)) (t : Fin 3) : In S D t ↔ t ∈ D ∨ (t = 1 ∧ (0 : Fin 3) ∈ D) := by
  rw [in_iff_of_flat S ?_ D t]
  · by_cases ht : t = 1
    · subst ht; simp [S]
    · simp [S, ht]
  · intro t B hB u hu
    by_cases ht : t = 1
    · subst ht
      simp only [S, if_true, Set.mem_singleton_iff] at hB
      subst hB; rw [Set.mem_singleton_iff] at hu; subst hu; simp [S]
    · simp [S, ht] at hB

theorem mem_famC (s : St Bool (Fin 3) Bool) (m : Bool) :
    m ∈ fam S s ↔ ∀ t, (0 < s.cnt t ∨ (t = 1 ∧ 0 < s.cnt 0)) → Edits.cond s t m := by
  rw [mem_fam]; simp only [in_S, env, Set.mem_ofPred_eq]; simp [S]

/-- Entry 1 copies entry 0: same content, justified by 0, never asserted. -/
def hc : H := [.assert 0 true L, .infer 1 true L]
/-- Entry 2 says the same on independent grounds. -/
def hi : H := [.assert 0 true L, .assert 2 true L]

theorem fam_hc : fam S (run S pol hc) = {true} := by
  ext m; simp [mem_famC, hc, run, step, St.init, Function.update_apply, Edits.cond, L, Fin.forall_fin_succ]

theorem fam_hi : fam S (run S pol hi) = {true} := by
  ext m; simp [mem_famC, hi, run, step, St.init, Function.update_apply, Edits.cond, L, Fin.forall_fin_succ]

theorem fam_hc_w : fam S (run S pol (hc ++ [.withdraw 0])) = Set.univ := by
  ext m; simp [mem_famC, hc, run, step, St.init, Function.update_apply, Edits.cond, L, Fin.forall_fin_succ]

theorem fam_hi_w : fam S (run S pol (hi ++ [.withdraw 0])) = {true} := by
  ext m; simp [mem_famC, hi, run, step, St.init, Function.update_apply, Edits.cond, L, Fin.forall_fin_succ]

theorem copy_vs_independent :
    fam S (run S pol hc) = fam S (run S pol hi) ∧
      ¬ In S (env (run S pol (hc ++ [.withdraw 0]))) 1 ∧
      In S (env (run S pol (hi ++ [.withdraw 0]))) 2 ∧
      fam S (run S pol (hc ++ [.withdraw 0])) = Set.univ ∧
      fam S (run S pol (hi ++ [.withdraw 0])) = {true} ∧
      run S pol (hc ++ [.withdraw 0, .readmit 0]) = run S pol hc ∧
      run S pol (hi ++ [.withdraw 0, .readmit 0]) = run S pol hi := by
  refine ⟨by rw [fam_hc, fam_hi], ?_, ?_, fam_hc_w, fam_hi_w,
    run_withdraw_readmit S pol hc 0 (by simp [hc, run, step, St.init]),
    run_withdraw_readmit S pol hi 0 (by simp [hi, run, step, St.init])⟩
  · rw [in_S]; simp [hc, run, step, St.init, env, Function.update_apply]
  · rw [in_S]; simp [hi, run, step, St.init, env, Function.update_apply]

theorem withdraw_readmit_needs_standing :
    (run S pol ([.infer 0 true L] : H)).cnt 0 = 0 ∧
      fam S (run S pol ([.infer 0 true L] : H)) = Set.univ ∧
      fam S (run S pol (([.infer 0 true L] : H) ++ [.withdraw 0, .readmit 0])) = {true} := by
  refine ⟨rfl, ?_, ?_⟩ <;> ext m <;>
    simp [mem_famC, run, step, St.init, Function.update_apply, Edits.cond, L, Fin.forall_fin_succ]

end Examples.Duplicates

/-! ## A correction needs a policy: a reading corrected from 7 to 3 -/

namespace Correct

abbrev P := ℕ → Prop

/-- `0` premise; `1` an inference from it; `2` a copy of it; `3` a fresh slot. -/
def S : Setup ℕ (Fin 4) := ⟨Set.univ, fun t => if t = 1 ∨ t = 2 then {{0}} else ∅⟩

def idL : P → ℕ → Prop := fun c m => c m

abbrev H := History ℕ (Fin 4) P Unit

/-- Dependents keep what they said. -/
def stale : Edits.Policy (Fin 4) P := fun _ _ o => o
/-- Dependents recompute from the corrected premise by their own rule `r`. -/
def rederive (r : Fin 4 → P → P) : Edits.Policy (Fin 4) P := fun d p _ => r d p
/-- Dependents take the corrected premise's content. -/
def reference : Edits.Policy (Fin 4) P := fun _ p _ => p

/-- The inference "more than five", drawn from whatever the premise `p` says: it holds outright when `p` entails it, and
says nothing otherwise. -/
def rule (p : P) : P := fun m => (∀ m', p m' → 5 < m') → 5 < m

/-- Re-derivation: the inference by `rule`, the copy by copying. -/
def r71 : Fin 4 → P → P := fun d p => if d = 1 then rule p else p

def pre : H := [.assert 0 (· = 7) idL, .infer 1 (5 < ·) idL, .infer 2 (· = 7) idL]
def h : H := pre ++ [.correct 0 (· = 3)]
def hwa : H := pre ++ [.withdraw 0, .assert 3 (· = 3) idL]

theorem in_S (D : Set (Fin 4)) (t : Fin 4) :
    In S D t ↔ t ∈ D ∨ ((t = 1 ∨ t = 2) ∧ (0 : Fin 4) ∈ D) := by
  rw [in_iff_of_flat S ?_ D t]
  · by_cases ht : t = 1 ∨ t = 2
    · simp [S, ht]
    · simp [S, ht]
  · intro t B hB u hu
    by_cases ht : t = 1 ∨ t = 2
    · simp only [S, ht, if_true, Set.mem_singleton_iff] at hB
      subst hB; rw [Set.mem_singleton_iff] at hu; subst hu; simp [S]
    · simp [S, ht] at hB

theorem mem_famK (s : St ℕ (Fin 4) P) (m : ℕ) :
    m ∈ fam S s ↔ ∀ t, (0 < s.cnt t ∨ ((t = 1 ∨ t = 2) ∧ 0 < s.cnt 0)) → Edits.cond s t m := by
  rw [mem_fam]; simp only [in_S, env, Set.mem_ofPred_eq]; simp [S]

theorem dep_S (d : Fin 4) : S.Dep d 0 ↔ (d = 1 ∨ d = 2) := by
  by_cases hd : d = 1 ∨ d = 2 <;> simp [Setup.Dep, S, hd]

theorem fam_pre (pol : Edits.Policy (Fin 4) P) : fam S (run S pol pre) = {7} := by
  ext m
  simp only [mem_famK, Set.mem_singleton_iff]
  constructor
  · intro hm
    have := hm 0 (Or.inl (by simp [pre, run, step, St.init]))
    simpa [Edits.cond, pre, run, step, St.init, Function.update_apply, idL] using this
  · rintro rfl t -
    fin_cases t <;> simp [Edits.cond, pre, run, step, St.init, Function.update_apply, idL]

theorem fam_h_keep (pol : Edits.Policy (Fin 4) P) (hpol : ∀ d p o, pol d p o = o) :
    fam S (run S pol h) = ∅ := by
  ext m
  simp only [mem_famK, Set.mem_empty_iff_false, iff_false]
  intro hm
  have h0 := hm 0 (Or.inl (by simp [h, pre, run, step, St.init]))
  have h1 := hm 1 (Or.inr ⟨Or.inl rfl, by simp [h, pre, run, step, St.init]⟩)
  simp [Edits.cond, h, pre, run, step, St.init, Function.update_apply, idL, hpol, dep_S] at h0 h1
  omega

theorem fam_h_stale : fam S (run S stale h) = ∅ := fam_h_keep stale fun _ _ _ => rfl

theorem fam_h_reference : fam S (run S reference h) = {3} := by
  ext m
  simp only [mem_famK, Set.mem_singleton_iff]
  constructor
  · intro hm
    have := hm 0 (Or.inl (by simp [h, pre, run, step, St.init]))
    simpa [Edits.cond, h, pre, run, step, St.init, Function.update_apply, idL] using this
  · rintro rfl t -
    fin_cases t <;> simp [Edits.cond, h, pre, run, step, St.init, Function.update_apply, idL, dep_S, reference]

theorem fam_h_rederive : fam S (run S (rederive r71) h) = {3} := by
  ext m
  simp only [mem_famK, Set.mem_singleton_iff]
  constructor
  · intro hm
    have := hm 0 (Or.inl (by simp [h, pre, run, step, St.init]))
    simpa [Edits.cond, h, pre, run, step, St.init, Function.update_apply, idL] using this
  · rintro rfl t -
    fin_cases t <;>
      simp [Edits.cond, h, pre, run, step, St.init, Function.update_apply, idL, dep_S, rederive, r71, rule]

theorem fam_hwa (pol : Edits.Policy (Fin 4) P) : fam S (run S pol hwa) = {3} := by
  ext m
  simp only [mem_famK, Set.mem_singleton_iff]
  constructor
  · intro hm
    have := hm 3 (Or.inl (by simp [hwa, pre, run, step, St.init, Function.update_apply]))
    simpa [Edits.cond, hwa, pre, run, step, St.init, Function.update_apply, idL] using this
  · rintro rfl t ht
    fin_cases t <;> simp_all [Edits.cond, hwa, pre, run, step, St.init, Function.update_apply, idL]

theorem rederive_ne_reference_content :
    (run S (rederive r71) h).content 1 ≠ (run S reference h).content 1 := by
  have e1 : (run S (rederive r71) h).content 1 = some (rule (· = 3)) := by
    simp [h, pre, run, step, St.init, Function.update_apply, dep_S, rederive, r71]
  have e2 : (run S reference h).content 1 = some (· = 3) := by
    simp [h, pre, run, step, St.init, Function.update_apply, dep_S, reference]
  rw [e1, e2]
  intro heq
  have := congrFun (Option.some.inj heq) 4
  simp [rule] at this

theorem correction_needs_policy :
    fam S (run S stale h) = ∅ ∧
      fam S (run S reference h) = {3} ∧ fam S (run S (rederive r71) h) = {3} ∧
      fam S (run S stale hwa) = {3} ∧
      ¬ ∃ F : H → Set ℕ, ∀ pol, fam S (run S pol h) = F h := by
  refine ⟨fam_h_stale, fam_h_reference, fam_h_rederive, fam_hwa stale, ?_⟩
  rintro ⟨F, hF⟩
  have e := (hF stale).trans (hF reference).symm
  rw [fam_h_stale, fam_h_reference] at e
  have : (3 : ℕ) ∈ (∅ : Set ℕ) := e ▸ rfl
  exact this

end Correct

end Cascade.Histories.Edits
