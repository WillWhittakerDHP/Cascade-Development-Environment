import Cascade.Support
import Cascade.Answer.Field
import Mathlib.Tactic

/-!
# B007 · Edit targets: occurrence, standing, content and law over event histories

Nothing here is adopted.  Checked on release 1.0.1 (build 1.0.1+lean4.36.0); imports only
`Cascade.Support` (`Cascade.Support.fam`) and `Cascade.Answer.Field` from the release, and Mathlib.

**Model.**  A history is a list of events (`Ev`): `assert e c law` (an occurrence with content `c`
read through `law`, adding one admitted occurrence of `e`), `infer e c law` (an occurrence with
content but no admitted occurrence: its standing comes only from justifications), `withdraw e` and
`readmit e` (remove / add one admitted occurrence; RR13 multiplicity semantics), `correct e c`
(new content; dependents treated by a `Policy`), `relaw e law` (an objection to the law), and
`reply a` (an answer given, as an occurrence).  The state (`St`) keeps admitted-occurrence counts,
contents and laws; justifications are fixed in a `Setup` (B3-A10 `JInquiry`, restated).  `In` is
A10's least fixed point; `fam` is Book I's `Cascade.Support.fam` of the tokens in.  `Warranted R s a`:
`a` is an acceptable reply in every admitted situation (mention-some, response relation `R`).

* `Q1 h k` reads the occurrence at position `k` (which answer was named).
* `Q2 h k` (frozen, as-of): that reply was warranted by the state of the prefix before it
  (A10 `asOf` with `obs` = warrant).  `Q2reread` evaluates it against the present state.
* `Q3 h`: the replies warranted now.

Sources restated (not imported): B3-A10 at exp:166b6d6fe010d55a2608a99d45c5cd3b2bdd877b,
`COMMISSIONS/B3-A10/histories/{Justification,Revision,CriticProbe}.lean`; A07 frozen/re-read at
exp:889866c907bca42fe451dee24dec5665bdd3e8f1; RR13.withdraw_duplicate at exp:5014b89873ac318c8bf742b2ca197a08e144002b.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace B007.EditTargets

open Classical

/-! ## The model -/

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

noncomputable def step (S : Setup M E) (pol : Policy E C) (s : St M E C) : Ev M E C A → St M E C
  | .assert e c L => ⟨Function.update s.cnt e (s.cnt e + 1), Function.update s.content e (some c),
      Function.update s.law e L⟩
  | .infer e c L => ⟨s.cnt, Function.update s.content e (some c), Function.update s.law e L⟩
  | .withdraw e => { s with cnt := Function.update s.cnt e (s.cnt e - 1) }
  | .readmit e => { s with cnt := Function.update s.cnt e (s.cnt e + 1) }
  | .correct e c => { s with content := fun d =>
      (if d = e then some c else (if S.Dep d e then (s.content d).map (pol d c) else s.content d)) }
  | .relaw e L => { s with law := Function.update s.law e L }
  | .reply _ => s

noncomputable def run (S : Setup M E) (pol : Policy E C) (h : History M E C A) : St M E C :=
  h.foldl (step S pol) St.init

def env (s : St M E C) : Set E := {t | 0 < s.cnt t}

inductive In (S : Setup M E) (D : Set E) : E → Prop
  | asserted {t : E} : t ∈ D → In S D t
  | derived {t : E} {B : Set E} : B ∈ S.just t → (∀ u ∈ B, In S D u) → In S D t

def cond (s : St M E C) (t : E) (m : M) : Prop := ∀ c, s.content t = some c → s.law t c m

def fam (S : Setup M E) (s : St M E C) : Set M :=
  Cascade.Support.fam S.base (cond s) {t | In S (env s) t}

def Warranted (S : Setup M E) (R : M → A → Prop) (s : St M E C) (a : A) : Prop := ∀ m ∈ fam S s, R m a

def Resolved (S : Setup M E) (R : M → A → Prop) (s : St M E C) : Prop := ∃ a, Warranted S R s a

def replyOf : Ev M E C A → Option A
  | .reply a => some a
  | _ => none

def Q1 (h : History M E C A) (k : ℕ) : Option A := h[k]?.bind replyOf

def Q2 (S : Setup M E) (pol : Policy E C) (R : M → A → Prop) (h : History M E C A) (k : ℕ) : Prop :=
  ∃ a, Q1 h k = some a ∧ Warranted S R (run S pol (h.take k)) a

def Q2reread (S : Setup M E) (pol : Policy E C) (R : M → A → Prop) (h : History M E C A) (k : ℕ) :
    Prop :=
  ∃ a, Q1 h k = some a ∧ Warranted S R (run S pol h) a

def Q3 (S : Setup M E) (pol : Policy E C) (R : M → A → Prop) (h : History M E C A) : Set A :=
  {a | Warranted S R (run S pol h) a}

/-! ## General facts -/

theorem mem_fam (S : Setup M E) (s : St M E C) (m : M) :
    m ∈ fam S s ↔ m ∈ S.base ∧ ∀ t, In S (env s) t → cond s t m := Iff.rfl

theorem in_mono {S : Setup M E} {D D' : Set E} (h : D ⊆ D') {t : E} (ht : In S D t) : In S D' t := by
  induction ht with
  | asserted hm => exact In.asserted (h hm)
  | derived hB _ ih => exact In.derived hB ih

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
    · exact In.asserted h
    · exact In.derived hB fun u hu => In.asserted (hBD hu)

theorem run_append (S : Setup M E) (pol : Policy E C) (h more : History M E C A) :
    run S pol (h ++ more) = more.foldl (step S pol) (run S pol h) := by
  simp [run, List.foldl_append]

/-! ## Target 1: invariance -/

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

theorem Q1_of_event_eq (h h' : History M E C A) (k : ℕ) (he : h[k]? = h'[k]?) : Q1 h k = Q1 h' k := by
  simp [Q1, he]

theorem Q2_append_lt (S : Setup M E) (pol : Policy E C) (R : M → A → Prop) (h more : History M E C A)
    {k : ℕ} (hk : k < h.length) : Q2 S pol R (h ++ more) k ↔ Q2 S pol R h k := by
  simp only [Q2, Q1_append_lt h more hk, List.take_append_of_le_length hk.le]

theorem Q2_append_noReply (S : Setup M E) (pol : Policy E C) (R : M → A → Prop) (h more : History M E C A)
    (hm : ∀ ev ∈ more, replyOf ev = none) (k : ℕ) : Q2 S pol R (h ++ more) k ↔ Q2 S pol R h k := by
  by_cases hk : k < h.length
  · exact Q2_append_lt S pol R h more hk
  · have hk' : h.length ≤ k := Nat.le_of_not_lt hk
    have h0 : Q1 h k = none := by simp [Q1, List.getElem?_eq_none hk']
    simp only [Q2, Q1_append_noReply h more hm k, h0, reduceCtorEq, false_and, exists_false]

theorem run_append_reply (S : Setup M E) (pol : Policy E C) (h : History M E C A) (a : A) :
    run S pol (h ++ [.reply a]) = run S pol h := by
  simp [run_append, step]

theorem Q3_append_reply (S : Setup M E) (pol : Policy E C) (R : M → A → Prop) (h : History M E C A) (a : A) :
    Q3 S pol R (h ++ [.reply a]) = Q3 S pol R h := by
  simp [Q3, run_append_reply]

theorem Q2reread_iff (S : Setup M E) (pol : Policy E C) (R : M → A → Prop) (h : History M E C A) (k : ℕ) :
    Q2reread S pol R h k ↔ ∃ a, Q1 h k = some a ∧ a ∈ Q3 S pol R h := Iff.rfl

/-- Appending a reply creates a new occurrence: the positional hypothesis of `Q1_append_lt` is needed. -/
theorem Q1_append_reply_new (a : A) : Q1 ([] : History M E C A) 0 = none ∧
    Q1 (([] : History M E C A) ++ [.reply a]) 0 = some a := by
  simp [Q1, replyOf]

/-! ## Target 3 (general): withdraw-then-readmit -/

theorem step_withdraw_readmit (S : Setup M E) (pol : Policy E C) (s : St M E C) (e : E)
    (hpos : 0 < s.cnt e) :
    step (A := A) S pol (step (A := A) S pol s (.withdraw e)) (.readmit e) = s := by
  obtain ⟨cnt, content, law⟩ := s
  simp only [step, Function.update_self, Function.update_idem, St.mk.injEq, and_true]
  rw [Nat.sub_add_cancel hpos]
  exact Function.update_eq_self e cnt

theorem run_withdraw_readmit (S : Setup M E) (pol : Policy E C) (h : History M E C A) (e : E)
    (hpos : 0 < (run S pol h).cnt e) :
    run S pol (h ++ [.withdraw e, .readmit e]) = run S pol h := by
  rw [run_append]
  exact step_withdraw_readmit S pol _ e hpos

/-- Everything that reads only the state (family, warranted replies, `Q3`, standing) is unchanged. -/
theorem withdraw_readmit_invisible (S : Setup M E) (pol : Policy E C) (R : M → A → Prop)
    (h : History M E C A) (e : E) (hpos : 0 < (run S pol h).cnt e) :
    fam S (run S pol (h ++ [.withdraw e, .readmit e])) = fam S (run S pol h) ∧
      Q3 S pol R (h ++ [.withdraw e, .readmit e]) = Q3 S pol R h ∧
      (∀ t, In S (env (run S pol (h ++ [.withdraw e, .readmit e]))) t ↔ In S (env (run S pol h)) t) := by
  simp only [Q3, run_withdraw_readmit S pol h e hpos, implies_true, and_self]

/-- ...but the history itself is not unchanged. -/
theorem withdraw_readmit_history_ne (h : History M E C A) (e : E) :
    h ++ [.withdraw e, .readmit e] ≠ h := by
  intro heq
  have := congrArg List.length heq
  simp at this

/-- Withdrawal removes one occurrence (RR13.withdraw_duplicate, restated): an entry asserted twice
still stands after one withdrawal. -/
theorem withdraw_one_occurrence (S : Setup M E) (pol : Policy E C) (h : History M E C A) (e : E) (c : C)
    (L : C → M → Prop) :
    0 < (run S pol (h ++ [.assert e c L, .assert e c L, .withdraw e])).cnt e := by
  simp [run_append, step]

/-! ## Target 2 (general): a law objection touches neither occurrence nor reading -/

theorem step_relaw (S : Setup M E) (pol : Policy E C) (s : St M E C) (e : E) (L : C → M → Prop) :
    (step (A := A) S pol s (.relaw e L)).cnt = s.cnt ∧
      (step (A := A) S pol s (.relaw e L)).content = s.content ∧
      (step (A := A) S pol s (.relaw e L)).law e = L := by
  simp [step]

/-! ## Target 4 (general): policies matter only through corrections -/

def isCorrect : Ev M E C A → Bool
  | .correct _ _ => true
  | _ => false

theorem step_policy_irrelevant (S : Setup M E) (pol pol' : Policy E C) (s : St M E C) (ev : Ev M E C A)
    (hev : isCorrect ev = false) : step S pol s ev = step S pol' s ev := by
  cases ev <;> simp_all [step, isCorrect]

theorem run_policy_irrelevant (S : Setup M E) (pol pol' : Policy E C) (h : History M E C A)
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

namespace Valves

abbrev VM := Fin 2 → Bool

def S : Setup VM (Fin 2) := ⟨Set.univ, fun _ => ∅⟩

def ind (i : Fin 2) : Bool → VM → Prop := fun c m => m i = c

def R : VM → Fin 2 → Prop := fun m a => m a = true

def pol : Policy (Fin 2) Bool := fun _ _ o => o

theorem in_S (D : Set (Fin 2)) (t : Fin 2) : In S D t ↔ t ∈ D := by
  rw [in_iff_of_flat S (by simp [S]) D t]; simp [S]

theorem mem_famS (s : St VM (Fin 2) Bool) (m : VM) :
    m ∈ fam S s ↔ ∀ t, 0 < s.cnt t → cond s t m := by
  rw [mem_fam]; simp only [in_S, env, Set.mem_ofPred_eq]; simp [S]

theorem dep_S (d e : Fin 2) : ¬ S.Dep d e := by simp [Setup.Dep, S]

abbrev H := History VM (Fin 2) Bool (Fin 2)

def h0 : H := [.assert 0 true (ind 0), .assert 1 true (ind 1), .reply 0]
def hW : H := h0 ++ [.withdraw 0]
def hC : H := h0 ++ [.correct 0 false]

theorem fam_h0 : fam S (run S pol h0) = {m | m 0 = true ∧ m 1 = true} := by
  ext m
  simp [mem_famS, h0, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two]

theorem fam_hW : fam S (run S pol hW) = {m | m 1 = true} := by
  ext m
  simp [mem_famS, hW, h0, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two]

theorem fam_hC : fam S (run S pol hC) = {m | m 0 = false ∧ m 1 = true} := by
  ext m
  simp [mem_famS, hC, h0, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two, dep_S]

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

/-- **Target 1, Q3**: the present recommendation is not invariant under appending a withdrawal. -/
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

/-- **Target 1, frozen against re-read**: after a withdrawal the frozen Q2 still says the reply was
warranted when made; the re-read reading says it is not. -/
theorem frozen_vs_reread_withdraw : Q2 S pol R hW 2 ∧ ¬ Q2reread S pol R hW 2 := by
  refine ⟨(Q2_append_lt S pol R h0 _ (by simp [h0])).2 Q2_h0, ?_⟩
  rintro ⟨a, ha, hw⟩
  have ha' : a = 0 := by simp [Q1, hW, h0, replyOf] at ha; exact ha.symm
  subst ha'
  have : (0 : Fin 2) ∈ Q3 S pol R hW := hw
  rw [Q3_hW] at this; simp at this

/-- **Target 5**: the mention-some demand "name an open valve" is resolved before and after correcting
entry 0 from open to closed; the warranted replies shrink from both valves to valve 1; the given
reply (valve 0) was warranted when made (frozen) and is not warranted now (re-read). -/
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

/-! ### Target 2: law against reading -/

def hL : H := [.assert 0 true (ind 0), .reply 0]
/-- Objection removes the indicator law (the reading no longer constrains anything). -/
def hLdrop : H := hL ++ [.relaw 0 (fun _ _ => True)]
/-- Objection replaces the law: the reading "open" was about valve 1. -/
def hLswap : H := hL ++ [.relaw 0 (ind 1)]

theorem fam_hL : fam S (run S pol hL) = {m | m 0 = true} := by
  ext m; simp [mem_famS, hL, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two]

theorem fam_hLdrop : fam S (run S pol hLdrop) = Set.univ := by
  ext m; simp [mem_famS, hLdrop, hL, run, step, St.init, Function.update_apply, cond]

theorem fam_hLswap : fam S (run S pol hLswap) = {m | m 1 = true} := by
  ext m
  simp [mem_famS, hLswap, hL, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two]

/-- **Target 2.**  Dropping or replacing entry 0's law keeps its occurrence (the event list is extended,
not edited), its reading (content) and its standing, and the named reply; it changes the admitted
family. -/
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

/-! ### Target 3: the history sees what the state forgets -/

def hN : H := [.assert 0 true (ind 0), .reply 0]
def hI : H := [.assert 0 true (ind 0), .withdraw 0, .reply 0, .readmit 0]

theorem fam_hN : fam S (run S pol hN) = {m | m 0 = true} := by
  ext m; simp [mem_famS, hN, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two]

theorem fam_hI : fam S (run S pol hI) = {m | m 0 = true} := by
  ext m; simp [mem_famS, hI, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two]

/-- **Target 3, history side.**  `hI` withdraws entry 0, gives the reply, and readmits entry 0; `hN`
never withdraws.  Same present family, same present recommendations, same named valve; but the frozen
Q2 reads the withdrawal: the reply in `hI` was not warranted when made. -/
theorem history_sees_withdrawal :
    fam S (run S pol hI) = fam S (run S pol hN) ∧ Q3 S pol R hI = Q3 S pol R hN ∧
      Q1 hI 2 = Q1 hN 1 ∧ Q2 S pol R hN 1 ∧ ¬ Q2 S pol R hI 2 := by
  refine ⟨by rw [fam_hI, fam_hN], by simp only [Q3, Warranted, fam_hI, fam_hN], rfl, ?_, ?_⟩
  · refine ⟨0, rfl, fun m hm => ?_⟩
    have e : run S pol (hN.take 1 ++ [.reply 0]) = run S pol (hN.take 1) := run_append_reply S pol _ 0
    change m ∈ fam S (run S pol (hN.take 1)) at hm
    rw [← e] at hm
    change m ∈ fam S (run S pol hN) at hm
    rw [fam_hN] at hm; exact hm
  · rintro ⟨a, ha, hw⟩
    have ha' : a = 0 := by simp [Q1, hI, replyOf] at ha; exact ha.symm
    subst ha'
    have hm : (fun _ => false : VM) ∈ fam S (run S pol (hI.take 2)) := by
      simp [mem_famS, hI, run, step, St.init, Function.update_apply, Fin.forall_fin_two]
    exact absurd (hw _ hm) (by simp [R])

end Valves

/-! ## Target 3: copy against independent grounds -/

namespace CopyEx

def S : Setup Bool (Fin 3) := ⟨Set.univ, fun t => if t = 1 then {{0}} else ∅⟩

def L : Bool → Bool → Prop := fun c m => m = c

def pol : Policy (Fin 3) Bool := fun _ _ o => o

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
    m ∈ fam S s ↔ ∀ t, (0 < s.cnt t ∨ (t = 1 ∧ 0 < s.cnt 0)) → cond s t m := by
  rw [mem_fam]; simp only [in_S, env, Set.mem_ofPred_eq]; simp [S]

/-- Entry 1 copies entry 0: same content, justified by 0, never asserted. -/
def hc : H := [.assert 0 true L, .infer 1 true L]
/-- Entry 2 says the same on independent grounds. -/
def hi : H := [.assert 0 true L, .assert 2 true L]

theorem fam_hc : fam S (run S pol hc) = {true} := by
  ext m; simp [mem_famC, hc, run, step, St.init, Function.update_apply, cond, L, Fin.forall_fin_succ]

theorem fam_hi : fam S (run S pol hi) = {true} := by
  ext m; simp [mem_famC, hi, run, step, St.init, Function.update_apply, cond, L, Fin.forall_fin_succ]

theorem fam_hc_w : fam S (run S pol (hc ++ [.withdraw 0])) = Set.univ := by
  ext m; simp [mem_famC, hc, run, step, St.init, Function.update_apply, cond, L, Fin.forall_fin_succ]

theorem fam_hi_w : fam S (run S pol (hi ++ [.withdraw 0])) = {true} := by
  ext m; simp [mem_famC, hi, run, step, St.init, Function.update_apply, cond, L, Fin.forall_fin_succ]

/-- **Target 3 (A10 `Copy.copy_vs_independent`, `Copy.readmit_restores_copy`, restated).**  Copy and
independent report give the same family; withdrawing the original loses the copy (the family reopens)
and keeps the independent report; withdraw-then-readmit restores both states exactly. -/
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

/-- **The standing hypothesis of `run_withdraw_readmit` is needed.**  An entry made but not admitted
(count 0): withdraw-then-readmit admits it and changes the family. -/
theorem withdraw_readmit_needs_standing :
    (run S pol ([.infer 0 true L] : H)).cnt 0 = 0 ∧
      fam S (run S pol ([.infer 0 true L] : H)) = Set.univ ∧
      fam S (run S pol (([.infer 0 true L] : H) ++ [.withdraw 0, .readmit 0])) = {true} := by
  refine ⟨rfl, ?_, ?_⟩ <;> ext m <;>
    simp [mem_famC, run, step, St.init, Function.update_apply, cond, L, Fin.forall_fin_succ]

end CopyEx

/-! ## Target 4: correction needs a policy (A10 7 → 3) -/

namespace Correct

abbrev P := ℕ → Prop

/-- `0` premise; `1` an inference from it; `2` a copy of it; `3` a fresh slot. -/
def S : Setup ℕ (Fin 4) := ⟨Set.univ, fun t => if t = 1 ∨ t = 2 then {{0}} else ∅⟩

def idL : P → ℕ → Prop := fun c m => c m

abbrev H := History ℕ (Fin 4) P Unit

/-- Dependents keep what they said. -/
def stale : Policy (Fin 4) P := fun _ _ o => o
/-- A copy keeps what its original said (as a dependent-token policy, the same update as `stale`). -/
def snapshot : Policy (Fin 4) P := fun _ _ o => o
/-- Dependents recompute from the corrected premise by their own rule `r`. -/
def rederive (r : Fin 4 → P → P) : Policy (Fin 4) P := fun d p _ => r d p
/-- Dependents take the corrected premise's content. -/
def reference : Policy (Fin 4) P := fun _ p _ => p

/-- The inference rule of A10's critic (`RevisionProbe.rule`). -/
def rule (p : P) : P := fun m => (∀ m', p m' → 5 < m') → 5 < m

/-- Re-derivation: the inference by `rule`, the copy by copying. -/
def r71 : Fin 4 → P → P := fun d p => if d = 1 then rule p else p

theorem stale_eq_snapshot : stale = snapshot := rfl
theorem reference_eq_rederive_id : reference = rederive (fun _ p => p) := rfl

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
    m ∈ fam S s ↔ ∀ t, (0 < s.cnt t ∨ ((t = 1 ∨ t = 2) ∧ 0 < s.cnt 0)) → cond s t m := by
  rw [mem_fam]; simp only [in_S, env, Set.mem_ofPred_eq]; simp [S]

theorem dep_S (d : Fin 4) : S.Dep d 0 ↔ (d = 1 ∨ d = 2) := by
  by_cases hd : d = 1 ∨ d = 2 <;> simp [Setup.Dep, S, hd]

/-- Before correction (A10 critic `rederived_original`): the reading is 7. -/
theorem fam_pre (pol : Policy (Fin 4) P) : fam S (run S pol pre) = {7} := by
  ext m
  simp only [mem_famK, Set.mem_singleton_iff]
  constructor
  · intro hm
    have := hm 0 (Or.inl (by simp [pre, run, step, St.init]))
    simpa [cond, pre, run, step, St.init, Function.update_apply, idL] using this
  · rintro rfl t -
    fin_cases t <;> simp [cond, pre, run, step, St.init, Function.update_apply, idL]

theorem fam_h_keep (pol : Policy (Fin 4) P) (hpol : ∀ d p o, pol d p o = o) :
    fam S (run S pol h) = ∅ := by
  ext m
  simp only [mem_famK, Set.mem_empty_iff_false, iff_false]
  intro hm
  have h0 := hm 0 (Or.inl (by simp [h, pre, run, step, St.init]))
  have h1 := hm 1 (Or.inr ⟨Or.inl rfl, by simp [h, pre, run, step, St.init]⟩)
  simp [cond, h, pre, run, step, St.init, Function.update_apply, idL, hpol, dep_S] at h0 h1
  omega

theorem fam_h_stale : fam S (run S stale h) = ∅ := fam_h_keep stale fun _ _ _ => rfl
theorem fam_h_snapshot : fam S (run S snapshot h) = ∅ := fam_h_keep snapshot fun _ _ _ => rfl

theorem fam_h_reference : fam S (run S reference h) = {3} := by
  ext m
  simp only [mem_famK, Set.mem_singleton_iff]
  constructor
  · intro hm
    have := hm 0 (Or.inl (by simp [h, pre, run, step, St.init]))
    simpa [cond, h, pre, run, step, St.init, Function.update_apply, idL] using this
  · rintro rfl t -
    fin_cases t <;> simp [cond, h, pre, run, step, St.init, Function.update_apply, idL, dep_S, reference]

theorem fam_h_rederive : fam S (run S (rederive r71) h) = {3} := by
  ext m
  simp only [mem_famK, Set.mem_singleton_iff]
  constructor
  · intro hm
    have := hm 0 (Or.inl (by simp [h, pre, run, step, St.init]))
    simpa [cond, h, pre, run, step, St.init, Function.update_apply, idL] using this
  · rintro rfl t -
    fin_cases t <;> simp [cond, h, pre, run, step, St.init, Function.update_apply, idL, dep_S, rederive, r71, rule]

/-- A10 critic `rederive_eq_withdraw_admit`: withdrawing the premise and admitting a fresh entry "3". -/
theorem fam_hwa (pol : Policy (Fin 4) P) : fam S (run S pol hwa) = {3} := by
  ext m
  simp only [mem_famK, Set.mem_singleton_iff]
  constructor
  · intro hm
    have := hm 3 (Or.inl (by simp [hwa, pre, run, step, St.init, Function.update_apply]))
    simpa [cond, hwa, pre, run, step, St.init, Function.update_apply, idL] using this
  · rintro rfl t ht
    fin_cases t <;> simp_all [cond, hwa, pre, run, step, St.init, Function.update_apply, idL]

/-- Re-derivation and reference agree on the family but not on what the inference now says. -/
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

/-- **Target 4.**  Stale and snapshot coincide (as policies, definitionally); re-derivation and
reference coincide on the family (`{3}`) and with withdraw-then-admit, but not on contents; the two
classes differ.  So a history containing a correction does not determine a family without a policy. -/
theorem correction_needs_policy :
    fam S (run S stale h) = ∅ ∧ fam S (run S snapshot h) = ∅ ∧
      fam S (run S reference h) = {3} ∧ fam S (run S (rederive r71) h) = {3} ∧
      fam S (run S stale hwa) = {3} ∧
      ¬ ∃ F : H → Set ℕ, ∀ pol, fam S (run S pol h) = F h := by
  refine ⟨fam_h_stale, fam_h_snapshot, fam_h_reference, fam_h_rederive, fam_hwa stale, ?_⟩
  rintro ⟨F, hF⟩
  have e := (hF stale).trans (hF reference).symm
  rw [fam_h_stale, fam_h_reference] at e
  have : (3 : ℕ) ∈ (∅ : Set ℕ) := e ▸ rfl
  exact this

end Correct

end B007.EditTargets
