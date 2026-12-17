import Cascade.Answer.Scope
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Basic

/-!
# Research.SettingSum — a finite sum of settings is a setting (B1-A06, formalizer-2)

Given an index type `ι : Type` listed by `is` (complete, without repetition) and settings
`S : ι → Setting`, `SettingSum.sum` has questions `Σ i, (S i).Q`, answers `Σ i, (S i).A`, correctness
requiring the same index (`SumCorrect`), identifiers `Σ i, (S i).Id`, policies `∀ i, (S i).Policy`
(independent per summand), validation by the summand, and as registry the summands' registries lifted
and concatenated in the order of `is`.  A lifted route of summand `j` fails its class test on every
question of another summand.

What transfers exactly: answers and route identifiers (tagged by the index), validation refusals,
functionality (iff), accounts (claim by claim, same kinds).  What does not: the trial log of a refusal
after validation in the sum lists the routes of *every* summand (the foreign ones with
`outsideClass`), because a setting's registry cannot depend on the question.  Catalogues and the
scope report: `SettingSumScope.lean`.
-/

set_option linter.unusedSectionVars false

namespace Cascade.Answer.SettingSum

open Cascade.Answer

variable {ι : Type} [DecidableEq ι] (S : ι → Setting)

/-- Correctness in the sum: the answer is in the question's own summand, and correct there. -/
inductive SumCorrect : (Σ i, (S i).Q) → (Σ i, (S i).A) → Prop
  | mk (i : ι) (q : (S i).Q) (a : (S i).A) : (S i).Correct q a → SumCorrect ⟨i, q⟩ ⟨i, a⟩

variable {S}

theorem sigma_mk_inj {β : ι → Type} {i : ι} {x y : β i} (h : (⟨i, x⟩ : Σ j, β j) = ⟨i, y⟩) : x = y := by
  cases h; rfl

theorem sumCorrect_cases {i : ι} {q : (S i).Q} {B : Σ j, (S j).A} (h : SumCorrect S ⟨i, q⟩ B) :
    ∃ b, B = ⟨i, b⟩ ∧ (S i).Correct q b := by
  generalize hQ : (⟨i, q⟩ : Σ j, (S j).Q) = Q at h
  cases h with
  | mk j q' b hb => cases hQ; exact ⟨b, rfl, hb⟩

theorem sumCorrect_iff {i : ι} {q : (S i).Q} {a : (S i).A} :
    SumCorrect S ⟨i, q⟩ ⟨i, a⟩ ↔ (S i).Correct q a := by
  constructor
  · intro h
    obtain ⟨b, e, hb⟩ := sumCorrect_cases h
    rw [sigma_mk_inj e]; exact hb
  · exact SumCorrect.mk i q a

variable (S)

/-- Read a question of summand `i`; `d` on any other summand. -/
def onIdx {β : Type} (i : ι) (f : (S i).Q → β) (d : β) : (Σ j, (S j).Q) → β
  | ⟨j, q⟩ => if h : j = i then f (h ▸ q) else d

variable {S}

@[simp] theorem onIdx_self {β : Type} (i : ι) (f : (S i).Q → β) (d : β) (q : (S i).Q) :
    onIdx S i f d ⟨i, q⟩ = f q := by simp [onIdx]

theorem onIdx_ne {β : Type} {i j : ι} (f : (S i).Q → β) (d : β) (q : (S j).Q) (h : j ≠ i) :
    onIdx S i f d ⟨j, q⟩ = d := by simp [onIdx, h]

variable (S)

/-- Lift the outcome of a route of summand `i`. -/
def liftOutR (i : ι) : RouteOut (S i).A → RouteOut (Σ j, (S j).A)
  | .answer a => .answer ⟨i, a⟩
  | .decline d => .decline d

/-- **A route of summand `i`, lifted to the sum.** -/
def liftRoute (i : ι) (rt : Route (S i).Id (S i).Q (S i).A (S i).Correct) :
    Route (Σ j, (S j).Id) (Σ j, (S j).Q) (Σ j, (S j).A) (SumCorrect S) where
  id := ⟨i, rt.id⟩
  Pre := fun Q => ∃ q, Q = ⟨i, q⟩ ∧ rt.Pre q
  cls := onIdx S i rt.cls false
  cls_sound := by
    rintro ⟨j, q⟩ h
    by_cases hj : j = i
    · subst hj; simp only [onIdx_self] at h; exact ⟨q, rfl, rt.cls_sound q h⟩
    · rw [onIdx_ne _ _ _ hj] at h; cases h
  exec := onIdx S i (fun q => liftOutR S i (rt.exec q)) (.decline (.outsideClass "another setting"))
  agree := by
    rintro Q A ⟨q, rfl, hp⟩ he
    simp only [onIdx_self] at he
    cases h : rt.exec q with
    | answer a =>
      rw [h] at he; simp only [liftOutR, RouteOut.answer.injEq] at he; subst he
      exact SumCorrect.mk i q a (rt.agree q a hp h)
    | decline d => rw [h] at he; simp [liftOutR] at he

variable {S}

@[simp] theorem liftRoute_id (i : ι) (rt : Route (S i).Id (S i).Q (S i).A (S i).Correct) :
    (liftRoute S i rt).id = ⟨i, rt.id⟩ := rfl

@[simp] theorem liftRoute_cls_self (i : ι) (rt : Route (S i).Id (S i).Q (S i).A (S i).Correct) (q : (S i).Q) :
    (liftRoute S i rt).cls ⟨i, q⟩ = rt.cls q := by simp [liftRoute]

@[simp] theorem liftRoute_exec_self (i : ι) (rt : Route (S i).Id (S i).Q (S i).A (S i).Correct) (q : (S i).Q) :
    (liftRoute S i rt).exec ⟨i, q⟩ = liftOutR S i (rt.exec q) := by simp [liftRoute]

theorem liftRoute_cls_ne {i j : ι} (rt : Route (S i).Id (S i).Q (S i).A (S i).Correct) (q : (S j).Q)
    (h : j ≠ i) : (liftRoute S i rt).cls ⟨j, q⟩ = false := onIdx_ne _ _ _ h

theorem liftOutR_answer {i : ι} {o : RouteOut (S i).A} {A : Σ j, (S j).A} (h : liftOutR S i o = .answer A) :
    ∃ a, o = .answer a ∧ A = ⟨i, a⟩ := by
  cases o with
  | answer a => simp only [liftOutR, RouteOut.answer.injEq] at h; exact ⟨a, rfl, h.symm⟩
  | decline d => simp [liftOutR] at h

theorem liftOutR_decline {i : ι} {o : RouteOut (S i).A} {d : Decline} (h : liftOutR S i o = .decline d) :
    o = .decline d := by
  cases o with
  | answer a => simp [liftOutR] at h
  | decline d' => simp only [liftOutR, RouteOut.decline.injEq] at h; rw [h]

variable (S)

/-- The registry of the sum under a product policy. -/
def sumRegistry (is : List ι) (P : ∀ i, (S i).Policy) :
    List (Route (Σ j, (S j).Id) (Σ j, (S j).Q) (Σ j, (S j).A) (SumCorrect S)) :=
  is.flatMap fun i => ((S i).registry (P i)).map (liftRoute S i)

variable {S}

theorem sumRegistry_ids (is : List ι) (P : ∀ i, (S i).Policy) :
    (sumRegistry S is P).map (·.id) =
      is.flatMap fun i => (((S i).registry (P i)).map (·.id)).map (fun r => (⟨i, r⟩ : Σ j, (S j).Id)) := by
  simp [sumRegistry, List.map_flatMap, Function.comp_def]

theorem sigma_map_nodup {β : ι → Type} (i : ι) {l : List (β i)} (h : l.Nodup) :
    (l.map (fun x => (⟨i, x⟩ : Σ j, β j))).Nodup :=
  h.map (fun _ _ e => sigma_mk_inj e)

theorem mem_sumRegistry {is : List ι} (complete : ∀ i, i ∈ is) {P : ∀ i, (S i).Policy} {i : ι}
    {rt : Route (S i).Id (S i).Q (S i).A (S i).Correct} (h : rt ∈ (S i).registry (P i)) :
    liftRoute S i rt ∈ sumRegistry S is P :=
  List.mem_flatMap.2 ⟨i, complete i, List.mem_map.2 ⟨rt, h, rfl⟩⟩

theorem mem_sumRegistry_iff {is : List ι} {P : ∀ i, (S i).Policy} {R} :
    R ∈ sumRegistry S is P ↔ ∃ j ∈ is, ∃ rt ∈ (S j).registry (P j), R = liftRoute S j rt := by
  simp only [sumRegistry, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨j, hj, rt, hrt, rfl⟩; exact ⟨j, hj, rt, hrt, rfl⟩
  · rintro ⟨j, hj, rt, hrt, rfl⟩; exact ⟨j, hj, rt, hrt, rfl⟩

variable (S)

/-- **The sum of settings**, for an index type listed by `is`. -/
def sum (name : String) [Repr ι] (is : List ι) (complete : ∀ i, i ∈ is) (nodup : is.Nodup) : Setting where
  name := name
  Q := Σ i, (S i).Q
  A := Σ i, (S i).A
  Correct := SumCorrect S
  Id := Σ i, (S i).Id
  routes := is.flatMap fun i => (S i).routes.map (fun r => ⟨i, r⟩)
  routes_complete := by
    rintro ⟨i, r⟩
    exact List.mem_flatMap.2 ⟨i, complete i, List.mem_map.2 ⟨r, (S i).routes_complete r, rfl⟩⟩
  info := fun r => (S r.1).info r.2
  Policy := ∀ i, (S i).Policy
  default := fun i => (S i).default
  validate := fun Q => (S Q.1).validate Q.2
  registry := sumRegistry S is
  distinct := by
    intro P
    rw [sumRegistry_ids, List.nodup_flatMap]
    refine ⟨fun i _ => sigma_map_nodup i ((S i).distinct (P i)), ?_⟩
    refine nodup.imp_of_mem ?_
    intro i j _ _ hij
    simp only [Function.onFun]
    intro x hx hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, e⟩ := List.mem_map.1 hy
    exact hij (congrArg Sigma.fst e).symm

section Door

variable {S} [Repr ι] {name : String} {is : List ι} {complete : ∀ i, i ∈ is} {nodup : is.Nodup}

/-! ## Functionality -/

/-- **The sum is functional exactly when every summand is.** -/
theorem sum_functional_iff : (sum S name is complete nodup).Functional ↔ ∀ i, (S i).Functional := by
  constructor
  · intro h i q a b ha hb
    exact sigma_mk_inj (h ⟨i, q⟩ ⟨i, a⟩ ⟨i, b⟩ (SumCorrect.mk i q a ha) (SumCorrect.mk i q b hb))
  · rintro h ⟨i, q⟩ A B ha hb
    obtain ⟨a, rfl, ha'⟩ := sumCorrect_cases ha
    obtain ⟨b, rfl, hb'⟩ := sumCorrect_cases hb
    rw [h i q a b ha' hb']

/-! ## The dispatcher of the sum -/

theorem sum_validate (i : ι) (q : (S i).Q) :
    (sum S name is complete nodup).validate ⟨i, q⟩ = (S i).validate q := rfl

theorem sum_registry (P : ∀ i, (S i).Policy) :
    (sum S name is complete nodup).registry P = sumRegistry S is P := rfl

/-- Routes whose class test fails are skipped, each logged as `outsideClass`. -/
theorem tryRoutes_skip {κ Q α : Type} {C : Q → α → Prop} (q : Q) :
    ∀ (xs ys : List (Route κ Q α C)) (t : List (κ × Decline)), (∀ r ∈ xs, r.cls q = false) →
      tryRoutes q (xs ++ ys) t =
        tryRoutes q ys ((xs.map (fun r => (r.id, Decline.outsideClass "class test failed"))).reverse ++ t)
  | [], ys, t, _ => by simp
  | x :: xs, ys, t, h => by
    have hx : x.cls q = false := h x List.mem_cons_self
    simp only [List.cons_append, tryRoutes, hx, Bool.false_eq_true, ↓reduceIte]
    rw [tryRoutes_skip q xs ys _ (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    simp

/-- A summand's first answer is the lifted block's first answer. -/
theorem tryRoutes_lift (i : ι) (q : (S i).Q) :
    ∀ (rs : List (Route (S i).Id (S i).Q (S i).A (S i).Correct))
      (ys : List (Route (Σ j, (S j).Id) (Σ j, (S j).Q) (Σ j, (S j).A) (SumCorrect S)))
      (t : List ((Σ j, (S j).Id) × Decline)) (u : List ((S i).Id × Decline)) {a : (S i).A} {r : (S i).Id},
      tryRoutes q rs u = .answered a r →
      tryRoutes (⟨i, q⟩ : Σ j, (S j).Q) (rs.map (liftRoute S i) ++ ys) t = .answered ⟨i, a⟩ ⟨i, r⟩
  | [], ys, t, u, a, r, h => by simp [tryRoutes] at h
  | x :: rs, ys, t, u, a, r, h => by
    simp only [List.map_cons, List.cons_append, tryRoutes, liftRoute_cls_self, liftRoute_exec_self]
    simp only [tryRoutes] at h
    by_cases hc : x.cls q = true
    · simp only [hc, ↓reduceIte] at h ⊢
      cases he : x.exec q with
      | answer a' =>
        rw [he] at h; simp only [Out.answered.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp [liftOutR]
      | decline d =>
        rw [he] at h; simp only [liftOutR]
        exact tryRoutes_lift i q rs ys _ _ h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact tryRoutes_lift i q rs ys _ _ h

theorem split_index {l : List ι} (hc : ∀ i, i ∈ l) (hn : l.Nodup) (i : ι) :
    ∃ l1 l2, l = l1 ++ i :: l2 ∧ i ∉ l1 := by
  obtain ⟨l1, l2, e⟩ := List.append_of_mem (hc i)
  refine ⟨l1, l2, e, fun hm => ?_⟩
  rw [e] at hn
  exact (List.nodup_cons.1 (List.nodup_middle.1 hn)).1 (List.mem_append_left _ hm)

theorem tryRoutes_sumRegistry {l : List ι} (hc : ∀ i, i ∈ l) (hn : l.Nodup) (P : ∀ i, (S i).Policy)
    {i : ι} {q : (S i).Q} {a : (S i).A} {r : (S i).Id}
    (h : tryRoutes q ((S i).registry (P i)) [] = .answered a r) :
    tryRoutes (⟨i, q⟩ : Σ j, (S j).Q) (sumRegistry S l P) [] = .answered ⟨i, a⟩ ⟨i, r⟩ := by
  obtain ⟨l1, l2, e, hni⟩ := split_index hc hn i
  subst e
  rw [sumRegistry, List.flatMap_append, List.flatMap_cons, tryRoutes_skip]
  · exact tryRoutes_lift i q _ _ _ _ h
  · intro R hR
    obtain ⟨j, hj, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨rt, -, rfl⟩ := List.mem_map.1 hR
    exact liftRoute_cls_ne rt q (fun e => hni (e ▸ hj))

/-- **An answer of a summand is the sum's answer**, with the same route, tagged by the index. -/
theorem sum_askWith_answered {P : ∀ i, (S i).Policy} {i : ι} {q : (S i).Q} {a : (S i).A} {r : (S i).Id}
    (h : (S i).askWith (P i) q = .answered a r) :
    (sum S name is complete nodup).askWith P ⟨i, q⟩ = .answered ⟨i, a⟩ ⟨i, r⟩ := by
  cases hv : (S i).validate q with
  | some d => rw [Setting.askWith_invalid hv] at h; cases h
  | none =>
    have h' : tryRoutes q ((S i).registry (P i)) [] = .answered a r := by
      unfold Setting.askWith dispatch at h; rw [hv] at h; exact h
    show dispatch (fun Q => (S Q.1).validate Q.2) (sumRegistry S is P) ⟨i, q⟩ = _
    unfold dispatch
    simp only [hv]
    exact tryRoutes_sumRegistry complete nodup P h'

/-- **A refusal after validation in a summand is one in the sum**; the sum's log lists every route of
every summand with its own reason (the foreign ones `outsideClass`). -/
theorem sum_askWith_refused {P : ∀ i, (S i).Policy} {i : ι} {q : (S i).Q} {t : List ((S i).Id × Decline)}
    (h : (S i).askWith (P i) q = .refused (.allDeclined t)) :
    (sum S name is complete nodup).askWith P ⟨i, q⟩ =
      .refused (.allDeclined ((sumRegistry S is P).map fun R => (R.id, R.reason ⟨i, q⟩))) := by
  have hv : (S i).validate q = none := by
    cases e : (S i).validate q with
    | none => rfl
    | some d => rw [Setting.askWith_invalid e] at h; cases h
  cases e : (sum S name is complete nodup).askWith P ⟨i, q⟩ with
  | answered A R =>
    exfalso
    obtain ⟨R', hm, -, hc, hx⟩ := Setting.askWith_inherits e
    obtain ⟨j, -, rt, hrt, rfl⟩ := (mem_sumRegistry_iff (is := is) (P := P) (R := R')).1 hm
    by_cases hji : i = j
    · subst hji
      have hc' : rt.cls q = true := by simpa using hc
      have hx' : liftOutR S i (rt.exec q) = .answer A := (liftRoute_exec_self i rt q).symm.trans hx
      obtain ⟨a, ha, -⟩ := liftOutR_answer hx'
      obtain ⟨d, hd, -⟩ := dispatch_refused_decline (validate := (S i).validate) h hrt hc'
      rw [ha] at hd; cases hd
    · have := liftRoute_cls_ne rt q hji
      rw [this] at hc; cases hc
  | refused rf =>
    cases rf with
    | invalid d =>
      exact absurd e (Setting.askWith_not_invalid (S := sum S name is complete nodup) (p := P) (q := ⟨i, q⟩)
        (show (sum S name is complete nodup).validate ⟨i, q⟩ = none from hv) d)
    | allDeclined t' => rw [Setting.askWith_refused_reasons e]; rfl

variable (S is) in
/-- The sum's reply, as a function of the summand's reply. -/
def upOut (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q) :
    Out (S i).Id (S i).A → Out (Σ j, (S j).Id) (Σ j, (S j).A)
  | .answered a r => .answered ⟨i, a⟩ ⟨i, r⟩
  | .refused (.invalid d) => .refused (.invalid d)
  | .refused (.allDeclined _) =>
    .refused (.allDeclined ((sumRegistry S is P).map fun R => (R.id, R.reason ⟨i, q⟩)))

/-- **The sum's dispatcher on a question of summand `i` is the summand's dispatcher**: the same answer
and route tagged by `i`, the same validation refusal, and a refusal after validation exactly when the
summand refuses after validation. -/
theorem sum_askWith (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q) :
    (sum S name is complete nodup).askWith P ⟨i, q⟩ = upOut S is P i q ((S i).askWith (P i) q) := by
  cases h : (S i).askWith (P i) q with
  | answered a r => exact sum_askWith_answered h
  | refused rf =>
    cases rf with
    | invalid d =>
      cases hv : (S i).validate q with
      | none => exact absurd h (Setting.askWith_not_invalid hv d)
      | some d' =>
        rw [Setting.askWith_invalid hv] at h; cases h
        exact Setting.askWith_invalid (S := sum S name is complete nodup) hv
    | allDeclined t => exact sum_askWith_refused h

/-- Answers correspond exactly. -/
theorem sum_askWith_answered_iff {P : ∀ i, (S i).Policy} {i : ι} {q : (S i).Q} {a : (S i).A} {r : (S i).Id} :
    (sum S name is complete nodup).askWith P ⟨i, q⟩ = .answered ⟨i, a⟩ ⟨i, r⟩ ↔
      (S i).askWith (P i) q = .answered a r := by
  rw [sum_askWith]
  constructor
  · intro h
    cases e : (S i).askWith (P i) q with
    | answered a' r' =>
      rw [e] at h; simp only [upOut] at h
      injection h with h1 h2
      rw [sigma_mk_inj h1, sigma_mk_inj h2]
    | refused rf => rw [e] at h; cases rf <;> simp [upOut] at h
  · intro h; rw [h]; rfl

/-- Every answer of the sum to a question of summand `i` is an answer of summand `i`. -/
theorem sum_askWith_answered_inv {P : ∀ i, (S i).Policy} {i : ι} {q : (S i).Q} {A : Σ j, (S j).A}
    {R : Σ j, (S j).Id} (h : (sum S name is complete nodup).askWith P ⟨i, q⟩ = .answered A R) :
    ∃ a r, A = ⟨i, a⟩ ∧ R = ⟨i, r⟩ ∧ (S i).askWith (P i) q = .answered a r := by
  rw [sum_askWith] at h
  cases e : (S i).askWith (P i) q with
  | answered a r =>
    rw [e] at h; simp only [upOut] at h
    injection h with h1 h2
    exact ⟨a, r, h1.symm, h2.symm, rfl⟩
  | refused rf => rw [e] at h; cases rf <;> simp [upOut] at h

/-! ## Accounts -/

theorem sum_answersAt {P : ∀ i, (S i).Policy} {i : ι} {r : (S i).Id} {q : (S i).Q}
    (h : (S i).AnswersAt (P i) r q) : (sum S name is complete nodup).AnswersAt P ⟨i, r⟩ ⟨i, q⟩ := by
  obtain ⟨hv, rt, hm, hid, hc, hd⟩ := h
  refine ⟨hv, liftRoute S i rt, mem_sumRegistry complete hm,
    show (⟨i, rt.id⟩ : Σ j, (S j).Id) = ⟨i, r⟩ by rw [hid], by simpa using hc, ?_⟩
  intro d e
  rw [liftRoute_exec_self] at e
  exact hd d (liftOutR_decline e)

theorem sum_coversAt {P : ∀ i, (S i).Policy} {i : ι} {r : (S i).Id} {q : (S i).Q}
    (h : (S i).CoversAt (P i) r q) : (sum S name is complete nodup).CoversAt P ⟨i, r⟩ ⟨i, q⟩ := by
  obtain ⟨hv, rt, hm, hid, hc, hd⟩ := h
  refine ⟨hv, liftRoute S i rt, mem_sumRegistry complete hm,
    show (⟨i, rt.id⟩ : Σ j, (S j).Id) = ⟨i, r⟩ by rw [hid], by simpa using hc, ?_⟩
  intro d e
  rw [liftRoute_exec_self] at e
  exact hd d (liftOutR_decline e)

variable (S) in
/-- The classification of the sum: the summand's class, tagged by the index. -/
def sumClassify (Acc : ∀ i, (S i).Account) (Q : Σ j, (S j).Q) : Σ j, (Acc j).Class :=
  ⟨Q.1, (Acc Q.1).classify Q.2⟩

/-- An allowance order of a summand, read on the sum's product policies at that summand. -/
def liftAbove (Acc : ∀ i, (S i).Account) {i : ι} {c : (Acc i).Class} {r : (S i).Id}
    (ab : (S i).AnswersAbove (fun q => (Acc i).classify q = c) r) :
    (sum S name is complete nodup).AnswersAbove (fun Q => sumClassify S Acc Q = ⟨i, c⟩) ⟨i, r⟩ where
  le := fun P P' => ab.le (P i) (P' i)
  le_refl := fun P => ab.le_refl (P i)
  order := ab.order
  enough := by
    rintro ⟨j, q⟩ hq
    simp only [sumClassify] at hq
    cases hq
    obtain ⟨p₀, hp⟩ := ab.enough q rfl
    refine ⟨Function.update (fun k => (S k).default) i p₀, fun P hP => sum_answersAt (hp (P i) ?_)⟩
    simpa [Function.update_self] using hP

/-- A summand's claim on one class, lifted to the sum. -/
def liftClaim (Acc : ∀ i, (S i).Account) (i : ι) (c : (Acc i).Class) :
    (S i).Claim (fun q => (Acc i).classify q = c) →
      (sum S name is complete nodup).Claim (fun Q => sumClassify S Acc Q = ⟨i, c⟩)
  | .answers r h => .answers ⟨i, r⟩ (by
      rintro P ⟨j, q⟩ hq
      simp only [sumClassify] at hq
      cases hq
      exact sum_answersAt (h (P i) q rfl))
  | .covers r h ab => .covers ⟨i, r⟩ (by
      rintro P ⟨j, q⟩ hq
      simp only [sumClassify] at hq
      cases hq
      exact sum_coversAt (h (P i) q rfl)) (ab.map (liftAbove Acc))
  | .invalid h => .invalid (by
      rintro ⟨j, q⟩ hq
      simp only [sumClassify] at hq
      cases hq
      exact h q rfl)
  | .gap w => .gap w

theorem liftClaim_kind (Acc : ∀ i, (S i).Account) (i : ι) (c : (Acc i).Class)
    (cl : (S i).Claim (fun q => (Acc i).classify q = c)) :
    (liftClaim (name := name) (complete := complete) (nodup := nodup) Acc i c cl).kind = cl.kind := by
  cases cl <;> rfl

theorem liftClaim_route_isSome (Acc : ∀ i, (S i).Account) (i : ι) (c : (Acc i).Class)
    (cl : (S i).Claim (fun q => (Acc i).classify q = c)) :
    (liftClaim (name := name) (complete := complete) (nodup := nodup) Acc i c cl).route?.isSome =
      cl.route?.isSome := by
  cases cl <;> rfl

/-- **The account of the sum**: classes the disjoint union of the summands' classes, claims lifted. -/
def sumAccount (Acc : ∀ i, (S i).Account) : (sum S name is complete nodup).Account where
  Class := Σ i, (Acc i).Class
  classes := is.flatMap fun i => (Acc i).classes.map (fun c => ⟨i, c⟩)
  complete := by
    rintro ⟨i, c⟩
    exact List.mem_flatMap.2 ⟨i, complete i, List.mem_map.2 ⟨c, (Acc i).complete c, rfl⟩⟩
  classify := sumClassify S Acc
  label := fun c => (Acc c.1).label c.2
  claim := fun ⟨i, c⟩ => liftClaim Acc i c ((Acc i).claim c)

theorem sumAccount_supported_iff (Acc : ∀ i, (S i).Account) {i : ι} {q : (S i).Q} :
    (sumAccount (name := name) (complete := complete) (nodup := nodup) Acc).Supported ⟨i, q⟩ ↔
      (Acc i).Supported q := by
  unfold Setting.Account.Supported
  exact Iff.of_eq (congrArg (· = true) (liftClaim_route_isSome Acc i _ ((Acc i).claim ((Acc i).classify q))))

theorem sumAccount_answered_iff (Acc : ∀ i, (S i).Account) {i : ι} {q : (S i).Q} :
    (sumAccount (name := name) (complete := complete) (nodup := nodup) Acc).Answered ⟨i, q⟩ ↔
      (Acc i).Answered q := by
  unfold Setting.Account.Answered
  exact Iff.of_eq (congrArg (· = Setting.ClaimKind.answers) (liftClaim_kind Acc i _ ((Acc i).claim ((Acc i).classify q))))

/-- The generic account theorem, at the door: a question supported in its summand is answered by the
sum, or refused after validation with a covering route's reason an allowance or a missing supply. -/
theorem sum_supported_reply (Acc : ∀ i, (S i).Account) {i : ι} {q : (S i).Q} (h : (Acc i).Supported q)
    (P : ∀ i, (S i).Policy) :
    ∃ R, ((sum S name is complete nodup).askWith P ⟨i, q⟩).CoveredBy R :=
  (sumAccount Acc).supported_reply ((sumAccount_supported_iff Acc).2 h) P

theorem sum_answered_reply (Acc : ∀ i, (S i).Account) {i : ι} {q : (S i).Q} (h : (Acc i).Answered q)
    (P : ∀ i, (S i).Policy) :
    ∃ A R, (sum S name is complete nodup).askWith P ⟨i, q⟩ = .answered A R :=
  (sumAccount Acc).answered_reply ((sumAccount_answered_iff Acc).2 h) P

end Door

end Cascade.Answer.SettingSum
