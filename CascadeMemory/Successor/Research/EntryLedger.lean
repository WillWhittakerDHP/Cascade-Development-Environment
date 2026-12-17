import Mathlib

/-!
# Entry ledgers: accepting clauses, withdrawing documents

Commission B015 (formalizer-1).

A reader keeps a list of entries `(content, doc, accepted)`. Operations:
* `withdraw d` removes every entry of document `d`;
* `accept p d` marks accepted every entry with content `p` and document `d` (no effect if none).

The observation is the in-force record `inForce S = {p | some accepted entry has content p}`.

Future equivalence `Fut` has the same meaning as `CascadeResearch.Revision.Fut`
(card pg9r8kkf, exp:166b6d6fe010d55a2608a99d45c5cd3b2bdd877b, COMMISSIONS/B3-A10/histories/Revision.lean);
it is redefined here so that this file depends on Mathlib only.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace EntryLedger

/-! ## Generic future equivalence -/
section Fut
variable {S Op O : Type*} (act : S → Op → S) (obs : S → O)

/-- Run a word of operations. -/
def runOps (s : S) (w : List Op) : S := w.foldl act s

/-- Future equivalence for the operations in `Ω`. -/
def Fut (Ω : Set Op) (s s' : S) : Prop :=
  ∀ w : List Op, (∀ o ∈ w, o ∈ Ω) → obs (runOps act s w) = obs (runOps act s' w)

variable {act obs}

theorem runOps_nil (s : S) : runOps act s [] = s := rfl

theorem runOps_cons (s : S) (o : Op) (w : List Op) :
    runOps act s (o :: w) = runOps act (act s o) w := rfl

theorem runOps_append (s : S) (w₁ w₂ : List Op) :
    runOps act s (w₁ ++ w₂) = runOps act (runOps act s w₁) w₂ := List.foldl_append

theorem le_fut {Ω : Set Op} (R : S → S → Prop) (hobs : ∀ s s', R s s' → obs s = obs s')
    (hact : ∀ s s' o, o ∈ Ω → R s s' → R (act s o) (act s' o)) {s s' : S} (h : R s s') :
    Fut act obs Ω s s' := by
  intro w hw
  induction w generalizing s s' with
  | nil => exact hobs s s' h
  | cons o w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    exact ih (hact s s' o hw.1 h) hw.2

/-- Future equivalence for an observation implies it for any function of that observation. -/
theorem fut_comp {O' : Type*} (g : O → O') {Ω : Set Op} {s s' : S} (h : Fut act obs Ω s s') :
    Fut act (g ∘ obs) Ω s s' := fun w hw => congrArg g (h w hw)

/-- Fewer operations, fewer futures. -/
theorem fut_mono {Ω Ω' : Set Op} (hΩ : Ω ⊆ Ω') {s s' : S} (h : Fut act obs Ω' s s') :
    Fut act obs Ω s s' := fun w hw => h w (fun o ho => hΩ (hw o ho))

/-- Future equivalence for the whole repertoire is an equivalence relation. -/
theorem fut_univ_equivalence : Equivalence (Fut act obs (Set.univ : Set Op)) :=
  ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm, fun h₁ h₂ w hw => (h₁ w hw).trans (h₂ w hw)⟩

/-- Future equivalence for the whole repertoire is a congruence for one operation. -/
theorem fut_univ_step {s s' : S} (h : Fut act obs Set.univ s s') (o : Op) :
    Fut act obs Set.univ (act s o) (act s' o) :=
  fun w _ => h (o :: w) (by simp)

/-- Future equivalence for the whole repertoire is a congruence for runs. -/
theorem fut_univ_runOps {s s' : S} (h : Fut act obs Set.univ s s') (u : List Op) :
    Fut act obs Set.univ (runOps act s u) (runOps act s' u) := fun w _ => by
  rw [← runOps_append, ← runOps_append]; exact h _ (by simp)

/-- For a set-valued observation, future equivalence is future equivalence of every membership
question. -/
theorem fut_set_iff {X : Type*} {obs : S → Set X} {Ω : Set Op} {s s' : S} :
    Fut act obs Ω s s' ↔ ∀ x, Fut act (fun t => x ∈ obs t) Ω s s' := by
  constructor
  · intro h x w hw; exact congrArg (fun t => x ∈ t) (h w hw)
  · intro h w hw; ext x; exact Iff.of_eq (h x w hw)

end Fut

/-! ## The ledger -/

structure Entry (P D : Type*) where
  content : P
  doc : D
  accepted : Bool
deriving DecidableEq

inductive Status
  | absent | recorded | accepted
deriving DecidableEq, Repr

abbrev State (P D : Type*) := List (Entry P D)

inductive Op (P D : Type*)
  | withdraw (d : D)
  | accept (p : P) (d : D)

section Ledger
variable {P D : Type*} [DecidableEq P] [DecidableEq D]

/-- Remove every entry of document `d`. -/
def withdraw (d : D) (S : State P D) : State P D := S.filter (fun e => decide (e.doc ≠ d))

/-- Mark accepted every entry whose (content, doc) satisfies `c`. -/
def acceptWhere (c : P → D → Bool) (S : State P D) : State P D :=
  S.map (fun e => if c e.content e.doc then { e with accepted := true } else e)

/-- Accept clause `p` of document `d`. -/
def accept (p : P) (d : D) (S : State P D) : State P D :=
  acceptWhere (fun p' d' => decide (p' = p ∧ d' = d)) S

def act : State P D → Op P D → State P D
  | S, .withdraw d => withdraw d S
  | S, .accept p d => accept p d S

/-- The whole in-force record. -/
def inForce (S : State P D) : Set P := {p | ∃ e ∈ S, e.accepted = true ∧ e.content = p}

/-- Accepted dominates recorded, per (content, doc). -/
def status (S : State P D) (p : P) (d : D) : Status :=
  if (⟨p, d, true⟩ : Entry P D) ∈ S then .accepted
  else if (⟨p, d, false⟩ : Entry P D) ∈ S then .recorded else .absent

/-- Effect of one operation on the status of the pair `(p, d)`. -/
def stepAt : Op P D → P → D → Status → Status
  | .withdraw d0, _, d, s => if d = d0 then .absent else s
  | .accept p0 d0, p, d, s => if p = p0 ∧ d = d0 then (if s = .absent then .absent else .accepted) else s

theorem mem_withdraw {e : Entry P D} {d : D} {S : State P D} :
    e ∈ withdraw d S ↔ e ∈ S ∧ e.doc ≠ d := by
  simp [withdraw]

theorem mem_acceptWhere {c : P → D → Bool} {S : State P D} {p : P} {d : D} {b : Bool} :
    (⟨p, d, b⟩ : Entry P D) ∈ acceptWhere c S ↔
      if c p d then b = true ∧ ∃ b', (⟨p, d, b'⟩ : Entry P D) ∈ S else (⟨p, d, b⟩ : Entry P D) ∈ S := by
  unfold acceptWhere
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨p', d', b'⟩, he, heq⟩
    by_cases hc : c p' d' = true
    · simp only [hc, if_true, Entry.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp only [hc, if_true, true_and]
      exact ⟨b', he⟩
    · simp only [hc, Bool.false_eq_true, if_false, Entry.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp only [hc, Bool.false_eq_true, if_false]
      exact he
  · intro h
    by_cases hc : c p d = true
    · simp only [hc, if_true] at h
      obtain ⟨rfl, b', hb'⟩ := h
      exact ⟨⟨p, d, b'⟩, hb', by simp [hc]⟩
    · simp only [hc, Bool.false_eq_true, if_false] at h
      exact ⟨⟨p, d, b⟩, h, by simp [hc]⟩

theorem status_acceptWhere (c : P → D → Bool) (S : State P D) (p : P) (d : D) :
    status (acceptWhere c S) p d =
      if c p d then (if status S p d = .absent then .absent else .accepted) else status S p d := by
  unfold status
  simp only [mem_acceptWhere]
  by_cases hc : c p d = true
  · simp only [hc, if_true, true_and, Bool.false_eq_true, false_and, Bool.exists_bool]
    by_cases h1 : (⟨p, d, true⟩ : Entry P D) ∈ S <;> by_cases h2 : (⟨p, d, false⟩ : Entry P D) ∈ S <;>
      simp [h1, h2]
  · simp [hc]

theorem status_withdraw (d0 : D) (S : State P D) (p : P) (d : D) :
    status (withdraw d0 S) p d = if d = d0 then .absent else status S p d := by
  unfold status
  by_cases h : d = d0 <;> simp [mem_withdraw, h]

theorem status_act (S : State P D) (o : Op P D) (p : P) (d : D) :
    status (act S o) p d = stepAt o p d (status S p d) := by
  cases o with
  | withdraw d0 => simp [act, stepAt, status_withdraw]
  | accept p0 d0 =>
    simp only [act, accept, stepAt, status_acceptWhere, decide_eq_true_eq]

theorem status_runOps (S : State P D) (w : List (Op P D)) (p : P) (d : D) :
    status (runOps act S w) p d = w.foldl (fun s o => stepAt o p d s) (status S p d) := by
  induction w generalizing S with
  | nil => rfl
  | cons o w ih => rw [runOps_cons, ih, status_act]; rfl

theorem status_eq_accepted_iff {S : State P D} {p : P} {d : D} :
    status S p d = .accepted ↔ (⟨p, d, true⟩ : Entry P D) ∈ S := by
  unfold status; split_ifs <;> simp_all

theorem status_eq_absent_iff {S : State P D} {p : P} {d : D} :
    status S p d = .absent ↔ ¬ ∃ b, (⟨p, d, b⟩ : Entry P D) ∈ S := by
  unfold status; split_ifs <;> simp_all [Bool.exists_bool]

theorem status_eq_iff {S S' : State P D} {p : P} {d : D} :
    status S p d = status S' p d ↔
      (((⟨p, d, true⟩ : Entry P D) ∈ S ↔ (⟨p, d, true⟩ : Entry P D) ∈ S') ∧
       ((∃ b, (⟨p, d, b⟩ : Entry P D) ∈ S) ↔ (∃ b, (⟨p, d, b⟩ : Entry P D) ∈ S'))) := by
  unfold status
  simp only [Bool.exists_bool]
  by_cases h1 : (⟨p, d, true⟩ : Entry P D) ∈ S <;> by_cases h2 : (⟨p, d, false⟩ : Entry P D) ∈ S <;>
  by_cases h3 : (⟨p, d, true⟩ : Entry P D) ∈ S' <;> by_cases h4 : (⟨p, d, false⟩ : Entry P D) ∈ S' <;>
    simp [h1, h2, h3, h4]

theorem mem_inForce_iff {S : State P D} {p : P} :
    p ∈ inForce S ↔ ∃ d, (⟨p, d, true⟩ : Entry P D) ∈ S := by
  constructor
  · rintro ⟨⟨p', d, b⟩, he, hb, hp⟩
    simp only at hb hp; subst hb; subst hp
    exact ⟨d, he⟩
  · rintro ⟨d, hd⟩
    exact ⟨_, hd, rfl, rfl⟩

theorem mem_inForce_iff_status {S : State P D} {p : P} :
    p ∈ inForce S ↔ ∃ d, status S p d = .accepted := by
  simp only [mem_inForce_iff, status_eq_accepted_iff]

/-! ### Probing words -/

theorem mem_runOps_withdraws (S : State P D) (L : List D) (e : Entry P D) :
    e ∈ runOps act S (L.map Op.withdraw) ↔ e ∈ S ∧ e.doc ∉ L := by
  induction L generalizing S with
  | nil => simp [runOps]
  | cons d L ih =>
    rw [List.map_cons, runOps_cons, ih]
    simp only [act, mem_withdraw, List.mem_cons, not_or]
    tauto

/-- The documents of `S` and `S'` other than `d`. -/
def others (S S' : State P D) (d : D) : List D :=
  ((S ++ S').map Entry.doc).filter (fun x => decide (x ≠ d))

theorem mem_probe {S S' : State P D} {d : D} (e : Entry P D) :
    (e ∈ runOps act S ((others S S' d).map Op.withdraw) ↔ e ∈ S ∧ e.doc = d) ∧
    (e ∈ runOps act S' ((others S S' d).map Op.withdraw) ↔ e ∈ S' ∧ e.doc = d) := by
  simp only [mem_runOps_withdraws, others, List.mem_filter, List.mem_map, List.mem_append,
    decide_eq_true_eq, not_and, not_not]
  constructor
  · constructor
    · rintro ⟨he, h⟩; exact ⟨he, h ⟨e, Or.inl he, rfl⟩⟩
    · rintro ⟨he, rfl⟩; exact ⟨he, fun _ => rfl⟩
  · constructor
    · rintro ⟨he, h⟩; exact ⟨he, h ⟨e, Or.inr he, rfl⟩⟩
    · rintro ⟨he, rfl⟩; exact ⟨he, fun _ => rfl⟩

/-- After withdrawing every other document, `p` is in force iff `(p,d)` was accepted. -/
theorem inForce_of_onlyDoc {T S : State P D} {d : D} (hT : ∀ e, e ∈ T ↔ e ∈ S ∧ e.doc = d) (p : P) :
    p ∈ inForce T ↔ (⟨p, d, true⟩ : Entry P D) ∈ S := by
  rw [mem_inForce_iff]
  constructor
  · rintro ⟨d', h⟩
    obtain ⟨h1, h2⟩ := (hT _).1 h
    simp only at h2; subst h2; exact h1
  · intro h; exact ⟨d, (hT _).2 ⟨h, rfl⟩⟩

/-- ... and after then accepting `(p,d)`, `p` is in force iff `(p,d)` was present at all. -/
theorem inForce_accept_of_onlyDoc {T S : State P D} {d : D} (hT : ∀ e, e ∈ T ↔ e ∈ S ∧ e.doc = d)
    (p : P) : p ∈ inForce (accept p d T) ↔ ∃ b, (⟨p, d, b⟩ : Entry P D) ∈ S := by
  rw [mem_inForce_iff_status]
  simp only [accept, status_acceptWhere, decide_eq_true_eq]
  constructor
  · rintro ⟨d', h⟩
    split_ifs at h with h1 h2
    · obtain ⟨-, rfl⟩ := h1
      obtain ⟨b, hb⟩ := not_not.1 (status_eq_absent_iff.not.1 h2)
      exact ⟨b, ((hT _).1 hb).1⟩
    · have h3 := status_eq_accepted_iff.1 h
      obtain ⟨h4, h5⟩ := (hT _).1 h3
      simp only at h5; subst h5
      exact ⟨true, h4⟩
  · rintro ⟨b, hb⟩
    refine ⟨d, ?_⟩
    have : status T p d ≠ .absent := by
      rw [Ne, status_eq_absent_iff, not_not]; exact ⟨b, (hT _).2 ⟨hb, rfl⟩⟩
    simp [this]

/-! ## T3: one question's field, all operations -/

/-- **T3.** For a fixed content `p0`, observing only whether `p0` is in force, under every
operation: two ledgers are future-equivalent iff they give `p0` the same status in every document. -/
theorem fut_question_iff (S S' : State P D) (p0 : P) :
    Fut act (fun T => p0 ∈ inForce T) Set.univ S S' ↔ ∀ d, status S p0 d = status S' p0 d := by
  constructor
  · intro h d
    have hS := fun e => (mem_probe (S := S) (S' := S') (d := d) e).1
    have hS' := fun e => (mem_probe (S := S) (S' := S') (d := d) e).2
    have h1 := Iff.of_eq (h ((others S S' d).map Op.withdraw) (fun _ _ => trivial))
    have h2 := Iff.of_eq (h ((others S S' d).map Op.withdraw ++ [Op.accept p0 d])
      (fun _ _ => trivial))
    dsimp only at h1 h2
    rw [inForce_of_onlyDoc hS, inForce_of_onlyDoc hS'] at h1
    simp only [runOps_append, runOps_cons, runOps_nil, act] at h2
    rw [inForce_accept_of_onlyDoc hS, inForce_accept_of_onlyDoc hS'] at h2
    exact status_eq_iff.2 ⟨h1, h2⟩
  · intro h
    refine le_fut (fun T T' => ∀ d, status T p0 d = status T' p0 d) ?_ ?_ h
    · intro T T' hT
      simp only [mem_inForce_iff_status, hT]
    · intro T T' o _ hT d
      rw [status_act, status_act, hT]

/-! ## T1: the whole in-force record, all operations -/

/-- **T1.** Under every operation, observing the whole in-force record, two ledgers are
future-equivalent iff they have the same status function (accepted dominating recorded). -/
theorem fut_iff (S S' : State P D) :
    Fut act inForce Set.univ S S' ↔ status S = status S' := by
  rw [fut_set_iff]
  simp only [fut_question_iff]
  constructor
  · intro h; funext p d; exact h p d
  · intro h p d; rw [h]

/-- The subtle point: a duplicate recorded copy of an accepted clause is invisible. -/
theorem fut_dup_example (p : P) (d : D) :
    Fut act inForce Set.univ ([⟨p, d, true⟩, ⟨p, d, false⟩] : State P D) [⟨p, d, true⟩] := by
  rw [fut_iff]
  funext p' d'
  unfold status
  by_cases h : p' = p ∧ d' = d
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [List.mem_cons, Entry.mk.injEq, List.not_mem_nil, or_false]
    rw [not_and_or] at h
    rcases h with h | h <;> simp [h]

/-- ... although the two lists differ as multisets of triples (the triple set is not the invariant). -/
theorem dup_example_triples_differ (p : P) (d : D) :
    (⟨p, d, false⟩ : Entry P D) ∈ ([⟨p, d, true⟩, ⟨p, d, false⟩] : State P D) ∧
    (⟨p, d, false⟩ : Entry P D) ∉ ([⟨p, d, true⟩] : State P D) := by
  simp

/-! ## T2: withdrawal only -/

/-- The withdrawal-only repertoire. -/
def withdrawals : Set (Op P D) := Set.range Op.withdraw

/-- The content-to-sources index: for each content, the documents in which it is accepted. -/
def acceptIndex (S : State P D) (p : P) : Set D := {d | status S p d = .accepted}

theorem fut_withdraw_question_iff (S S' : State P D) (p0 : P) :
    Fut act (fun T => p0 ∈ inForce T) withdrawals S S' ↔
      ∀ d, (status S p0 d = .accepted ↔ status S' p0 d = .accepted) := by
  constructor
  · intro h d
    have hS := fun e => (mem_probe (S := S) (S' := S') (d := d) e).1
    have hS' := fun e => (mem_probe (S := S) (S' := S') (d := d) e).2
    have h1 := Iff.of_eq (h ((others S S' d).map Op.withdraw) (fun o ho => by
      simp only [List.mem_map] at ho; obtain ⟨x, -, rfl⟩ := ho; exact ⟨x, rfl⟩))
    dsimp only at h1
    rw [inForce_of_onlyDoc hS, inForce_of_onlyDoc hS'] at h1
    simpa only [status_eq_accepted_iff] using h1
  · intro h
    refine le_fut (fun T T' => ∀ d, (status T p0 d = .accepted ↔ status T' p0 d = .accepted)) ?_ ?_ h
    · intro T T' hT
      simp only [mem_inForce_iff_status, hT]
    · rintro T T' o ⟨d0, rfl⟩ hT d
      rw [status_act, status_act]
      simp only [stepAt]
      split_ifs
      · simp
      · exact hT d

/-- **T2.** Under withdrawals only, observing the whole in-force record, two ledgers are
future-equivalent iff they accept each content in the same documents. -/
theorem fut_withdraw_iff (S S' : State P D) :
    Fut act inForce withdrawals S S' ↔
      ∀ p d, (status S p d = .accepted ↔ status S' p d = .accepted) := by
  rw [fut_set_iff]
  simp only [fut_withdraw_question_iff]

/-- **T2, index form.** The content-to-sources index is exactly the withdrawal-only future-equivalence
invariant: it is a sufficient record, and nothing it records is dispensable. -/
theorem fut_withdraw_iff_index (S S' : State P D) :
    Fut act inForce withdrawals S S' ↔ acceptIndex S = acceptIndex S' := by
  rw [fut_withdraw_iff]
  constructor
  · intro h; funext p; ext d; exact h p d
  · intro h p d; exact Set.ext_iff.1 (congrFun h p) d

/-- Recorded-only entries are forgettable under withdrawals. -/
theorem fut_withdraw_forget_recorded (S : State P D) :
    Fut act inForce withdrawals S (S.filter (fun e => e.accepted)) := by
  rw [fut_withdraw_iff]
  intro p d
  simp [status_eq_accepted_iff]

/-- The all-operations relation refines the withdrawal-only one. -/
theorem fut_univ_to_withdraw {S S' : State P D} (h : Fut act inForce Set.univ S S') :
    Fut act inForce withdrawals S S' := fut_mono (Set.subset_univ _) h

/-- ... strictly: a lone recorded clause is withdrawal-invisible but not accept-invisible. -/
theorem recorded_separates (p : P) (d : D) :
    Fut act inForce withdrawals ([⟨p, d, false⟩] : State P D) [] ∧
    ¬ Fut act inForce Set.univ ([⟨p, d, false⟩] : State P D) [] := by
  constructor
  · rw [fut_withdraw_iff]; intro p' d'; simp [status_eq_accepted_iff]
  · rw [fut_iff]; intro h
    have := congrFun (congrFun h p) d
    simp [status] at this

/-! ## Split operations: a clause accepted, its co-clause not -/

/-- Separate choice unties the clauses of one document. -/
theorem split_unties {S : State P D} {p q : P} {d : D} (hp : status S p d = .recorded)
    (hq : status S q d = .recorded) (hqp : q ≠ p) :
    status (act S (.accept p d)) p d = .accepted ∧ status (act S (.accept p d)) q d = .recorded := by
  simp [status_act, stepAt, hp, hq, hqp]

/-- A content never named by an `accept` in the word, and not accepted at the start, is never
accepted. -/
theorem foldl_stepAt_not_accepted (q : P) (d : D) (w : List (Op P D))
    (hw : ∀ o ∈ w, ∀ d0, o ≠ Op.accept q d0) :
    ∀ s, s ≠ .accepted → w.foldl (fun s o => stepAt o q d s) s ≠ .accepted := by
  induction w with
  | nil => intro s hs; exact hs
  | cons o w ih =>
    intro s hs
    simp only [List.foldl_cons]
    refine ih (fun o' ho' => hw o' (List.mem_cons_of_mem _ ho')) _ ?_
    cases o with
    | withdraw d0 => simp only [stepAt]; split_ifs <;> simp_all
    | accept p0 d0 =>
      by_cases h1 : q = p0 ∧ d = d0
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd rfl (hw _ List.mem_cons_self d)
      · simp only [stepAt, h1, if_false]; exact hs

theorem not_inForce_of_never_accepted {S : State P D} {q : P} (hS : q ∉ inForce S)
    (w : List (Op P D)) (hw : ∀ o ∈ w, ∀ d0, o ≠ Op.accept q d0) :
    q ∉ inForce (runOps act S w) := by
  rw [mem_inForce_iff_status] at hS ⊢
  rintro ⟨d, hd⟩
  rw [status_runOps] at hd
  exact foldl_stepAt_not_accepted q d w hw _ (fun h => hS ⟨d, h⟩) hd

/-! ## Pooled presentation: acceptance only per document -/

inductive PoolOp (D : Type*)
  | withdraw (d : D)
  | acceptDoc (d : D)

def actPool : State P D → PoolOp D → State P D
  | S, .withdraw d => withdraw d S
  | S, .acceptDoc d => acceptWhere (fun _ d' => decide (d' = d)) S

def stepPool : PoolOp D → D → Status → Status
  | .withdraw d0, d, s => if d = d0 then .absent else s
  | .acceptDoc d0, d, s => if d = d0 then (if s = .absent then .absent else .accepted) else s

theorem status_actPool (S : State P D) (o : PoolOp D) (p : P) (d : D) :
    status (actPool S o) p d = stepPool o d (status S p d) := by
  cases o with
  | withdraw d0 => simp [actPool, stepPool, status_withdraw]
  | acceptDoc d0 => simp only [actPool, stepPool, status_acceptWhere, decide_eq_true_eq]

theorem status_runPool (S : State P D) (w : List (PoolOp D)) (p : P) (d : D) :
    status (runOps actPool S w) p d = w.foldl (fun s o => stepPool o d s) (status S p d) := by
  induction w generalizing S with
  | nil => rfl
  | cons o w ih => rw [runOps_cons, ih, status_actPool]; rfl

/-- **Pooling ties fates.** Under per-document acceptance and withdrawal, two clauses of the same
document with the same status keep the same status forever. -/
theorem pooled_ties {S : State P D} {p q : P} {d : D} (h : status S p d = status S q d)
    (w : List (PoolOp D)) :
    status (runOps actPool S w) p d = status (runOps actPool S w) q d := by
  rw [status_runPool, status_runPool, h]

/-- If `p` and `q` have the same status in every document, no pooled word puts `p` in force
without `q`. -/
theorem pooled_no_split {S : State P D} {p q : P} (h : ∀ d, status S p d = status S q d)
    (w : List (PoolOp D)) (hp : p ∈ inForce (runOps actPool S w)) :
    q ∈ inForce (runOps actPool S w) := by
  rw [mem_inForce_iff_status] at hp ⊢
  obtain ⟨d, hd⟩ := hp
  exact ⟨d, (pooled_ties (h d) w) ▸ hd⟩

/-! ## T5: one label per clause; withdrawal of a document is a block of label deletions -/

abbrev State₂ (P D : Type*) := List ((P × D) × Bool)

inductive Op₂ (P D : Type*)
  | delete (ℓ : P × D)
  | acceptL (ℓ : P × D)

def act₂ : State₂ P D → Op₂ P D → State₂ P D
  | T, .delete ℓ => T.filter (fun x => decide (x.1 ≠ ℓ))
  | T, .acceptL ℓ => T.map (fun x => if x.1 = ℓ then (x.1, true) else x)

def inForce₂ (T : State₂ P D) : Set P := {p | ∃ x ∈ T, x.2 = true ∧ x.1.1 = p}

def label (e : Entry P D) : P × D := (e.content, e.doc)

/-- Translation of states: each entry keeps its own label `(content, doc)`. -/
def τ (S : State P D) : State₂ P D := S.map (fun e => (label e, e.accepted))

/-- Translation of operations, relative to a list `Lab` of labels: `withdraw d` becomes the block of
deletions of the labels in `Lab` with document `d`; `accept p d` becomes accepting label `(p,d)`. -/
def ω (Lab : List (P × D)) : Op P D → List (Op₂ P D)
  | .withdraw d => (Lab.filter (fun ℓ => decide (ℓ.2 = d))).map Op₂.delete
  | .accept p d => [Op₂.acceptL (p, d)]

theorem runOps_deletes (T : State₂ P D) (L : List (P × D)) :
    runOps act₂ T (L.map Op₂.delete) = T.filter (fun x => decide (x.1 ∉ L)) := by
  induction L generalizing T with
  | nil => simp [runOps]
  | cons ℓ L ih =>
    rw [List.map_cons, runOps_cons, ih]
    simp only [act₂, List.filter_filter]
    apply List.filter_congr
    intro x _
    simp only [List.mem_cons, not_or, Bool.decide_and]
    rw [Bool.and_comm]

theorem label_acceptWhere (c : P → D → Bool) (e : Entry P D) :
    label (if c e.content e.doc then { e with accepted := true } else e) = label e := by
  split_ifs <;> rfl

theorem τ_act {Lab : List (P × D)} {T : State P D} (hT : ∀ e ∈ T, label e ∈ Lab) (o : Op P D) :
    τ (act T o) = runOps act₂ (τ T) (ω Lab o) := by
  cases o with
  | withdraw d =>
    simp only [act, ω, runOps_deletes, withdraw, τ]
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro e he
    have := hT e he
    simp only [label] at this ⊢
    simp [List.mem_filter, this]
  | accept p d =>
    simp only [act, ω, accept, acceptWhere, τ, runOps_cons, runOps_nil, act₂, List.map_map]
    apply List.map_congr_left
    intro e _
    obtain ⟨c, d', b⟩ := e
    simp only [Function.comp, label, decide_eq_true_eq, Prod.mk.injEq]
    split_ifs <;> simp_all

theorem label_act_mem {Lab : List (P × D)} {T : State P D} (hT : ∀ e ∈ T, label e ∈ Lab)
    (o : Op P D) : ∀ e ∈ act T o, label e ∈ Lab := by
  cases o with
  | withdraw d => intro e he; exact hT e (mem_withdraw.1 he).1
  | accept p d =>
    intro e he
    simp only [act, accept, acceptWhere, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    split_ifs <;> exact hT e0 he0

theorem τ_runOps_gen (Lab : List (P × D)) (w : List (Op P D)) :
    ∀ T : State P D, (∀ e ∈ T, label e ∈ Lab) →
      τ (runOps act T w) = runOps act₂ (τ T) (w.flatMap (ω Lab)) := by
  induction w with
  | nil => intro T _; rfl
  | cons o w ih =>
    intro T hT
    rw [runOps_cons, List.flatMap_cons, runOps_append, ← τ_act hT o]
    exact ih _ (label_act_mem hT o)

/-- **T5 (states).** Running a word in the document presentation and translating equals running
its translation (each withdrawal a block of label deletions) on the translated state. -/
theorem τ_runOps (S : State P D) (w : List (Op P D)) :
    τ (runOps act S w) = runOps act₂ (τ S) (w.flatMap (ω (S.map label))) :=
  τ_runOps_gen _ w S (fun e he => List.mem_map_of_mem he)

theorem inForce₂_τ (S : State P D) : inForce₂ (τ S) = inForce S := by
  ext p
  simp [inForce₂, inForce, τ, label]

/-- **T5.** The in-force record is preserved by the translation, word by word. -/
theorem inForce_translation (S : State P D) (w : List (Op P D)) :
    inForce (runOps act S w) = inForce₂ (runOps act₂ (τ S) (w.flatMap (ω (S.map label)))) := by
  rw [← τ_runOps, inForce₂_τ]

/-! ## Admitted family: a coarser demand -/

/-- The admitted family: the intersection of the extensions of the in-force contents. -/
def fam {X : Type*} (ext : P → Set X) (S : State P D) : Set X := ⋂ p ∈ inForce S, ext p

/-- Whatever the in-force record cannot tell apart, the family cannot either. -/
theorem fut_fam_of_fut {X : Type*} (ext : P → Set X) {Ω : Set (Op P D)} {S S' : State P D}
    (h : Fut act inForce Ω S S') : Fut act (fam ext) Ω S S' :=
  fut_comp (fun A : Set P => ⋂ p ∈ A, ext p) h

theorem fut_fam_of_status_eq {X : Type*} (ext : P → Set X) {S S' : State P D}
    (h : status S = status S') : Fut act (fam ext) Set.univ S S' :=
  fut_fam_of_fut ext ((fut_iff S S').2 h)

end Ledger

/-! ## T4: the motivating scenario -/

inductive Cl | p | q
deriving DecidableEq

inductive Doc | D | E
deriving DecidableEq

/-- Document D asserts p and q; document E asserts p. Nothing accepted yet. -/
def scen : State Cl Doc := [⟨.p, .D, false⟩, ⟨.q, .D, false⟩, ⟨.p, .E, false⟩]

/-- Accept p in D, accept p in E, leave q recorded, withdraw D. -/
def scenWord : List (Op Cl Doc) := [.accept .p .D, .accept .p .E, .withdraw .D]

/-- **T4 (split).** After the scenario, p stays in force and q is not; and q is in force at no
stage of the run. -/
theorem scenario_split :
    Cl.p ∈ inForce (runOps act scen scenWord) ∧ Cl.q ∉ inForce (runOps act scen scenWord) ∧
    ∀ k, Cl.q ∉ inForce (runOps act scen (scenWord.take k)) := by
  have hq0 : Cl.q ∉ inForce scen := by
    rw [mem_inForce_iff]; rintro ⟨d, hd⟩; cases d <;> revert hd <;> decide
  have hwf : ∀ o ∈ scenWord, ∀ d0, o ≠ Op.accept Cl.q d0 := by
    intro o ho d0 h
    subst h
    simp [scenWord] at ho
  have hw : ∀ k, ∀ o ∈ scenWord.take k, ∀ d0, o ≠ Op.accept Cl.q d0 :=
    fun k o ho => hwf o (List.mem_of_mem_take ho)
  refine ⟨?_, not_inForce_of_never_accepted hq0 _ hwf,
    fun k => not_inForce_of_never_accepted hq0 _ (hw k)⟩
  rw [mem_inForce_iff]; exact ⟨.E, by decide⟩

/-- Under separate choice, p from D can be accepted while q from D stays recorded. -/
theorem scenario_split_unties :
    status (runOps act scen [.accept .p .D]) .p .D = .accepted ∧
    status (runOps act scen [.accept .p .D]) .q .D = .recorded := by
  decide

/-- **T4 (pooled).** Under per-document acceptance, from the same scenario, p-from-D and q-from-D
have the same status in every reachable state. -/
theorem scenario_pooled_ties (w : List (PoolOp Doc)) :
    status (runOps actPool scen w) .p .D = status (runOps actPool scen w) .q .D :=
  pooled_ties (by decide) w

/-- The single-document presentation: D asserts p and q. -/
def scenD : State Cl Doc := [⟨.p, .D, false⟩, ⟨.q, .D, false⟩]

/-- **T4 (reachability contrast).** From D alone, no pooled word reaches p-in-force-without-q,
while one split operation does. -/
theorem scenario_reachability :
    (∀ w : List (PoolOp Doc),
      ¬ (Cl.p ∈ inForce (runOps actPool scenD w) ∧ Cl.q ∉ inForce (runOps actPool scenD w))) ∧
    (∃ w : List (Op Cl Doc),
      Cl.p ∈ inForce (runOps act scenD w) ∧ Cl.q ∉ inForce (runOps act scenD w)) := by
  refine ⟨fun w ⟨hp, hq⟩ => hq (pooled_no_split (fun d => by cases d <;> decide) w hp), ?_⟩
  refine ⟨[.accept .p .D], ?_, ?_⟩
  · rw [mem_inForce_iff]; exact ⟨.D, by decide⟩
  · rw [mem_inForce_iff]; rintro ⟨d, hd⟩; cases d <;> revert hd <;> decide

/-- Honest boundary: with E present, pooled acceptance of E alone does put p in force without q;
the pooled restriction is per document, not global. -/
theorem scenario_pooled_via_E :
    Cl.p ∈ inForce (runOps actPool scen [.acceptDoc .E]) ∧
    Cl.q ∉ inForce (runOps actPool scen [.acceptDoc .E]) := by
  constructor
  · rw [mem_inForce_iff]; exact ⟨.E, by decide⟩
  · rw [mem_inForce_iff]; rintro ⟨d, hd⟩; cases d <;> revert hd <;> decide

/-! ## The family demand forgets more -/

/-- Two ledgers: content `false` accepted in the one document, versus content `true` accepted there. -/
def famS1 : State Bool Unit := [⟨false, (), true⟩]
def famS2 : State Bool Unit := [⟨true, (), true⟩]

theorem fam_forgets {X : Type*} (ext : Bool → Set X) (hext : ext false = ext true) :
    Fut act (fam ext) Set.univ famS1 famS2 ∧ status famS1 ≠ status famS2 := by
  constructor
  · refine le_fut (fun T T' => (T = famS1 ∧ T' = famS2) ∨ (T = [] ∧ T' = [])) ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
    · rintro T T' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have h1 : inForce famS1 = {false} := by
          ext b; rw [mem_inForce_iff]; cases b <;> simp [famS1]
        have h2 : inForce famS2 = {true} := by
          ext b; rw [mem_inForce_iff]; cases b <;> simp [famS2]
        simp only [fam, h1, h2, Set.mem_singleton_iff, Set.iInter_iInter_eq_left, hext]
      · rfl
    · rintro T T' o - (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · cases o with
        | withdraw d => right; cases d; exact ⟨by decide, by decide⟩
        | accept b d => left; cases b <;> cases d <;> exact ⟨by decide, by decide⟩
      · right
        cases o <;> exact ⟨rfl, rfl⟩
  · intro h
    have := congrFun (congrFun h false) ()
    revert this; decide

#print axioms fut_iff
#print axioms fut_question_iff
#print axioms fut_withdraw_iff
#print axioms fut_withdraw_iff_index
#print axioms fut_withdraw_forget_recorded
#print axioms recorded_separates
#print axioms fut_dup_example
#print axioms scenario_split
#print axioms scenario_split_unties
#print axioms scenario_pooled_ties
#print axioms scenario_reachability
#print axioms scenario_pooled_via_E
#print axioms pooled_ties
#print axioms pooled_no_split
#print axioms τ_runOps
#print axioms inForce_translation
#print axioms fut_fam_of_status_eq
#print axioms fam_forgets

end EntryLedger
