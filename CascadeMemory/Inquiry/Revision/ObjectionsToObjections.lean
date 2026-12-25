import CascadeMemory.Histories.Edits.PremiseRecords
import CascadeMemory.Support.Conflicts.StandingEntries

/-!
# Objections that are themselves open to objection

Given which entries object to which, an entry falls to an objection that stands, and stands when every objection to it
falls (`Judged`, `status`).  No entry does both (`Judged.unique`).  An entry with one objector stands exactly when the
objector falls, and falls exactly when it stands (`judged_sole_iff`).  Two entries whose only objectors are each other
neither stand nor fall (`not_judged_mutual`).  The skeptical policy keeps the entries that stand, and the credulous
one those that do not fall (`keeps_status_iff`).

A set `K` with `Stands Set.univ A K` contains every entry that stands and none that falls (`Judged.mem_iff`).  If
objection is well-founded, the entries that stand are the only such set (`stands_iff_judged`).  On cycles, where entries
can be left open, there may be several such sets or none (`Support.Conflicts.exists_stands_cycle_iff`,
`Support.Conflicts.Stands.compl_of_cycle`).

On the states of `Histories.Edits`, `standing` lets only asserted entries object, and `famObjected` is the family of
the entries derived from those that stand.

* A sole objection, by an asserted entry, does what withdrawing its target does, when the target is asserted once and
  does not object to itself (`famObjected_eq_withdraw`).  A target asserted twice survives one withdrawal and not the
  objection (`withdraw_objected_of_two`).
* Readmitting an asserted entry leaves the family under the objections as it was, so it does not lift an objection
  (`famObjected_readmit`).  When all objections come from one entry, asserted once, withdrawing it lifts them
  (`famObjected_withdraw_objector`).
* How a correction treats the entries that depend on the corrected one makes no difference while none of them is in
  (`famObjected_correct`).  In an example it makes none while an objection stands.  Once the objector is
  withdrawn, or when the target also objects to its objector and the policy is credulous, the family is that of the
  correction without objections (`Examples.correction_under_objection`), which depends on the treatment
  (`Histories.Edits.Correct.correction_needs_policy`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Justification

variable {Tok : Type} (A : Tok → Tok → Prop)

/-- `A s t`: entry `s` objects to entry `t`.  `Judged A true t`: `t` stands against the objections; `Judged A false t`:
it falls.  Neither holds when the objections do not settle it, as when two of them answer only each other. -/
inductive Judged : Bool → Tok → Prop
  | stands {t : Tok} : (∀ s, A s t → Judged false s) → Judged true t
  | falls {s t : Tok} : A s t → Judged true s → Judged false t

variable {A}

theorem Judged.unique {b : Bool} {t : Tok} (h : Judged A b t) : ¬ Judged A (!b) t := by
  induction h with
  | stands _ ih => rintro (_ | ⟨hs, h⟩); exact ih _ hs h
  | falls hs _ ih => rintro (h | _); exact ih (h _ hs)

open Classical in
/-- The standing of the objections against `t`: defeated when `t` stands although objected to, upheld when `t` falls. -/
noncomputable def status (A : Tok → Tok → Prop) (t : Tok) : Status :=
  if ∀ s, ¬ A s t then .none else if Judged A true t then .defeated else if Judged A false t then .upheld
  else .unresolved

theorem keeps_status_iff {t : Tok} :
    (keeps true (status A t) ↔ Judged A true t) ∧ (keeps false (status A t) ↔ ¬ Judged A false t) := by
  by_cases h0 : ∀ s, ¬ A s t
  · have h : Judged A true t := .stands fun s hs => absurd hs (h0 s)
    simpa [status, h0, keeps, h] using h.unique
  · by_cases h : Judged A true t
    · simpa [status, h0, keeps, h] using h.unique
    · by_cases h' : Judged A false t <;> simp [status, h0, keeps, h, h']

theorem judged_sole_iff {s t : Tok} (h : ∀ u, A u t ↔ u = s) {b : Bool} : Judged A b t ↔ Judged A (!b) s := by
  constructor
  · rintro (H | ⟨hu, H⟩)
    · exact H s ((h s).2 rfl)
    · exact (h _).1 hu ▸ H
  · intro H
    cases b
    · exact .falls ((h s).2 rfl) H
    · exact .stands fun u hu => (h u).1 hu ▸ H

theorem not_judged_mutual {s u : Tok} (hs : ∀ v, A v s ↔ v = u) (hu : ∀ v, A v u ↔ v = s) {b : Bool} :
    ¬ Judged A b s := by
  suffices ∀ t, Judged A b t → t ≠ s ∧ t ≠ u from fun h => (this s h).1 rfl
  intro t h
  induction h with
  | @stands t _ ih => exact ⟨fun e => (ih u (e ▸ (hs u).2 rfl)).2 rfl, fun e => (ih s (e ▸ (hu s).2 rfl)).1 rfl⟩
  | @falls v t hv _ ih => exact ⟨fun e => ih.2 ((hs v).1 (e ▸ hv)), fun e => ih.1 ((hu v).1 (e ▸ hv))⟩

theorem Judged.mem_iff {K : Set Tok} (hK : Support.Conflicts.Stands Set.univ A K) {b : Bool} {t : Tok}
    (h : Judged A b t) : t ∈ K ↔ b = true := by
  induction h with
  | stands _ ih => exact iff_of_true ((hK _).2 ⟨trivial, fun s hs => by simp [ih s hs]⟩) rfl
  | falls hs _ ih => exact iff_of_false (fun h => ((hK _).1 h).2 _ hs (ih.2 rfl)) Bool.false_ne_true

theorem judged_of_wellFounded (h : WellFounded A) (t : Tok) : Judged A true t ∨ Judged A false t := by
  induction t using h.induction with
  | _ t ih =>
    by_cases hs : ∃ s, A s t ∧ Judged A true s
    · obtain ⟨s, hs, h⟩ := hs
      exact .inr (.falls hs h)
    · exact .inl (.stands fun s h => (ih s h).resolve_left fun h' => hs ⟨s, h, h'⟩)

theorem stands_iff_judged (h : WellFounded A) {K : Set Tok} :
    Support.Conflicts.Stands Set.univ A K ↔ K = {t | Judged A true t} := by
  have key {K : Set Tok} (hK : Support.Conflicts.Stands Set.univ A K) : K = {t | Judged A true t} := by
    ext t
    exact ⟨fun ht => (judged_of_wellFounded h t).resolve_right fun h => by simp [h.mem_iff hK] at ht,
      fun h => (h.mem_iff hK).2 rfl⟩
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨K, hK, -⟩ := Support.Conflicts.existsUnique_stands h Set.univ
  exact key hK ▸ hK

/-! ## Objections on a state of the event model -/

section Standing

open Histories.Edits (Setup St step env Policy)

variable {M C Act : Type}

/-- The asserted entries of `s` that the policy keeps, when only asserted entries object. -/
noncomputable def standing (A : Tok → Tok → Prop) (skeptical : Bool) (s : St M Tok C) : Set Tok :=
  envObj (env s) (status fun u t => u ∈ env s ∧ A u t) skeptical

/-- The family of `s` under the objections `A`: that of the entries derived from those that stand. -/
noncomputable def famObjected (S : Setup M Tok) (A : Tok → Tok → Prop) (skeptical : Bool) (s : St M Tok C) : Set M :=
  fam ⟨S.base, Histories.Edits.cond s, S.just⟩ (standing A skeptical s)

theorem mem_famObjected {S : Setup M Tok} {b : Bool} {s : St M Tok C} {m : M} :
    m ∈ famObjected S A b s ↔
      m ∈ S.base ∧ ∀ t, Histories.Edits.In S (standing A b s) t → Histories.Edits.cond s t m :=
  Iff.rfl

theorem keeps_status_sole {u t : Tok} (hut : u ≠ t) (h : ∀ v w, A v w ↔ v = u ∧ w = t) {b : Bool} {w : Tok} :
    keeps b (status A w) ↔ w ≠ t := by
  have hj {w : Tok} (hw : w ≠ t) : Judged A true w := .stands fun v hv => absurd ((h v w).1 hv).2 hw
  have ht : Judged A false t := .falls ((h u t).2 ⟨rfl, rfl⟩) (hj hut)
  by_cases hw : w = t
  · subst hw
    cases b
    · simpa [keeps_status_iff.2] using ht
    · simpa [keeps_status_iff.1] using ht.unique
  · cases b
    · simpa [keeps_status_iff.2, hw] using (hj hw).unique
    · simpa [keeps_status_iff.1, hw] using hj hw

theorem standing_sole {u t : Tok} (hut : u ≠ t) (h : ∀ v w, A v w ↔ v = u ∧ w = t) {b : Bool} {s : St M Tok C}
    (hu : u ∈ env s) : standing A b s = env s \ {t} := by
  ext w
  have := keeps_status_sole (A := fun v w => v ∈ env s ∧ A v w) hut
    (fun v w => by rw [h]; exact ⟨fun h => h.2, fun h => ⟨h.1 ▸ hu, h⟩⟩) (b := b) (w := w)
  simp [standing, envObj, this]

theorem standing_of_no_objector {b : Bool} {s : St M Tok C} (h : ∀ u ∈ env s, ∀ t, ¬ A u t) :
    standing A b s = env s := by
  ext w
  have : status (fun u t => u ∈ env s ∧ A u t) w = .none := by
    simp only [status]; exact if_pos fun u hu => h u hu.1 w hu.2
  simp [standing, envObj, this, keeps]

variable [DecidableEq Tok] (S : Setup M Tok) (pol : Policy Tok C) {s : St M Tok C} {b : Bool} {u t : Tok}

theorem famObjected_eq_withdraw (hut : u ≠ t) (h : ∀ v w, A v w ↔ v = u ∧ w = t) (hu : u ∈ env s)
    (ht : s.cnt t = 1) :
    famObjected S A b s = Histories.Edits.fam S (step (A := Act) S pol s (.withdraw t)) := by
  have : env (step (A := Act) S pol s (.withdraw t)) = env s \ {t} := by
    ext w; by_cases hw : w = t <;> simp [env, step, hw, ht]
  rw [← Histories.Edits.justification_fam_eq, this, famObjected, standing_sole hut h hu]
  rfl

theorem withdraw_objected_of_two (hut : u ≠ t) (h : ∀ v w, A v w ↔ v = u ∧ w = t) (hu : u ∈ env s)
    (ht : s.cnt t = 2) :
    t ∈ env (step (A := Act) S pol s (.withdraw t)) ∧ t ∉ standing A b s := by
  rw [standing_sole hut h hu]
  simp [env, step, ht]

theorem famObjected_readmit (ht : t ∈ env s) :
    famObjected S A b (step (A := Act) S pol s (.readmit t)) = famObjected S A b s := by
  have : env (step (A := Act) S pol s (.readmit t)) = env s := by
    ext w; by_cases hw : w = t
    · subst hw; simpa [env, step] using ht
    · simp [env, step, hw]
  simp only [famObjected, standing, this]
  rfl

theorem famObjected_withdraw_objector (h : ∀ v w, A v w → v = u) (hu : s.cnt u = 1) :
    famObjected S A b (step (A := Act) S pol s (.withdraw u)) =
      Histories.Edits.fam S (step (A := Act) S pol s (.withdraw u)) := by
  rw [← Histories.Edits.justification_fam_eq, famObjected, standing_of_no_objector]
  intro v hv w hvw
  obtain rfl := h v w hvw
  simp [env, step, hu] at hv

theorem famObjected_correct (pol' : Policy Tok C) (c : C)
    (h : ∀ d, S.Dep d t → ¬ Histories.Edits.In S (standing A b s) d) :
    famObjected S A b (step (A := Act) S pol s (.correct t c)) =
      famObjected S A b (step (A := Act) S pol' s (.correct t c)) := by
  have key (d : Tok) (hd : Histories.Edits.In S (standing A b s) d) (m : M) :
      Histories.Edits.cond (step (A := Act) S pol s (.correct t c)) d m ↔
        Histories.Edits.cond (step (A := Act) S pol' s (.correct t c)) d m := by
    have : ¬ S.Dep d t := fun hdt => h d hdt hd
    simp [Histories.Edits.cond, step, this]
  ext m
  rw [mem_famObjected, mem_famObjected]
  exact and_congr_right fun _ => forall₂_congr fun d hd => key d hd m

end Standing

namespace Examples

open Histories.Edits (run env step St)
open Histories.Edits.Correct (S h idL)

theorem correction_under_objection (pol : Histories.Edits.Policy (Fin 4) (ℕ → Prop)) :
    let one : Fin 4 → Fin 4 → Prop := fun u t => u = 3 ∧ t = 0
    let both : Fin 4 → Fin 4 → Prop := fun u t => u = 3 ∧ t = 0 ∨ u = 0 ∧ t = 3
    let o := h ++ [.assert 3 (fun _ => True) idL]
    (∀ b, famObjected S one b (run S pol o) = Set.univ ∧
      famObjected S one b (run S pol (o ++ [.withdraw 3])) = Histories.Edits.fam S (run S pol h)) ∧
      famObjected S both true (run S pol o) = Set.univ ∧
      famObjected S both false (run S pol o) = Histories.Edits.fam S (run S pol h) := by
  intro one both o
  have hd (d : Fin 4) : S.Dep d 0 ↔ d = 1 ∨ d = 2 := Histories.Edits.Correct.dep_S d
  have henv : env (run S pol o) = {0, 3} := by
    ext w
    fin_cases w <;> simp [o, h, Histories.Edits.Correct.pre, env, run, step, St.init, Function.update_apply]
  have hw : Histories.Edits.fam S (run S pol (o ++ [.withdraw 3])) = Histories.Edits.fam S (run S pol h) := by
    ext m
    simp [Histories.Edits.Correct.mem_famK, o, h, Histories.Edits.Correct.pre, run, step, St.init,
      Function.update_apply, Histories.Edits.cond, idL, Fin.forall_fin_succ, hd]
  have hc : (run S pol o).cnt 3 = 1 := by
    simp [o, h, Histories.Edits.Correct.pre, run, step, St.init, Function.update_apply]
  have h3 (m : ℕ) : Histories.Edits.cond (run S pol o) 3 m := by
    simp [o, h, Histories.Edits.Correct.pre, run, step, St.init, Function.update_apply, Histories.Edits.cond, idL]
  have huniv {A : Fin 4 → Fin 4 → Prop} {b : Bool} (hs : standing A b (run S pol o) ⊆ {3}) :
      famObjected S A b (run S pol o) = Set.univ := by
    refine Set.eq_univ_of_forall fun m => mem_famObjected.2 ⟨trivial, fun t ht => ?_⟩
    have := (Histories.Edits.Correct.in_S _ t).1 (ht.mono hs)
    simp only [Set.mem_singleton_iff, show (0 : Fin 4) ≠ 3 by decide, and_false, or_false] at this
    exact this ▸ h3 m
  have hm : ∀ b, ¬ Judged (fun u t => u ∈ env (run S pol o) ∧ both u t) b 0 := fun b =>
    not_judged_mutual (u := 3) (by simp [henv, both]) (by simp [henv, both])
  have hm' : ∀ b, ¬ Judged (fun u t => u ∈ env (run S pol o) ∧ both u t) b 3 := fun b =>
    not_judged_mutual (u := 0) (by simp [henv, both]) (by simp [henv, both])
  refine ⟨fun b => ⟨huniv ?_, ?_⟩, huniv ?_, ?_⟩
  · rw [standing_sole (by decide) (fun v w => Iff.rfl) (by simp [henv]), henv]
    simp
  · rw [← hw, Histories.Edits.run_append]
    exact famObjected_withdraw_objector (Act := Unit) S pol (fun v w h => h.1) hc
  · rintro t ⟨ht, hk⟩
    rw [henv] at ht
    rcases ht with rfl | ht
    · exact absurd (keeps_status_iff.1.1 hk) (hm _)
    · exact ht
  · have hs : standing both false (run S pol o) = env (run S pol o) := by
      refine Set.Subset.antisymm (fun t h => h.1) fun t ht => ⟨ht, keeps_status_iff.2.2 ?_⟩
      rw [henv] at ht
      rcases ht with rfl | rfl
      · exact hm _
      · exact hm' _
    ext m
    rw [mem_famObjected, hs]
    refine (Histories.Edits.mem_fam S _ m).symm.trans ?_
    simp [Histories.Edits.Correct.mem_famK, o, h, Histories.Edits.Correct.pre, run, step, St.init,
      Function.update_apply, Histories.Edits.cond, idL, Fin.forall_fin_succ, hd]

end Examples

end Cascade.Inquiry.Revision.Justification
