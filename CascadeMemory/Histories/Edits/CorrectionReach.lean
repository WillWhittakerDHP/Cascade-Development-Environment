import CascadeMemory.Histories.Edits.EditTargets

/-!
# Where a correction stops

* `Down S e` is the downstream closure of `e`: the entries that rest on `e` through a chain of justifications.
* `Reach S mode e` holds the entries reached from the corrected entry `e` through entries that re-derive
  (`mode d = true`; `false`: the entry keeps its content).  `tcorrect` replaces the content of exactly the reached
  entries by the contents `new`, which are arbitrary.

**The reach of a transitive correction** lies in the closure (`reach_sub_down`), is all of it when every entry
re-derives (`reach_rederive_all`), and is `e` alone when every entry keeps (`reach_keep_all`).  Re-deriving
every dependent retracts the closure and admits fresh entries with the new contents (`rederive_all_eq_fresh`).  That can
differ from withdrawing the closure from the environment and then admitting the fresh entries
(`Examples.ThreeAlternatives.fresh_differs`), because an entry of the closure may keep standing through support outside
it.  The two leave the same old entries standing exactly when no entry of the closure does (`withdraw_fresh_eq_iff`),
and then the families agree; `withdraw_fresh_fam_eq_iff`, in `RevisionReach`, says exactly when the families agree.

**The family can stop earlier.**  An entry whose content changes need not change its condition on situations, nor the
family (`condChanged_sub_changed`, `Examples.Reading.content_changes_family_does_not`).

**The reach of a withdrawal** lies in the downstream closure of what is withdrawn (`withdraw_reach_sub_down`), and
alternative support can stop it earlier (`Inquiry.Revision.Justification.in_diff_iff`, which holds for `In`, the same
closure; `Examples.ThreeAlternatives.closure_survivor`).

**Computed and stored contents.**  When each entry is either stored or computed from its antecedents by a rule, on a
well-founded justification graph, there is exactly one consistent assignment (`determined`), and a change of what is
stored at `e` changes only entries reached from `e` through computed ones (`consistent_outside_reach`).  Such a change
is the transitive correction in which the computed entries re-derive (`computed_eq_tcorrect`); with every dependent
computed the reach is the whole closure (`reach_eq_down_of_computed`, `computed_correction_eq_fresh`), and a stored
entry can stop it (`Examples.ChainComputed.stored_stops`).

**Rules that read other entries.**  Let `reads d u` say that the rule of the computed entry `d` may read `u`, whether or
not `d` rests on `u`.  If no infinite chain of computed entries reads on from entry to entry, there is still exactly one
consistent assignment (`existsUnique_consistent`), and a change of what is stored at `e` changes only entries that lead
back to `e` by such reading (`unchanged_of_not_reads`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Cascade.Histories.Edits.CorrectionReach

open Edits Classical

variable {M E C : Type} [DecidableEq E]

/-! ## Reach of a transitive correction -/

def Down (S : Setup M E) (e : E) : Set E := {d | Relation.ReflTransGen S.Dep d e}

theorem down_up_closed (S : Setup M E) (e : E) {x u : E} (hxu : S.Dep x u) (hu : u ∈ Down S e) :
    x ∈ Down S e := Relation.ReflTransGen.head hxu hu

/-- One edge of a re-deriving path: `x` rests directly on `y` and `x` re-derives. -/
def RDep (S : Setup M E) (mode : E → Bool) (x y : E) : Prop := S.Dep x y ∧ mode x = true

/-- The entry `d` is reached from the corrected entry `e`: some justification path leads from `d` down to `e`, and all
entries on it before `e` re-derive. -/
def Reach (S : Setup M E) (mode : E → Bool) (e d : E) : Prop := Relation.ReflTransGen (RDep S mode) d e

theorem reach_sub_down (S : Setup M E) (mode : E → Bool) (e : E) :
    {d | Reach S mode e d} ⊆ Down S e := fun d h =>
  Relation.ReflTransGen.mono (fun _ _ (h : RDep S mode _ _) => h.1) _ _ h

theorem reach_rederive_all (S : Setup M E) (e : E) : {d | Reach S (fun _ => true) e d} = Down S e := by
  ext d
  simp only [Set.mem_ofPred_eq, Reach, Down]
  constructor
  · exact Relation.ReflTransGen.mono (fun _ _ (h : RDep S _ _ _) => h.1) _ _
  · exact Relation.ReflTransGen.mono (fun _ _ h => (⟨h, rfl⟩ : RDep S (fun _ => true) _ _)) _ _

theorem reach_keep_all (S : Setup M E) (e : E) : {d | Reach S (fun _ => false) e d} = {e} := by
  ext d
  simp only [Set.mem_ofPred_eq, Reach, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨_, hc, _⟩
    · exact h
    · exact absurd hc.2 (by simp)
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem keep_not_reach (S : Setup M E) (mode : E → Bool) (e k : E) (hk : mode k = false) (hke : k ≠ e) :
    ¬ Reach S mode e k := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨_, hc, _⟩
  · exact hke h
  · exact absurd hc.2 (by simp [hk])

/-- Transitive correction: every reached entry takes its recomputed content. -/
noncomputable def tcorrect (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C)
    (s : St M E C) : St M E C :=
  { s with content := fun d => if Reach S mode e d then new d else s.content d }

/-- Entries whose content changes. -/
def Changed (s s' : St M E C) : Set E := {d | s'.content d ≠ s.content d}

theorem changed_eq (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C) (s : St M E C) :
    Changed s (tcorrect S mode e new s) = {d | Reach S mode e d ∧ new d ≠ s.content d} := by
  ext d
  simp only [Changed, tcorrect, Set.mem_ofPred_eq]
  by_cases h : Reach S mode e d <;> simp [h]

theorem changed_sub_down (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C) (s : St M E C) :
    Changed s (tcorrect S mode e new s) ⊆ Down S e := by
  rw [changed_eq]; exact fun d hd => reach_sub_down S mode e hd.1

/-- Family over old premises `O` (old contents) and fresh premises `F` (new contents): the family
over the premise type `E ⊕ E`. -/
def famWith (S : Setup M E) (s : St M E C) (new : E → Option C) (O F : Set E) : Set M :=
  Cascade.Support.fam S.base
    (Sum.elim (Histories.Edits.cond s) (fun d m => ∀ c, new d = some c → s.law d c m))
    ({p | ∃ t ∈ O, p = Sum.inl t} ∪ {p | ∃ d ∈ F, p = Sum.inr d})

theorem mem_famWith (S : Setup M E) (s : St M E C) (new : E → Option C) (O F : Set E) (m : M) :
    m ∈ famWith S s new O F ↔ m ∈ S.base ∧ (∀ t ∈ O, Histories.Edits.cond s t m) ∧
      (∀ d ∈ F, ∀ c, new d = some c → s.law d c m) := by
  simp only [famWith, Cascade.Support.fam, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun t ht => h _ (Or.inl ⟨t, ht, rfl⟩), fun d hd => h _ (Or.inr ⟨d, hd, rfl⟩)⟩
  · rintro ⟨hb, h1, h2⟩
    refine ⟨hb, fun p hp => ?_⟩
    rcases hp with ⟨t, ht, rfl⟩ | ⟨d, hd, rfl⟩
    · exact h1 t ht
    · exact h2 d hd

theorem rederive_all_eq_fresh (S : Setup M E) (e : E) (new : E → Option C) (s : St M E C) :
    fam S (tcorrect S (fun _ => true) e new s) =
      famWith S s new {t | t ∉ Down S e ∧ In S (env s) t} {d | d ∈ Down S e ∧ In S (env s) d} := by
  have hR : ∀ d, Reach S (fun _ => true) e d ↔ d ∈ Down S e := fun d => by
    rw [← reach_rederive_all S e]; rfl
  ext m
  rw [mem_famWith, mem_fam]
  have henv : env (tcorrect S (fun _ => true) e new s) = env s := rfl
  rw [henv]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun t ⟨htD, hin⟩ c hc => ?_, fun d ⟨hdD, hin⟩ c hc => ?_⟩
    · have := h t hin c
      have e' : (tcorrect S (fun _ => true) e new s).content t = s.content t := by
        simp only [tcorrect]; rw [if_neg (fun h' => htD ((hR t).1 h'))]
      exact this (by rw [e']; exact hc)
    · have := h d hin c
      have e' : (tcorrect S (fun _ => true) e new s).content d = new d := by
        simp only [tcorrect]; rw [if_pos ((hR d).2 hdD)]
      exact this (by rw [e']; exact hc)
  · rintro ⟨hb, h1, h2⟩
    refine ⟨hb, fun t hin c hc => ?_⟩
    by_cases htD : t ∈ Down S e
    · simp only [tcorrect, if_pos ((hR t).2 htD)] at hc
      exact h2 t ⟨htD, hin⟩ c hc
    · simp only [tcorrect, if_neg (fun h => htD ((hR t).1 h))] at hc
      exact h1 t ⟨htD, hin⟩ c hc

theorem in_outside_down (S : Setup M E) (e : E) (D : Set E) {t : E} (ht : t ∉ Down S e) :
    In S (D \ Down S e) t ↔ In S D t := by
  constructor
  · exact fun h => h.mono Set.diff_subset
  · intro h
    revert ht
    induction h with
    | asserted hm => intro ht; exact .asserted ⟨hm, ht⟩
    | @derived t B hB _ ih =>
      intro ht
      refine .derived hB fun u hu => ih u hu fun huD => ht (down_up_closed S e ⟨B, hB, hu⟩ huD)

theorem withdraw_fresh_eq_iff (S : Setup M E) (e : E) (D : Set E) :
    {t | In S (D \ Down S e) t} = {t | t ∉ Down S e ∧ In S D t} ↔
      ∀ d ∈ Down S e, ¬ In S (D \ Down S e) d := by
  constructor
  · intro h d hd hin
    have : d ∈ {t | t ∉ Down S e ∧ In S D t} := h ▸ hin
    exact this.1 hd
  · intro h
    ext t
    simp only [Set.mem_ofPred_eq]
    by_cases ht : t ∈ Down S e
    · exact ⟨fun hin => absurd hin (h t ht), fun hh => absurd ht hh.1⟩
    · rw [in_outside_down S e D ht]; exact ⟨fun hin => ⟨ht, hin⟩, fun hh => hh.2⟩

/-! ## The family can stop before the content reach -/

def CondChanged (s s' : St M E C) : Set E :=
  {d | Histories.Edits.cond s' d ≠ Histories.Edits.cond s d}

theorem condChanged_sub_changed (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C)
    (s : St M E C) : CondChanged s (tcorrect S mode e new s) ⊆ Changed s (tcorrect S mode e new s) := by
  intro d hd hc
  apply hd
  funext m
  simp only [Histories.Edits.cond]
  rw [hc]; rfl

end Cascade.Histories.Edits.CorrectionReach
namespace Cascade.Histories.Edits.Examples.Reading
open Cascade.Histories.Edits Classical
variable {M E C : Type} [DecidableEq E]

/-- One entry: a gauge reading, read through the law "above 5 means leaking". -/
def S : Setup Bool (Fin 1) := ⟨Set.univ, fun _ => ∅⟩
def law : ℕ → Bool → Prop := fun c m => 5 < c → m = true
def s0 : St Bool (Fin 1) ℕ := ⟨fun _ => 1, fun _ => some 7, fun _ => law⟩
noncomputable def s1 : St Bool (Fin 1) ℕ := CorrectionReach.tcorrect S (fun _ => true) 0 (fun _ => some 9) s0

theorem fam_eq (s : St Bool (Fin 1) ℕ) (hc : 0 < s.cnt 0) (c : ℕ) (hcont : s.content 0 = some c)
    (hl : s.law 0 = law) (h5 : 5 < c) : fam S s = {true} := by
  ext m
  rw [mem_fam]
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    exact h 0 (.asserted hc) c hcont |> fun h' => by rw [hl] at h'; exact h' h5
  · rintro rfl
    refine ⟨trivial, fun t _ c' _ => ?_⟩
    have : t = 0 := Subsingleton.elim _ _
    subst this
    rw [hl]; intro _; rfl

theorem content_changes_family_does_not :
    CorrectionReach.Changed s0 s1 = {0} ∧ CorrectionReach.CondChanged s0 s1 = ∅ ∧ fam S s1 = fam S s0 := by
  have hreach : CorrectionReach.Reach S (fun _ => true) 0 (0 : Fin 1) := .refl
  have c1 : s1.content 0 = some 9 := by simp [s1, CorrectionReach.tcorrect, hreach]
  refine ⟨?_, ?_, ?_⟩
  · ext d; fin_cases d; simp [CorrectionReach.Changed, c1, s0]
  · ext d; fin_cases d
    simp only [CorrectionReach.CondChanged, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    funext m
    show (∀ c, s1.content 0 = some c → s1.law 0 c m) = (∀ c, s0.content 0 = some c → s0.law 0 c m)
    rw [c1]
    simp [s0, s1, CorrectionReach.tcorrect, law]
  · rw [fam_eq s1 (by decide) 9 c1 rfl (by norm_num), fam_eq s0 (by decide) 7 rfl rfl (by norm_num)]

end Cascade.Histories.Edits.Examples.Reading

/-! ## A keep-entry stops the reach -/

namespace Cascade.Histories.Edits.Examples.Chain
open Cascade.Histories.Edits Classical
variable {M E C : Type} [DecidableEq E]

/-- `2` rests on `1`, `1` rests on `0`. -/
def S : Setup Unit (Fin 3) := ⟨Set.univ, fun t => if t = 1 then {{0}} else if t = 2 then {{1}} else ∅⟩

theorem dep10 : S.Dep 1 0 := ⟨{0}, by simp [S], rfl⟩
theorem dep21 : S.Dep 2 1 := ⟨{1}, by simp [S], rfl⟩

theorem dep_iff (x y : Fin 3) : S.Dep x y ↔ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) := by
  fin_cases x <;> fin_cases y <;> simp [Setup.Dep, S]

theorem keep_stops_reach :
    (2 : Fin 3) ∈ CorrectionReach.Down S 0 ∧ ¬ CorrectionReach.Reach S (fun t => decide (t ≠ 1)) 0 2 ∧
      CorrectionReach.Reach S (fun _ => true) 0 2 := by
  have hd : (2 : Fin 3) ∈ CorrectionReach.Down S 0 :=
    Relation.ReflTransGen.head dep21 (Relation.ReflTransGen.single dep10)
  refine ⟨hd, ?_, ?_⟩
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨u, ⟨hdep, -⟩, hu⟩
    · exact absurd h (by decide)
    · rw [dep_iff] at hdep
      rcases hdep with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h (by decide)
      · exact CorrectionReach.keep_not_reach S _ 0 1 (by decide) (by decide) hu
  · have : (2 : Fin 3) ∈ {d | CorrectionReach.Reach S (fun _ => true) 0 d} := by
      rw [CorrectionReach.reach_rederive_all]; exact hd
    exact this

end Cascade.Histories.Edits.Examples.Chain
namespace Cascade.Histories.Edits.CorrectionReach
open Cascade.Histories.Edits Classical
variable {M E C : Type} [DecidableEq E]

/-! ## Reach of a withdrawal -/

theorem withdraw_reach_sub_down (S : Setup M E) (D W : Set E) {t : E} (h : In S D t)
    (hlost : ¬ In S (D \ W) t) : ∃ w ∈ W, t ∈ Down S w := by
  induction h with
  | @asserted t hm =>
    by_cases hw : t ∈ W
    · exact ⟨t, hw, Relation.ReflTransGen.refl⟩
    · exact (hlost (.asserted ⟨hm, hw⟩)).elim
  | @derived t B hB _ ih =>
    by_cases hall : ∀ u ∈ B, In S (D \ W) u
    · exact (hlost (.derived hB hall)).elim
    · simp only [not_forall, exists_prop] at hall
      obtain ⟨u, hu, hnu⟩ := hall
      obtain ⟨w, hw, hdown⟩ := ih u hu hnu
      exact ⟨w, hw, down_up_closed S w (⟨B, hB, hu⟩ : S.Dep t u) hdown⟩

end Cascade.Histories.Edits.CorrectionReach
namespace Cascade.Histories.Edits.Examples.ThreeAlternatives
open Cascade.Histories.Edits Classical
variable {M E C : Type} [DecidableEq E]

/-- Entries say "the value is `c`", and entry `2` is justified by `{0}` or by `{1}`. -/
def SB : Setup Bool (Fin 3) := ⟨Set.univ, fun t => if t = 2 then {{0}, {1}} else ∅⟩
def lawB : Bool → Bool → Prop := fun c m => m = c
/-- Entries `0` and `1` are asserted; `0` and `2` say `true`, and `1` says nothing. -/
def s : St Bool (Fin 3) Bool :=
  ⟨fun t => if t = 2 then 0 else 1, fun t => if t = 1 then none else some true, fun _ => lawB⟩
/-- Entry `0` is corrected to `false`, and `2` re-derived to `false`. -/
def new : Fin 3 → Option Bool := fun t => if t = 1 then none else some false

theorem in_twoB (D : Set (Fin 3)) : In SB D 2 ↔ 2 ∈ D ∨ 0 ∈ D ∨ 1 ∈ D :=
  Inquiry.Revision.Justification.Examples.Alternatives.in_two_iff D

theorem in_otherB (D : Set (Fin 3)) (t : Fin 3) (ht : t ≠ 2) : In SB D t ↔ t ∈ D := by
  rw [in_iff_of_flat SB ?_ D t]
  · simp [SB, ht]
  · intro t B hB u _
    by_cases ht : t = 2
    · subst ht
      simp only [SB, if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl <;> simp_all [SB]
    · simp [SB, ht] at hB

theorem downB : CorrectionReach.Down SB 0 = {0, 2} := by
  ext d
  simp only [CorrectionReach.Down, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, hr⟩
    · exact Or.inl h
    · obtain ⟨B, hB, hcB⟩ := hc
      by_cases hd : d = 2
      · exact Or.inr hd
      · simp [SB, hd] at hB
  · rintro (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨{0}, by simp [SB], rfl⟩

theorem env_s : env s = {0, 1} := by
  ext t; fin_cases t <;> simp [env, s]

theorem closure_survivor :
    (2 : Fin 3) ∈ CorrectionReach.Down SB 0 ∧ In SB ({0, 1} \ CorrectionReach.Down SB 0) 2 := by
  rw [downB]; refine ⟨by simp, ?_⟩; rw [in_twoB]; simp

theorem fresh_differs :
    fam SB (CorrectionReach.tcorrect SB (fun _ => true) 0 new s) = {false} ∧
      CorrectionReach.famWith SB s new {t | In SB (env s \ CorrectionReach.Down SB 0) t}
        {d | d ∈ CorrectionReach.Down SB 0 ∧ In SB (env s) d} = ∅ := by
  constructor
  · rw [CorrectionReach.rederive_all_eq_fresh, downB, env_s]
    ext m
    rw [CorrectionReach.mem_famWith]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨-, -, h2⟩
      exact h2 0 ⟨Or.inl rfl, (in_otherB _ 0 (by decide)).2 (by simp)⟩ false (by simp [new])
    · rintro rfl
      refine ⟨trivial, fun t ⟨⟨h0, h2⟩, _⟩ c hc => ?_, fun d _ c hc => ?_⟩
      · fin_cases t
        · exact absurd rfl h0
        · simp [s] at hc
        · exact absurd rfl h2
      · simp only [new] at hc
        split_ifs at hc
        simp at hc; subst hc; rfl
  · rw [downB, env_s]
    ext m
    rw [CorrectionReach.mem_famWith]
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro ⟨-, h1, h2⟩
    have a := h1 2 ((in_twoB _).2 (Or.inr (Or.inr (by simp))))
    have b := h2 0 ⟨Or.inl rfl, (in_otherB _ 0 (by decide)).2 (by simp)⟩ false (by simp [new])
    have a' := a true (by simp [s])
    simp [s, lawB] at a' b
    rw [a'] at b; exact Bool.noConfusion b

end Cascade.Histories.Edits.Examples.ThreeAlternatives
namespace Cascade.Histories.Edits.CorrectionReach
open Cascade.Histories.Edits Classical
variable {M E C : Type} [DecidableEq E]

/-! ## Computed and stored dependents -/

/-! `y` is an antecedent of `x` when `S.Dep x y`; the antecedent relation is `flip S.Dep`. -/

/-- A rule for `d` reads only `d`'s antecedents. -/
def Local (S : Setup M E) (rule : E → (E → Option C) → Option C) : Prop :=
  ∀ d (κ κ' : E → Option C), (∀ u, S.Dep d u → κ u = κ' u) → rule d κ = rule d κ'

/-- Contents `κ` are consistent with stored contents `σ`: a computed entry (`kind d = true`) carries its
rule applied to the current contents; a stored entry carries what was stored. -/
def Consistent (kind : E → Bool) (rule : E → (E → Option C) → Option C) (σ κ : E → Option C) : Prop :=
  ∀ d, κ d = if kind d = true then rule d κ else σ d

/-- The rule of each computed entry reads only the entries that `reads` gives it. -/
def ReadsOnly (kind : E → Bool) (reads : E → E → Prop) (rule : E → (E → Option C) → Option C) : Prop :=
  ∀ d, kind d = true → ∀ κ κ' : E → Option C, (∀ u, reads d u → κ u = κ' u) → rule d κ = rule d κ'

section Reads

variable {kind : E → Bool} {reads : E → E → Prop} {rule : E → (E → Option C) → Option C}

omit [DecidableEq E] in
theorem existsUnique_consistent (hwf : WellFounded (flip fun d u => kind d = true ∧ reads d u))
    (h : ReadsOnly kind reads rule) (σ : E → Option C) : ∃! κ, Consistent kind rule σ κ := by
  let F : ∀ d, (∀ u, flip (fun d u => kind d = true ∧ reads d u) u d → Option C) → Option C := fun d f =>
    if kind d = true then rule d fun u => if hu : kind d = true ∧ reads d u then f u hu else none else σ d
  have hc : Consistent kind rule σ (hwf.fix F) := fun d => by
    rw [hwf.fix_eq]
    by_cases hd : kind d = true
    · simp only [F, hd, if_true]
      exact h d hd _ _ fun u hu => by simp [hu]
    · simp [F, hd]
  refine ⟨_, hc, fun κ hκ => funext fun d => ?_⟩
  refine hwf.induction (C := fun d => κ d = hwf.fix F d) d fun d ih => ?_
  rw [hκ d, hc d]
  split_ifs with hk
  exacts [h d hk _ _ fun u hu => ih u ⟨hk, hu⟩, rfl]

omit [DecidableEq E] in
theorem unchanged_of_not_reads (hwf : WellFounded (flip fun d u => kind d = true ∧ reads d u))
    (h : ReadsOnly kind reads rule) {e : E} {σ σ' κ κ' : E → Option C} (hσ : ∀ d, d ≠ e → σ' d = σ d)
    (hκ : Consistent kind rule σ κ) (hκ' : Consistent kind rule σ' κ') {d : E}
    (hd : ¬ Relation.ReflTransGen (fun d u => kind d = true ∧ reads d u) d e) : κ' d = κ d := by
  revert hd
  refine hwf.induction
    (C := fun d => ¬ Relation.ReflTransGen (fun d u => kind d = true ∧ reads d u) d e → κ' d = κ d) d
    fun d ih hd => ?_
  rw [hκ d, hκ' d]
  split_ifs with hk
  · exact h d hk κ' κ fun u hu => ih u ⟨hk, hu⟩ fun hr => hd (.head ⟨hk, hu⟩ hr)
  · exact hσ d fun hde => hd (hde ▸ .refl)

end Reads

theorem determined (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (σ : E → Option C) :
    ∃! κ, Consistent kind rule σ κ :=
  existsUnique_consistent (Subrelation.wf (fun h => h.2) hwf) (fun d _ => hloc d) σ

theorem consistent_outside_reach (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (e : E) {σ σ' κ κ' : E → Option C}
    (hσ : ∀ d, d ≠ e → σ' d = σ d) (h : Consistent kind rule σ κ) (h' : Consistent kind rule σ' κ')
    (d : E) (hd : ¬ Reach S kind e d) : κ' d = κ d :=
  unchanged_of_not_reads (Subrelation.wf (fun h => h.2) hwf) (fun d _ => hloc d) hσ h h' fun hr =>
    hd <| Relation.ReflTransGen.mono (fun _ _ h => ⟨h.2, h.1⟩) _ _ hr

theorem computed_eq_tcorrect (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (e : E) {σ σ' κ κ' : E → Option C}
    (hσ : ∀ d, d ≠ e → σ' d = σ d) (h : Consistent kind rule σ κ) (h' : Consistent kind rule σ' κ')
    (cnt : E → ℕ) (law : E → C → M → Prop) :
    tcorrect S kind e κ' (⟨cnt, κ, law⟩ : St M E C) = ⟨cnt, κ', law⟩ := by
  simp only [tcorrect, St.mk.injEq, true_and, and_true]
  funext d
  by_cases hr : Reach S kind e d
  · rw [if_pos hr]
  · rw [if_neg hr]; exact (consistent_outside_reach S kind rule hwf hloc e hσ h h' d hr).symm

theorem reach_eq_down_of_computed (S : Setup M E) (kind : E → Bool) (e : E)
    (hall : ∀ d ∈ Down S e, d ≠ e → kind d = true) : {d | Reach S kind e d} = Down S e := by
  apply Set.Subset.antisymm (reach_sub_down S kind e)
  intro d hd
  have hd' : Relation.ReflTransGen S.Dep d e := hd
  induction hd' using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head d c hdc hce ih =>
    by_cases hde : d = e
    · subst hde; exact .refl
    · exact .head ⟨hdc, hall d (Relation.ReflTransGen.head hdc hce) hde⟩ (ih hce)

theorem tcorrect_congr (S : Setup M E) (k k' : E → Bool) (e : E) (new : E → Option C) (s : St M E C)
    (hk : ∀ d, Reach S k e d ↔ Reach S k' e d) : tcorrect S k e new s = tcorrect S k' e new s := by
  simp only [tcorrect]
  congr 1
  funext d
  by_cases hr : Reach S k e d
  · rw [if_pos hr, if_pos ((hk d).1 hr)]
  · rw [if_neg hr, if_neg (fun h => hr ((hk d).2 h))]

theorem computed_correction_eq_fresh (S : Setup M E) (kind : E → Bool)
    (rule : E → (E → Option C) → Option C) (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (e : E)
    (hall : ∀ d ∈ Down S e, d ≠ e → kind d = true) {σ σ' κ κ' : E → Option C}
    (hσ : ∀ d, d ≠ e → σ' d = σ d) (h : Consistent kind rule σ κ) (h' : Consistent kind rule σ' κ')
    (cnt : E → ℕ) (law : E → C → M → Prop) :
    fam S (⟨cnt, κ', law⟩ : St M E C) =
      famWith S ⟨cnt, κ, law⟩ κ' {t | t ∉ Down S e ∧ In S (env (⟨cnt, κ, law⟩ : St M E C)) t}
        {d | d ∈ Down S e ∧ In S (env (⟨cnt, κ, law⟩ : St M E C)) d} := by
  rw [← computed_eq_tcorrect S kind rule hwf hloc e hσ h h' cnt law,
    tcorrect_congr S kind (fun _ => true) e κ' _ ?_, rederive_all_eq_fresh]
  intro d
  have e1 : Reach S kind e d ↔ d ∈ Down S e := by
    rw [← reach_eq_down_of_computed S kind e hall]; rfl
  have e2 : Reach S (fun _ => true) e d ↔ d ∈ Down S e := by
    rw [← reach_rederive_all S e]; rfl
  rw [e1, e2]

end Cascade.Histories.Edits.CorrectionReach
namespace Cascade.Histories.Edits.Examples.ChainComputed
open Cascade.Histories.Edits Classical
variable {M E C : Type} [DecidableEq E]

open Examples.Chain

/-- `1` re-states `0`, `2` re-states `1` (copies, as computed rules). -/
def rule : Fin 3 → (Fin 3 → Option ℕ) → Option ℕ := fun d k => if d = 1 then k 0 else if d = 2 then k 1 else none

theorem wf : WellFounded (flip Chain.S.Dep) := by
  refine Subrelation.wf (r := (· < · : Fin 3 → Fin 3 → Prop)) ?_ wellFounded_lt
  intro y x hyx
  have : Chain.S.Dep x y := hyx
  rw [dep_iff] at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem loc : CorrectionReach.Local Chain.S rule := by
  intro d κ κ' h
  fin_cases d
  · rfl
  · exact h 0 dep10
  · exact h 1 dep21

def allC : Fin 3 → Bool := fun d => decide (d ≠ 0)
def mixC : Fin 3 → Bool := fun d => decide (d = 2)

theorem stored_stops :
    CorrectionReach.Consistent allC rule ![some 7, none, none] ![some 7, some 7, some 7] ∧
      CorrectionReach.Consistent allC rule ![some 3, none, none] ![some 3, some 3, some 3] ∧
      CorrectionReach.Consistent mixC rule ![some 7, some 7, none] ![some 7, some 7, some 7] ∧
      CorrectionReach.Consistent mixC rule ![some 3, some 7, none] ![some 3, some 7, some 7] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro d <;> fin_cases d <;> rfl

end Cascade.Histories.Edits.Examples.ChainComputed
