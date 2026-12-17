import Research.B007.EditTargets
import Cascade.Support

/-!
# B007 · Where does a correction stop?

Builds on `Research/B007/EditTargets.lean` (commit 80e651e7, unchanged).  Not adopted.

* `Down S e`: the downstream closure of `e` (entries resting on `e` through a chain of justifications).
* `Reach S mode e`: entries reached from the corrected entry `e` through re-deriving entries
  (`mode d = true`: re-derive; `false`: keep).  `tcorrect` replaces the content of exactly the reached
  entries by the policy's recomputed contents `new` (the rule that computes `new` is abstracted).
* (a) `reach_iff`, `reach_sub_down`, `reach_rederive_all`, `reach_keep_all`, `keep_not_reach`,
  `changed_eq`, `changed_sub_down`; `rederive_all_eq_fresh`, `withdraw_fresh_eq_iff`, `Alt3.fresh_differs`.
* (b) `condChanged_sub_changed`, `Reading.content_changes_family_does_not`.
* (c) `in_diff_iff`, `withdraw_reach_sub_down`, `Alt3.alternative_support`.
* Computed vs stored (critic-4): `Consistent`, `determined`, `consistent_outside_reach`,
  `changed_sub_computed_reach`, `computed_eq_tcorrect`, `reach_eq_down_of_computed`,
  `computed_correction_eq_fresh`, `ChainComputed.stored_stops`; nonempty families:
  `valves_families_nonempty`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace B007.CorrectionReach

open B007.EditTargets Classical

variable {M E C : Type} [DecidableEq E]

/-! ## (a) Reach of a transitive correction -/

theorem rtg_mono {α : Type} {r p : α → α → Prop} (H : ∀ a b, r a b → p a b) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (H _ _ hbc)

def Down (S : Setup M E) (e : E) : Set E := {d | Relation.ReflTransGen S.Dep d e}

theorem down_up_closed (S : Setup M E) (e : E) {x u : E} (hxu : S.Dep x u) (hu : u ∈ Down S e) :
    x ∈ Down S e := Relation.ReflTransGen.head hxu hu

inductive Reach (S : Setup M E) (mode : E → Bool) (e : E) : E → Prop
  | self : Reach S mode e e
  | step {d u : E} : Reach S mode e u → S.Dep d u → mode d = true → Reach S mode e d

/-- One edge of a re-deriving path: `x` rests directly on `y` and `x` re-derives. -/
def RDep (S : Setup M E) (mode : E → Bool) (x y : E) : Prop := S.Dep x y ∧ mode x = true

/-- **Reach characterized**: `d` is reached iff some justification path from `d` down to `e` has every
entry except `e` in re-derive mode (so the reach stops at the first keep-entry on each path). -/
theorem reach_iff (S : Setup M E) (mode : E → Bool) (e d : E) :
    Reach S mode e d ↔ Relation.ReflTransGen (RDep S mode) d e := by
  constructor
  · intro h
    induction h with
    | self => exact Relation.ReflTransGen.refl
    | step _ hdep hm ih => exact Relation.ReflTransGen.head ⟨hdep, hm⟩ ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Reach.self
    | head hdu _ ih => exact Reach.step ih hdu.1 hdu.2

theorem reach_sub_down (S : Setup M E) (mode : E → Bool) (e : E) :
    {d | Reach S mode e d} ⊆ Down S e := fun d h =>
  rtg_mono (fun _ _ (h : RDep S mode _ _) => h.1) ((reach_iff S mode e d).1 h)

theorem reach_rederive_all (S : Setup M E) (e : E) : {d | Reach S (fun _ => true) e d} = Down S e := by
  ext d
  simp only [Set.mem_ofPred_eq, reach_iff, Down]
  constructor
  · exact rtg_mono (fun _ _ (h : RDep S _ _ _) => h.1)
  · exact rtg_mono (fun _ _ h => (⟨h, rfl⟩ : RDep S (fun _ => true) _ _))

theorem reach_keep_all (S : Setup M E) (e : E) : {d | Reach S (fun _ => false) e d} = {e} := by
  ext d
  simp only [Set.mem_ofPred_eq, reach_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨_, hc, _⟩
    · exact h
    · exact absurd hc.2 (by simp)
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem keep_not_reach (S : Setup M E) (mode : E → Bool) (e k : E) (hk : mode k = false) (hke : k ≠ e) :
    ¬ Reach S mode e k := by
  intro h
  cases h with
  | self => exact hke rfl
  | step _ _ hm => rw [hk] at hm; exact Bool.noConfusion hm

/-- Transitive correction: every reached entry takes its recomputed content. -/
noncomputable def tcorrect (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C)
    (s : St M E C) : St M E C :=
  { s with content := fun d => if Reach S mode e d then new d else s.content d }

/-- Entries whose content changes. -/
def Changed (s s' : St M E C) : Set E := {d | s'.content d ≠ s.content d}

theorem tcorrect_cnt_law (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C) (s : St M E C) :
    (tcorrect S mode e new s).cnt = s.cnt ∧ (tcorrect S mode e new s).law = s.law := ⟨rfl, rfl⟩

theorem changed_eq (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C) (s : St M E C) :
    Changed s (tcorrect S mode e new s) = {d | Reach S mode e d ∧ new d ≠ s.content d} := by
  ext d
  simp only [Changed, tcorrect, Set.mem_ofPred_eq]
  by_cases h : Reach S mode e d <;> simp [h]

theorem changed_sub_down (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C) (s : St M E C) :
    Changed s (tcorrect S mode e new s) ⊆ Down S e := by
  rw [changed_eq]; exact fun d hd => reach_sub_down S mode e hd.1

/-- Family over old premises `O` (old contents) and fresh premises `F` (new contents), as Book I's
family over the premise type `E ⊕ E`. -/
def famWith (S : Setup M E) (s : St M E C) (new : E → Option C) (O F : Set E) : Set M :=
  Cascade.Support.fam S.base
    (Sum.elim (B007.EditTargets.cond s) (fun d m => ∀ c, new d = some c → s.law d c m))
    ({p | ∃ t ∈ O, p = Sum.inl t} ∪ {p | ∃ d ∈ F, p = Sum.inr d})

theorem mem_famWith (S : Setup M E) (s : St M E C) (new : E → Option C) (O F : Set E) (m : M) :
    m ∈ famWith S s new O F ↔ m ∈ S.base ∧ (∀ t ∈ O, B007.EditTargets.cond s t m) ∧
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

/-- **Transitive re-derivation is retract-the-closure-then-admit-fresh.**  Re-deriving at every
dependent gives the family of: the old entries outside the downstream closure that stood, together
with fresh entries carrying the new contents for every closure entry that stood. -/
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

/-- Outside the closure, withdrawing the closure changes no standing. -/
theorem in_outside_down (S : Setup M E) (e : E) (D : Set E) {t : E} (ht : t ∉ Down S e) :
    In S (D \ Down S e) t ↔ In S D t := by
  constructor
  · exact in_mono Set.diff_subset
  · intro h
    revert ht
    induction h with
    | asserted hm => intro ht; exact In.asserted ⟨hm, ht⟩
    | @derived t B hB _ ih =>
      intro ht
      refine In.derived hB fun u hu => ih u hu fun huD => ht (down_up_closed S e ⟨B, hB, hu⟩ huD)

/-- **When the environment withdrawal agrees with retracting the closure**: exactly when no closure
entry keeps standing through support that avoids the closure. -/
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

/-- Consequently, under that condition, transitive re-derivation equals A10-style withdrawal of the
closure from the environment followed by fresh admission. -/
theorem rederive_all_eq_withdraw_fresh (S : Setup M E) (e : E) (new : E → Option C) (s : St M E C)
    (h : ∀ d ∈ Down S e, ¬ In S (env s \ Down S e) d) :
    fam S (tcorrect S (fun _ => true) e new s) =
      famWith S s new {t | In S (env s \ Down S e) t} {d | d ∈ Down S e ∧ In S (env s) d} := by
  rw [rederive_all_eq_fresh, (withdraw_fresh_eq_iff S e (env s)).2 h]

/-! ## (b) The family can stop before the content reach -/

def CondChanged (s s' : St M E C) : Set E :=
  {d | B007.EditTargets.cond s' d ≠ B007.EditTargets.cond s d}

theorem condChanged_sub_changed (S : Setup M E) (mode : E → Bool) (e : E) (new : E → Option C)
    (s : St M E C) : CondChanged s (tcorrect S mode e new s) ⊆ Changed s (tcorrect S mode e new s) := by
  intro d hd hc
  apply hd
  funext m
  simp only [B007.EditTargets.cond]
  rw [hc]; rfl

namespace Reading

/-- One entry: a gauge reading, read through the law "above 5 means leaking". -/
def S : Setup Bool (Fin 1) := ⟨Set.univ, fun _ => ∅⟩
def law : ℕ → Bool → Prop := fun c m => 5 < c → m = true
def s0 : St Bool (Fin 1) ℕ := ⟨fun _ => 1, fun _ => some 7, fun _ => law⟩
noncomputable def s1 : St Bool (Fin 1) ℕ := tcorrect S (fun _ => true) 0 (fun _ => some 9) s0

theorem fam_eq (s : St Bool (Fin 1) ℕ) (hc : 0 < s.cnt 0) (c : ℕ) (hcont : s.content 0 = some c)
    (hl : s.law 0 = law) (h5 : 5 < c) : fam S s = {true} := by
  ext m
  rw [mem_fam]
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    exact h 0 (In.asserted hc) c hcont |> fun h' => by rw [hl] at h'; exact h' h5
  · rintro rfl
    refine ⟨trivial, fun t _ c' _ => ?_⟩
    have : t = 0 := Subsingleton.elim _ _
    subst this
    rw [hl]; intro _; rfl

/-- **Content reach without family reach**: correcting the reading 7 to 9 changes the entry's
content, and neither its condition on situations nor the family. -/
theorem content_changes_family_does_not :
    Changed s0 s1 = {0} ∧ CondChanged s0 s1 = ∅ ∧ fam S s1 = fam S s0 := by
  have hreach : Reach S (fun _ => true) 0 (0 : Fin 1) := Reach.self
  have c1 : s1.content 0 = some 9 := by simp [s1, tcorrect, hreach]
  refine ⟨?_, ?_, ?_⟩
  · ext d; fin_cases d; simp [Changed, c1, s0]
  · ext d; fin_cases d
    simp only [CondChanged, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    funext m
    show (∀ c, s1.content 0 = some c → s1.law 0 c m) = (∀ c, s0.content 0 = some c → s0.law 0 c m)
    rw [c1]
    simp [s0, s1, tcorrect, law]
  · rw [fam_eq s1 (by decide) 9 c1 rfl (by norm_num), fam_eq s0 (by decide) 7 rfl rfl (by norm_num)]

end Reading

/-! ## A keep-entry stops the reach -/

namespace Chain

/-- `2` rests on `1`, `1` rests on `0`. -/
def S : Setup Unit (Fin 3) := ⟨Set.univ, fun t => if t = 1 then {{0}} else if t = 2 then {{1}} else ∅⟩

theorem dep10 : S.Dep 1 0 := ⟨{0}, by simp [S], rfl⟩
theorem dep21 : S.Dep 2 1 := ⟨{1}, by simp [S], rfl⟩

theorem dep_iff (x y : Fin 3) : S.Dep x y ↔ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) := by
  fin_cases x <;> fin_cases y <;> simp [Setup.Dep, S]

/-- **Mixed policy**: entry `1` keeps.  `2` lies in the downstream closure of `0` but outside the
reach; with all entries re-deriving, it is reached. -/
theorem keep_stops_reach :
    (2 : Fin 3) ∈ Down S 0 ∧ ¬ Reach S (fun t => decide (t ≠ 1)) 0 2 ∧ Reach S (fun _ => true) 0 2 := by
  have hd : (2 : Fin 3) ∈ Down S 0 := Relation.ReflTransGen.head dep21 (Relation.ReflTransGen.single dep10)
  refine ⟨hd, ?_, ?_⟩
  · intro h
    cases h with
    | step hu hdep _ =>
      rw [dep_iff] at hdep
      rcases hdep with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h (by decide)
      · exact keep_not_reach S _ 0 1 (by decide) (by decide) hu
  · have : (2 : Fin 3) ∈ {d | Reach S (fun _ => true) 0 d} := by rw [reach_rederive_all]; exact hd
    exact this

end Chain

/-! ## (c) Alternative support stops withdrawal reach -/

/-- A10 `in_diff_iff`, restated: an entry survives withdrawing `W` iff some sub-environment avoiding
`W` derives it. -/
theorem in_diff_iff (S : Setup M E) (D W : Set E) (t : E) :
    In S (D \ W) t ↔ ∃ D' ⊆ D, Disjoint D' W ∧ In S D' t := by
  constructor
  · intro h; exact ⟨D \ W, fun u hu => hu.1, Set.disjoint_left.2 fun u hu hw => hu.2 hw, h⟩
  · rintro ⟨D', hD', hd, h⟩
    exact in_mono (fun u hu => (⟨hD' hu, Set.disjoint_left.1 hd hu⟩ : u ∈ D \ W)) h

/-- **Withdrawal reach lies in the downstream closure of what is withdrawn.** -/
theorem withdraw_reach_sub_down (S : Setup M E) (D W : Set E) {t : E} (h : In S D t)
    (hlost : ¬ In S (D \ W) t) : ∃ w ∈ W, t ∈ Down S w := by
  induction h with
  | @asserted t hm =>
    by_cases hw : t ∈ W
    · exact ⟨t, hw, Relation.ReflTransGen.refl⟩
    · exact absurd (In.asserted (show t ∈ D \ W from ⟨hm, hw⟩)) hlost
  | @derived t B hB _ ih =>
    by_cases hall : ∀ u ∈ B, In S (D \ W) u
    · exact absurd (In.derived hB hall) hlost
    · simp only [not_forall, exists_prop] at hall
      obtain ⟨u, hu, hnu⟩ := hall
      obtain ⟨w, hw, hdown⟩ := ih u hu hnu
      exact ⟨w, hw, down_up_closed S w (⟨B, hB, hu⟩ : S.Dep t u) hdown⟩

namespace Alt3

/-- A10 `Alt`: `2` is justified by `{0}` or by `{1}`. -/
def S : Setup Unit (Fin 3) := ⟨Set.univ, fun t => if t = 2 then {{0}, {1}} else ∅⟩

theorem in_two (D : Set (Fin 3)) : In S D 2 ↔ 2 ∈ D ∨ 0 ∈ D ∨ 1 ∈ D := by
  rw [in_iff_of_flat S ?_ D 2]
  · simp [S]
  · intro t B hB u _
    by_cases ht : t = 2
    · subst ht
      simp only [S, if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl <;> simp_all [S]
    · simp [S, ht] at hB

/-- **A10 `Alt.alternative_support`, restated.** -/
theorem alternative_support :
    In S ({0, 1} \ {0}) 2 ∧ In S ({0, 1} \ {1}) 2 ∧ ¬ In S ({0, 1} \ {0, 1}) 2 := by
  simp [in_two]

theorem down0 : Down S 0 = {0, 2} := by
  ext d
  simp only [Down, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, hr⟩
    · exact Or.inl h
    · obtain ⟨B, hB, hcB⟩ := hc
      by_cases hd : d = 2
      · exact Or.inr hd
      · simp [S, hd] at hB
  · rintro (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨{0}, by simp [S], rfl⟩

/-- **The criterion of `withdraw_fresh_eq_iff` can fail**: `2` is downstream of `0`, yet keeps standing
after the closure `{0, 2}` is withdrawn from the environment `{0, 1}`, through `1`. -/
theorem closure_survivor :
    (2 : Fin 3) ∈ Down S 0 ∧ In S ({0, 1} \ Down S 0) 2 := by
  rw [down0]; refine ⟨by simp, ?_⟩; rw [in_two]; simp

/-- Family-level witness: entries say "the value is `c`" (`Bool`), `1` says nothing.  Correcting `0`
from `true` to `false` with `2` re-derived to `false`: transitive re-derivation gives `{false}`; withdrawing
the closure from the environment and admitting fresh contents gives `∅`, because the old `2` survives
through `1`. -/
def SB : Setup Bool (Fin 3) := ⟨Set.univ, fun t => if t = 2 then {{0}, {1}} else ∅⟩
def lawB : Bool → Bool → Prop := fun c m => m = c
def s : St Bool (Fin 3) Bool :=
  ⟨fun t => if t = 2 then 0 else 1, fun t => if t = 1 then none else some true, fun _ => lawB⟩
def new : Fin 3 → Option Bool := fun t => if t = 1 then none else some false

theorem in_twoB (D : Set (Fin 3)) : In SB D 2 ↔ 2 ∈ D ∨ 0 ∈ D ∨ 1 ∈ D := by
  rw [in_iff_of_flat SB ?_ D 2]
  · simp [SB]
  · intro t B hB u _
    by_cases ht : t = 2
    · subst ht
      simp only [SB, if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl <;> simp_all [SB]
    · simp [SB, ht] at hB

theorem in_otherB (D : Set (Fin 3)) (t : Fin 3) (ht : t ≠ 2) : In SB D t ↔ t ∈ D := by
  rw [in_iff_of_flat SB ?_ D t]
  · simp [SB, ht]
  · intro t B hB u _
    by_cases ht : t = 2
    · subst ht
      simp only [SB, if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl <;> simp_all [SB]
    · simp [SB, ht] at hB

theorem downB : Down SB 0 = {0, 2} := by
  ext d
  simp only [Down, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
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

theorem fresh_differs :
    fam SB (tcorrect SB (fun _ => true) 0 new s) = {false} ∧
      famWith SB s new {t | In SB (env s \ Down SB 0) t} {d | d ∈ Down SB 0 ∧ In SB (env s) d} = ∅ := by
  constructor
  · rw [rederive_all_eq_fresh, downB, env_s]
    ext m
    rw [mem_famWith]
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
    rw [mem_famWith]
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro ⟨-, h1, h2⟩
    have a := h1 2 ((in_twoB _).2 (Or.inr (Or.inr (by simp))))
    have b := h2 0 ⟨Or.inl rfl, (in_otherB _ 0 (by decide)).2 (by simp)⟩ false (by simp [new])
    have a' := a true (by simp [s])
    simp [s, lawB] at a' b
    rw [a'] at b; exact Bool.noConfusion b

end Alt3

/-! ## Computed against stored dependents: the policy is the assignment -/

/-! `y` is an antecedent of `x` when `S.Dep x y`; the antecedent relation is `flip S.Dep`. -/

/-- A rule for `d` reads only `d`'s antecedents. -/
def Local (S : Setup M E) (rule : E → (E → Option C) → Option C) : Prop :=
  ∀ d (κ κ' : E → Option C), (∀ u, S.Dep d u → κ u = κ' u) → rule d κ = rule d κ'

/-- Contents `κ` are consistent with stored contents `σ`: a computed entry (`kind d = true`) carries its
rule applied to the current contents; a stored entry carries what was stored. -/
def Consistent (kind : E → Bool) (rule : E → (E → Option C) → Option C) (σ κ : E → Option C) : Prop :=
  ∀ d, κ d = if kind d = true then rule d κ else σ d

theorem consistent_unique (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) {σ κ κ' : E → Option C}
    (h : Consistent kind rule σ κ) (h' : Consistent kind rule σ κ') : κ = κ' := by
  funext d
  refine hwf.induction (C := fun d => κ d = κ' d) d fun d ih => ?_
  rw [h d, h' d]
  split_ifs
  · exact hloc d κ κ' fun u hu => ih u hu
  · rfl

noncomputable def evalF (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (σ : E → Option C) (d : E) (ih : ∀ y, flip S.Dep y d → Option C) : Option C :=
  if kind d = true then rule d (fun u => if h : S.Dep d u then ih u h else none) else σ d

noncomputable def eval (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (σ : E → Option C) : E → Option C :=
  hwf.fix (C := fun _ => Option C) (evalF S kind rule σ)

theorem eval_consistent (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (σ : E → Option C) :
    Consistent kind rule σ (eval S kind rule hwf σ) := by
  intro d
  show hwf.fix (C := fun _ => Option C) (evalF S kind rule σ) d = _
  rw [WellFounded.fix_eq]
  simp only [evalF]
  split_ifs with hk
  · apply hloc; intro u hu
    have hu' : S.Dep d u := hu
    simp only [dif_pos hu']; rfl
  · rfl

/-- **With computed and stored entries fixed, the contents are determined**: exactly one consistent
assignment, for any stored contents (so after any correction of a stored entry). -/
theorem determined (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (σ : E → Option C) :
    ∃! κ, Consistent kind rule σ κ :=
  ⟨eval S kind rule hwf σ, eval_consistent S kind rule hwf hloc σ,
    fun κ hκ => consistent_unique S kind rule hwf hloc hκ (eval_consistent S kind rule hwf hloc σ)⟩

/-- **Outside the computed reach nothing changes.**  Changing stored contents at `e` only, every entry
not reachable from `e` through computed entries keeps its content. -/
theorem consistent_outside_reach (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (e : E) {σ σ' κ κ' : E → Option C}
    (hσ : ∀ d, d ≠ e → σ' d = σ d) (h : Consistent kind rule σ κ) (h' : Consistent kind rule σ' κ')
    (d : E) (hd : ¬ Reach S kind e d) : κ' d = κ d := by
  revert hd
  refine hwf.induction (C := fun d => ¬ Reach S kind e d → κ' d = κ d) d fun d ih hd => ?_
  rw [h d, h' d]
  split_ifs with hk
  · exact hloc d κ' κ fun u hu => ih u hu fun hr => hd (Reach.step hr hu hk)
  · exact hσ d fun hde => hd (hde ▸ Reach.self)

/-- The content-level reach of a computed correction lies in the computed reach. -/
theorem changed_sub_computed_reach (S : Setup M E) (kind : E → Bool)
    (rule : E → (E → Option C) → Option C) (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (e : E)
    {σ σ' κ κ' : E → Option C} (hσ : ∀ d, d ≠ e → σ' d = σ d) (h : Consistent kind rule σ κ)
    (h' : Consistent kind rule σ' κ') : {d | κ' d ≠ κ d} ⊆ {d | Reach S kind e d} := by
  intro d hd
  by_contra hr
  exact hd (consistent_outside_reach S kind rule hwf hloc e hσ h h' d hr)

/-- **The policy is the computed/stored assignment**: a computed correction is the transitive correction
`tcorrect` with mode = `kind` and recomputed contents `κ'`. -/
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

/-- With every downstream entry computed, the computed reach is the whole downstream closure. -/
theorem reach_eq_down_of_computed (S : Setup M E) (kind : E → Bool) (e : E)
    (hall : ∀ d ∈ Down S e, d ≠ e → kind d = true) : {d | Reach S kind e d} = Down S e := by
  apply Set.Subset.antisymm (reach_sub_down S kind e)
  intro d hd
  have hd' : Relation.ReflTransGen S.Dep d e := hd
  induction hd' using Relation.ReflTransGen.head_induction_on with
  | refl => exact Reach.self
  | @head d c hdc hce ih =>
    by_cases hde : d = e
    · subst hde; exact Reach.self
    · exact Reach.step (ih hce) hdc (hall d (Relation.ReflTransGen.head hdc hce) hde)

theorem tcorrect_congr (S : Setup M E) (k k' : E → Bool) (e : E) (new : E → Option C) (s : St M E C)
    (hk : ∀ d, Reach S k e d ↔ Reach S k' e d) : tcorrect S k e new s = tcorrect S k' e new s := by
  simp only [tcorrect]
  congr 1
  funext d
  by_cases hr : Reach S k e d
  · rw [if_pos hr, if_pos ((hk d).1 hr)]
  · rw [if_neg hr, if_neg (fun h => hr ((hk d).2 h))]

/-- **All dependents computed: correction is determined and equals retract-the-closure-then-admit-fresh.** -/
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

namespace ChainComputed

open Chain

/-- `1` re-states `0`, `2` re-states `1` (copies, as computed rules). -/
def rule : Fin 3 → (Fin 3 → Option ℕ) → Option ℕ := fun d k => if d = 1 then k 0 else if d = 2 then k 1 else none

theorem wf : WellFounded (flip Chain.S.Dep) := by
  refine Subrelation.wf (r := (· < · : Fin 3 → Fin 3 → Prop)) ?_ wellFounded_lt
  intro y x hyx
  have : Chain.S.Dep x y := hyx
  rw [dep_iff] at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem loc : Local Chain.S rule := by
  intro d κ κ' h
  fin_cases d
  · rfl
  · exact h 0 dep10
  · exact h 1 dep21

def allC : Fin 3 → Bool := fun d => decide (d ≠ 0)

/-- **The bound is attained, and a stored entry stops it.**  Correcting the stored reading `0` from `7`
to `3`: with `1, 2` computed every entry changes; with `1` stored, `2` does not change. -/
theorem stored_stops :
    Consistent allC rule ![some 7, none, none] ![some 7, some 7, some 7] ∧
      Consistent allC rule ![some 3, none, none] ![some 3, some 3, some 3] ∧
      Consistent Cascade.Support.Alternatives.q rule ![some 7, some 7, none] ![some 7, some 7, some 7] ∧
      Consistent Cascade.Support.Alternatives.q rule ![some 3, some 7, none] ![some 3, some 7, some 7] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro d <;> fin_cases d <;> rfl

end ChainComputed

/-! ## Warrant needs a nonempty family (critic-4 point 3) -/

/-- The families of `EditTargets` target 5 are nonempty, so its warrants are not ex falso. -/
theorem valves_families_nonempty :
    (fam Valves.S (run Valves.S Valves.pol Valves.h0)).Nonempty ∧
      (fam Valves.S (run Valves.S Valves.pol Valves.hC)).Nonempty ∧
      (fam Valves.S (run Valves.S Valves.pol Valves.hW)).Nonempty :=
  ⟨⟨![true, true], by rw [Valves.fam_h0]; exact ⟨rfl, rfl⟩⟩,
    ⟨![false, true], by rw [Valves.fam_hC]; exact ⟨rfl, rfl⟩⟩,
    ⟨![false, true], by rw [Valves.fam_hW]; rfl⟩⟩

end B007.CorrectionReach
