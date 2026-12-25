import CascadeMemory.Answer.Scope.Converse.StateBudget
import Cascade.Cost
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases

/-!
# An answered supplied question left unanalysed at the default policy

Eighteen descriptions each denote bearer 0 or nothing, and the question is whether some description denotes nothing.
Without premises every ordering of the variables needs more than 100000 states just before its last reference variable
(`wide`), so that run is refused at the default policy (`refused`).  Two sets of hypothetical premises keep the full
search small.  Eighteen of them, each saying that one description denotes nothing, pin every reference as soon as it
is processed, and the answer is yes; if the search variables are only the answer, the existence of bearer 0 and the
references, constraints that fix the first seventeen references one by one at one value keep the search within 100000
states in every order (`states_of_fixed`).  A single contradiction leaves no state, and the reply is that no
interpretation is admissible; there the single removal is refused too.  In both cases the scope is `notAnalysed`, so
the hypothesis of `label_iff` that it is not is needed.
-/

set_option autoImplicit false

namespace Cascade.Frontier.Problem
variable {pb : Problem}

theorem run_done_states {pos lastPos : GV → ℕ} (hp : pb.PosOK pos lastPos) {b : ℕ} {F S ops mx}
    (h : pb.run pos lastPos (some b) = .done F S ops mx) {P rest : List GV} (hs : pb.vars = P ++ rest)
    (hP : P ≠ []) : ∃ F S, pb.Inv P F S ∧ S.length ≤ b := by
  suffices H : ∀ (rest Q F : List GV) pend S ops mx, pb.vars = Q ++ rest → pb.Inv Q F S →
      pb.PendOK pos Q.length pend → (Q ≠ [] → S.length ≤ b) →
      ∀ F' S' ops' mx', pb.loop lastPos (some b) Q.length pend rest F S ops mx = .done F' S' ops' mx' →
      ∀ P r, P ≠ [] → pb.vars = P ++ r → Q.length ≤ P.length → ∃ F S, pb.Inv P F S ∧ S.length ≤ b from
    H pb.vars [] [] _ _ 0 1 (by simp) inv_base (pb.pendOK_init pos) (by simp) F S ops mx h P rest hP hs
      (Nat.zero_le _)
  intro rest
  induction rest with
  | nil =>
    intro Q F pend S ops mx hv hI _ hb F' S' ops' mx' _ P r hP hs hl
    have : P = Q := by
      have := congrArg List.length (hs.symm.trans hv)
      exact (List.append_inj (hs.symm.trans hv) (by simp at this; omega)).1
    exact this ▸ ⟨F, S, hI, hb (this ▸ hP)⟩
  | cons v rest ih =>
    intro Q F pend S ops mx hv hI hpend hb F' S' ops' mx' h P r hP hs hl
    rcases hl.eq_or_lt with e | hlt
    · have : P = Q := (List.append_inj (hs.symm.trans hv) e.symm).1
      exact this ▸ ⟨F, S, hI, hb (this ▸ hP)⟩
    · have hlen : (Q ++ [v]).length = Q.length + 1 := by simp
      simp only [loop] at h
      split at h
      · cases h
      · rename_i hn
        rw [← hlen] at h
        exact ih (Q ++ [v]) _ _ _ _ _ (by simp [hv])
          (inv_step hp hv hI _ _ (hpend.dueG_spec hp hv)) (hlen ▸ hpend.later)
          (fun _ => not_lt.1 hn) _ _ _ _ h P r hP hs (by omega)

theorem run_done_of_bound {pos lastPos : GV → ℕ} (hp : pb.PosOK pos lastPos) {b : ℕ}
    (hb : ∀ P F S, P ⊆ pb.vars → pb.Inv P F S → S.Nodup → S.length ≤ b) :
    ∃ F S ops mx, pb.run pos lastPos (some b) = .done F S ops mx := by
  suffices H : ∀ (rest Q F : List GV) pend S ops mx, pb.vars = Q ++ rest → pb.Inv Q F S →
      pb.PendOK pos Q.length pend →
      ∃ F' S' ops' mx', pb.loop lastPos (some b) Q.length pend rest F S ops mx = .done F' S' ops' mx' from
    H pb.vars [] [] _ _ 0 1 (by simp) inv_base (pb.pendOK_init pos)
  intro rest
  induction rest with
  | nil => intros; exact ⟨_, _, _, _, rfl⟩
  | cons v rest ih =>
    intro Q F pend S ops mx hv hI hpend
    have hlen : (Q ++ [v]).length = Q.length + 1 := by simp
    have hv' : pb.vars = (Q ++ [v]) ++ rest := by simp [hv]
    have hI' := inv_step hp hv hI _ ((dueNow Q.length pend).length + 1) (hpend.dueG_spec hp hv)
    simp only [loop]
    rw [if_neg (not_lt.2 (hb _ _ _ (hv' ▸ List.subset_append_left _ _) hI' (uniq_nodup _))), ← hlen]
    exact ih _ _ _ _ _ _ hv' hI' (hlen ▸ hpend.later)

end Cascade.Frontier.Problem

namespace Cascade.Answer.Scope.Converse.Examples.DefaultBudget
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer Cascade.Frontier G

theorem nubFast_subset (l : List GV) : nubFast l ⊆ l := by
  have H : ∀ (l : List GV) (acc : Std.HashMap GV Unit × Array GV), ∀ u ∈ (l.foldl (fun acc u =>
      if acc.1.contains u then acc else (acc.1.insert u (), acc.2.push u)) acc).2.toList,
      u ∈ acc.2.toList ∨ u ∈ l := by
    intro l
    induction l with
    | nil => intro acc u hu; exact .inl hu
    | cons v l ih =>
      intro acc u hu
      rcases ih _ u hu with h | h
      · dsimp only at h
        split at h
        · exact .inl h
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact .inl h
          · exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h)
  intro u hu
  simpa using H l _ u hu

theorem chooseOrder_subset (I : InputA) (D : Decider) (q : Question) : chooseOrder I D q ⊆ allVars2 I D q := by
  have H : ∀ key, nubFast (orderedVarsBy I D key q) ⊆ allVars2 I D q := by
    intro key u hu
    have hu := nubFast_subset _ hu
    unfold orderedVarsBy at hu
    simp only [allVars2]
    split at hu
    · simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto
    · rename_i a rest e
      simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_mergeSort, List.mem_map] at hu ⊢
      rw [e]
      rcases hu with h | (h | ⟨_, ⟨c, hc, rfl⟩, h⟩) | h
      · exact .inl h
      · exact .inr (.inl (.inl ⟨a, List.mem_cons_self, h⟩))
      · exact .inr (.inl (.inl ⟨c, List.mem_cons_of_mem _ hc, h⟩))
      · exact .inr (.inr h)
  unfold chooseOrder
  dsimp only
  split <;> exact H _

theorem runPolar_run (I : InputA) (D : Decider) (q : Question) (b : ℕ) : ∃ vs pos lastPos st,
    vs ⊆ allVars2 I D q ∧ (problemWith2 I D q vs).PosOK pos lastPos ∧ (runPolar I D q (some b)).1 =
      (Reference.finishRun (some b) ((problemWith2 I D q vs).run pos lastPos (some b)) st).1 := by
  simp only [runPolar]
  split
  · rename_i h
    exact ⟨_, _, _, _, chooseOrder_subset I D q, posOK_of_fastOK h (allVars2_cover I D q), rfl⟩
  · exact ⟨_, _, _, _, fun _ hu => List.mem_dedup.1 hu, posOK_slow _ (List.nodup_dedup _) _ _ _
      (fun c hc u hu => List.mem_dedup.2 (allVars2_cover I D q c hc u hu)), rfl⟩

theorem runFamily_fixed {I : InputA} {T : AtomTable} {q : Question}
    (hv : validateSupplied ⟨I, .fixed T, q⟩ = none) (b k : ℕ) :
    runFamily I (.fixed T) (.polar q) (some b) k = some (runPolar I T.decider q (some b)).1 := by
  obtain ⟨h1, h2, h3⟩ := (validateSupplied_eq_none_iff _).1 hv
  have h2' : checkWF I T.decider.wholes = true := h2
  have h3' : checkQ I T.decider.wholes q = true := h3
  simp only [runFamily, (problems_isEmpty_iff _).2 h1, h2, h3, runAdmitted, run, runStats, h2', h3', ite_true]

/-- Eighteen descriptions of bearer 0 or nothing, with the constraints `cs`. -/
def I (cs : List Fml) : InputA := ⟨18, List.replicate 18 [none, some 0], [], [], cs, []⟩

/-- Does some description denote nothing? -/
def q : Question := ⟨.tt, .not (.allQ .tt (.denotes (.v 0)))⟩

def ask (cs : List Fml) : SuppliedAsk := ⟨I cs, .fixed ⟨0, []⟩, q⟩

/-- The search problem of `ask cs` over the ordering `vs`. -/
abbrev problem (cs : List Fml) (vs : List GV) : Problem :=
  problemWith2 (I cs) (AtomTable.decider ⟨0, []⟩) q vs

theorem reply_of_bound {cs : List Fml} (hv : validateSupplied (ask cs) = none)
    (hb : ∀ vs P F S, vs ⊆ allVars2 (I cs) (AtomTable.decider ⟨0, []⟩) q → P ⊆ vs →
      (problem cs vs).Inv P F S → S.Nodup → S.length ≤ 100000) :
    Setting.supplied.askWith Setting.supplied.default (ask cs) =
      .answered (semanticAnswerOver {(⟨0, []⟩ : AtomTable).toAtoms} (I cs) q) .evaluator := by
  obtain ⟨vs, pos, lastPos, st, hsub, hp, h⟩ := runPolar_run (I cs) (AtomTable.decider ⟨0, []⟩) q 100000
  obtain ⟨F, S, ops, mx, hr⟩ := Problem.run_done_of_bound hp fun P F S hP => hb vs P F S hsub hP
  rcases supplied_answered_or_budget Setting.supplied.default hv (Nat.zero_le _) with ⟨v, h'⟩ | h'
  · rw [h']; exact congrArg (Out.answered · _) (Setting.askWith_sound h')
  · change dispatch validateSupplied [suppliedRoute (some 100000) 16] (ask cs) = _ at h'
    simp only [dispatch, hv, tryRoutes, suppliedRoute, ite_true, suppliedExec] at h'
    rw [show runFamily (ask cs).input (ask cs).family (.polar (ask cs).q) (some 100000) 16 = _ from
      runFamily_fixed hv 100000 16, h, hr] at h'
    cases h'

theorem states_of_fixed {cs : List Fml} (hvars : ∀ u ∈ allVars2 (I cs) (AtomTable.decider ⟨0, []⟩) q,
      (match u with | .ans => true | .ex b => b == 0 | .ref _ => true | _ => false) = true) (k : ℕ)
    (hfix : ∀ d < 17, ∃ φ ∈ cs, (∀ u ∈ (compile (I cs) (AtomTable.decider ⟨0, []⟩) [] [] φ).vars, u = .ref d) ∧
      ∀ w : GV → ℕ, w (.ref d) ∈ (I cs).refDom d →
        (compile (I cs) (AtomTable.decider ⟨0, []⟩) [] [] φ).eval w = true → w (.ref d) = k)
    {vs P F S} (hvs : vs ⊆ allVars2 (I cs) (AtomTable.decider ⟨0, []⟩) q) (hP : P ⊆ vs)
    (hI : (problem cs vs).Inv P F S) (hS : S.Nodup) : S.length ≤ 100000 := by
  let g (x : ℕ × ℕ × ℕ) : GV → ℕ
    | .ans => x.1
    | .ex _ => x.2.1
    | .ref d => if d < 17 then k else if d = 17 then x.2.2 else 0
    | _ => 0
  let c (w : GV → ℕ) (u : GV) : ℕ := if u ∈ P then w u else 0
  have hsub : S.toFinset ⊆ (Finset.range 3 ×ˢ Finset.range 2 ×ˢ Finset.range 2).image fun x => F.map (g x) := by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := (hI.2.2 s).1 (List.mem_toFinset.1 hs)
    refine Finset.mem_image.2 ⟨(c w .ans, c w (.ex 0), c w (.ref 17)), ?_, List.map_congr_left fun u hu => ?_⟩
    · have h1 := hw.1 .ans
      have h2 := hw.1 (.ex 0)
      have h3 := hw.1 (.ref 17)
      rw [show (problem cs vs).dom (.ref 17) = [0, 1] from rfl] at h3
      simp only [problemWith2, gdom] at h1 h2
      simp only [Finset.mem_product, Finset.mem_range, c]
      refine ⟨?_, ?_, ?_⟩ <;> split <;> simp_all <;> omega
    · have hu := hI.1 u hu
      have := hvars u (hvs (hP hu))
      cases u with
      | ans => simp [g, c, hu]
      | ex b => obtain rfl : b = 0 := by simpa using this
                simp [g, c, hu]
      | ref d =>
        have hdom : w (.ref d) ∈ (I cs).refDom d := hw.1 _ hu
        simp only [g]
        split
        · rename_i hd
          obtain ⟨φ, hφ, hv, h⟩ := hfix d hd
          refine (h w hdom (hw.2 _ ?_ fun u hu' => hv u hu' ▸ hu)).symm
          simp only [problemWith2, constraintsG2, chainParts, bodyParts, q, constraintsG, List.mem_cons,
            List.mem_append]
          exact .inr (.inl (.inr (List.mem_map_of_mem hφ)))
        · split
          · rename_i h; subst h; simp [c, hu]
          · have hd : ¬ d < 18 := by omega
            simpa [InputA.refDom, InputA.candOf, I, hd, codeOpt, eq_comm] using hdom
      | _ => simp at this
  calc S.length = S.toFinset.card := (List.toFinset_card_of_nodup hS).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ ≤ 100000 := by simp

/-- One hypothesis for each description: it denotes nothing. -/
def pins : List Fml := (List.range 18).map fun d => .not (.denotes (.d d))

theorem reply_ff : Setting.supplied.askWith Setting.supplied.default (ask [.ff]) =
    .answered .noAdmissible .evaluator := by
  rw [reply_of_bound (by decide), (semanticAnswerOver_noAdmissible_iff _ _ _).2]
  · intro A _ W hW
    have := hW.cons .ff (by simp [I])
    simp [fsemA] at this
  · intro vs P F S _ _ hI _
    have : S = [] := List.eq_nil_iff_forall_not_mem.2 fun s hs => by
      obtain ⟨w, hw, -⟩ := (hI.2.2 s).1 hs
      have hm : G.ff ∈ (problem [.ff] vs).cs := by
        simp [problemWith2, constraintsG2, chainParts, bodyParts, q, constraintsG, I, compile]
      simpa [G.eval] using hw.2 _ hm (by simp [G.vars])
    simp [this]

theorem reply_pins : Setting.supplied.askWith Setting.supplied.default (ask pins) =
    .answered (.determined .yes) .evaluator := by
  rw [reply_of_bound (by decide)]
  · congr 1
    rw [semanticAnswerOver, Verdict.ofPoss_determined_iff]
    have hyes : ∀ A W, AdmissibleA A (I pins) W → answerOfA A (I pins) q W = .yes := by
      intro A W hW
      have h0 := hW.cons (.not (.denotes (.d 0))) (by simp [I, pins])
      simp only [fsemA, Tm.eval] at h0
      simp only [answerOfA, q, fsemA, Tm.eval, ite_true]
      rw [if_pos]
      intro h
      exact h0 (h 0 (by simp [I]) trivial)
    intro b
    rw [possSemOver_has]
    constructor
    · rintro ⟨A, -, W, hW, rfl⟩; exact hyes A W hW
    · rintro rfl
      have hW : AdmissibleA (⟨0, []⟩ : AtomTable).toAtoms (I pins)
          ⟨fun _ => none, fun _ => false, fun _ _ => false⟩ := by
        refine ⟨fun d => ?_, by simp, ?_, by simp [I]⟩
        · by_cases hd : d < 18
          · interval_cases d <;> decide
          · simp [InputA.candOf, I, hd]
        · simp [I, pins, fsemA]
      exact ⟨_, rfl, _, hW, hyes _ _ hW⟩
  · refine fun _ _ _ _ => states_of_fixed ?_ 0 fun d hd => ⟨.not (.denotes (.d d)), ?_, ?_, fun w hw h => ?_⟩
    · simp only [allVars2, constraintsG2, chainParts, bodyParts, q, constraintsG, I, pins, List.range,
        List.range.loop, List.map_cons, List.map_nil, compile]
      set_option maxRecDepth 4000 in decide
    · exact List.mem_map_of_mem (List.mem_range.2 (hd.trans (by decide)))
    · intro u hu
      rw [compile, compile] at hu
      exact vars_mkIn _ _ _ u (vars_mkNot _ _ (vars_mkNot _ _ hu))
    · rw [compile, compile, eval_mkNot, eval_mkNot, Bool.not_not] at h
      exact List.mem_singleton.1 ((eval_mkIn w _ _ _ hw).1 h)

theorem exists_last {α : Type} {A : List α} (hA : A ≠ []) : ∀ {l : List α}, A ⊆ l →
    ∃ P v rest, l = P ++ v :: rest ∧ v ∈ A ∧ ∀ u ∈ A, u ∈ P ∨ u = v := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun h => absurd (List.subset_nil.1 h) hA
  | append_singleton l x ih =>
    intro h
    by_cases hx : A ⊆ l
    · obtain ⟨P, v, r, rfl, hv⟩ := ih hx
      exact ⟨P, v, r ++ [x], by simp, hv⟩
    · obtain ⟨u, hu, hul⟩ := (by simpa [List.subset_def] using hx : ∃ u ∈ A, u ∉ l)
      have hux : u = x := by simpa [hul] using h hu
      exact ⟨l, x, [], rfl, hux ▸ hu, fun u hu => by simpa using h hu⟩

/-- The situation in which exactly the descriptions in `s` denote bearer 0. -/
def w (s : Finset ℕ) : GV → ℕ
  | .ref d => if d ∈ s then 1 else 0
  | .ex _ => 1
  | _ => 0

theorem wide {vs pos lastPos F S ops mx} (hp : (problem [] vs).PosOK pos lastPos) :
    (problem [] vs).run pos lastPos (some 100000) ≠ .done F S ops mx := by
  intro h
  have hcs : ∃ c, (∀ d < 18, GV.ref d ∈ c.vars) ∧
      (problem [] vs).cs = c :: existList (I []) := by
    refine ⟨_, ?_, by simp [problemWith2, constraintsG2, chainParts, bodyParts, q, constraintsG, I]; rfl⟩
    simp only [compile]; decide
  obtain ⟨c, hc, hcs⟩ := hcs
  have hcm : c ∈ (problem [] vs).cs := hcs ▸ List.mem_cons_self
  obtain ⟨P, v, rest, hs, hv, hP⟩ := exists_last (A := (List.range 18).map GV.ref) (by decide)
    (fun u hu => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
      exact hp.cover c hcm _ (hc d (List.mem_range.1 hd)))
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
  have hvP : GV.ref j ∉ P := fun hm => by
    have := hp.nodup; rw [hs] at this
    exact (List.nodup_append.1 this).2.2 _ hm _ List.mem_cons_self rfl
  have hin : ∀ d < 18, d ≠ j → GV.ref d ∈ P := fun d hd hne =>
    (hP _ (List.mem_map_of_mem (List.mem_range.2 hd))).resolve_right (by simpa using hne)
  have hne : P ≠ [] := by
    rintro rfl
    rcases eq_or_ne j 0 with rfl | h0
    · simpa using hin 1 (by decide) (by decide)
    · simpa using hin 0 (by decide) h0.symm
  obtain ⟨F, S, ⟨-, hF, hS⟩, hle⟩ := Problem.run_done_states hp h hs hne
  have hgood : ∀ s ∈ ((Finset.range 18).erase j).powerset, F.map (w s) ∈ S.toFinset := by
    intro s hsub
    have hsub := Finset.mem_powerset.1 hsub
    refine List.mem_toFinset.2 ((hS _).2 ⟨w s, ⟨fun u _ => ?_, fun c' hc' hall => ?_⟩, rfl⟩)
    · cases u with
      | ref d =>
        by_cases hd : d < 18
        · have : (I []).refDom d = [0, 1] := by interval_cases d <;> rfl
          change _ ∈ (I []).refDom d
          rw [this]; simp only [w]; split <;> simp
        · have : d ∉ s := fun hm => hd (Finset.mem_range.1 (Finset.mem_of_mem_erase (hsub hm)))
          change _ ∈ (I []).refDom d
          simp [InputA.refDom, InputA.candOf, I, hd, w, this, codeOpt]
      | _ => simp [problemWith2, gdom, w]
    · rw [hcs] at hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact absurd (hall _ (hc j (List.mem_range.1 hj))) hvP
      · simp only [existList, List.mem_flatMap, List.mem_map] at hc'
        obtain ⟨d, -, b, -, rfl⟩ := hc'
        simp [existG, G.eval, w]
  have hinj : Set.InjOn (fun s => F.map (w s)) ↑((Finset.range 18).erase j).powerset := by
    intro s hs t ht he
    have key : ∀ d ∈ (Finset.range 18).erase j, (d ∈ s ↔ d ∈ t) := by
      intro d hd
      obtain ⟨hdj, hd⟩ := Finset.mem_erase.1 hd
      have := List.map_inj_left.1 he (.ref d)
        (hF _ ⟨hin d (Finset.mem_range.1 hd) hdj, .inr ⟨c, hcm, hc d (Finset.mem_range.1 hd), _,
          hc j (List.mem_range.1 hj), hvP⟩⟩)
      simp only [w] at this; split at this <;> split at this <;> simp_all
    ext d
    exact ⟨fun h => (key d (Finset.mem_powerset.1 hs h)).1 h,
      fun h => (key d (Finset.mem_powerset.1 ht h)).2 h⟩
  have := (Finset.card_le_card_of_injOn _ hgood hinj).trans ((List.toFinset_card_le S).trans hle)
  rw [Finset.card_powerset, Finset.card_erase_of_mem (by simpa using hj)] at this
  simp at this

/-- The refusal at the default state budget. -/
def why : Refusal SuppliedRoute := .allDeclined [(.evaluator, .resource "frontier states" 100000)]

theorem refused : Setting.supplied.askWith Setting.supplied.default (ask []) =
    .refused why := by
  have hv : validateSupplied (ask []) = none := by decide
  refine (supplied_answered_or_budget _ hv (Nat.zero_le _)).resolve_left ?_
  rintro ⟨v, h⟩
  obtain ⟨rt, hm, -, -, he⟩ := Setting.askWith_inherits h
  obtain rfl := List.mem_singleton.1 hm
  obtain ⟨vs, pos, lastPos, st, -, hp, hr⟩ := runPolar_run (I []) (AtomTable.decider ⟨0, []⟩) q 100000
  change suppliedExec (some 100000) 16 (ask []) = _ at he
  unfold suppliedExec at he
  rw [show runFamily (ask []).input (ask []).family (.polar (ask []).q) (some 100000) 16 = _ from
    runFamily_fixed hv 100000 16, hr] at he
  cases hd : (problem [] vs).run pos lastPos (some 100000) with
  | done F S ops mx => exact wide hp hd
  | exhausted i ops => rw [hd] at he; cases he

theorem answered_notAnalysed : askSuppliedScoped (ask [.ff]) [.hypothetical] =
    ⟨.answered .noAdmissible .evaluator, .notAnalysed why, [(0, .notRun why)]⟩ := by
  have h1 : suppliedCatalogue.keep (ask [.ff]) (warrantedSet [.hypothetical]) = ask [] := rfl
  have h2 : suppliedCatalogue.keep (ask [.ff]) (allBut 0) = ask [] := rfl
  unfold askSuppliedScoped Setting.askScoped
  rw [reply_ff]
  simp only [ScopeReport.mk.injEq, true_and]
  constructor
  · unfold Setting.scopeOf; rw [h1, refused]; rfl
  · change [(0, Setting.ablate suppliedCatalogue Setting.supplied.default (ask [.ff]) .noAdmissible 0)] = _
    unfold Setting.ablate; rw [h2, refused]

theorem determined_notAnalysed :
    (askSuppliedScoped (ask pins) (List.replicate 18 .hypothetical)).reply =
        .answered (.determined .yes) .evaluator ∧
      (askSuppliedScoped (ask pins) (List.replicate 18 .hypothetical)).scope = .notAnalysed why := by
  have h1 : suppliedCatalogue.keep (ask pins) (warrantedSet (List.replicate 18 .hypothetical)) = ask [] := rfl
  have h : Setting.scopeOf suppliedCatalogue Setting.supplied.default (ask pins)
      (List.replicate 18 .hypothetical) (.determined .yes) = .notAnalysed why := by
    unfold Setting.scopeOf; rw [h1, refused]; rfl
  unfold askSuppliedScoped Setting.askScoped
  rw [reply_pins]
  exact ⟨rfl, h⟩

end Cascade.Answer.Scope.Converse.Examples.DefaultBudget
