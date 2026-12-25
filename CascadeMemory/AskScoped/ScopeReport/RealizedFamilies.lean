import Cascade.AskScoped
import CascadeMemory.Answer.Scope.Converse.Examples.DefaultBudget
import Mathlib.Order.UpperLower.Basic

/-!
# Which families of sufficient premises questions realize

For a question with `n` premises, consider the sets of premises that already determine `yes`.  Over listed tables
and over listed suppliers every upward-closed family with the whole catalogue as a member occurs, with one atomic
sentence as each premise (`relational_verdict`, `supplied_verdict`).  For suppliers each search has three
variables, so the state budget of the default policy always suffices (`supplied_reply`).  A scope report is a
function of finitely many replies (`askScoped_congr`), so in both settings these questions have the same report
whenever their families agree on the premise sets the report runs (`relational_report`, `supplied_report`).
-/

set_option autoImplicit false

namespace Cascade.AskScoped.ScopeReport.RealizedFamilies
open Cascade Cascade.Answer Cascade.Reference

theorem askScoped_congr {S : Setting} [DecidableEq S.A] (C : Catalogue S) (p : S.Policy) {a b : S.Q}
    (tags : List Status) (hs : C.size a = C.size b) (h : S.askWith p a = S.askWith p b)
    (hr : ∀ K, K = warrantedSet tags ∨ K = unaddedSet tags ∨
        (∃ i < C.size a, (statusAt tags i).warranted = false ∧ K = allBut i) →
      S.askWith p (C.keep a K) = S.askWith p (C.keep b K)) :
    Setting.askScoped C p a tags = Setting.askScoped C p b tags := by
  have hab : ∀ v, Setting.ablations C p a tags v = Setting.ablations C p b tags v := fun v => by
    unfold Setting.ablations
    rw [← hs]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hi
    simp only [Setting.ablate, hr _ (.inr (.inr ⟨i, hi.1, hi.2, rfl⟩))]
  simp only [Setting.askScoped, Setting.scopeOf, h, hs, hr _ (.inl rfl), hr _ (.inr (.inl rfl)), hab]

/-- The numbers below `n` that `K` keeps. -/
def kept (n : ℕ) (K : ℕ → Bool) : Finset ℕ := (Finset.range n).filter (K · = true)

open Classical in
/-- `yes` where the family `V` has the kept premises, and otherwise open between `yes` and `no`. -/
noncomputable def verdictAt (V : Set (Finset ℕ)) (S : Finset ℕ) : Verdict :=
  if S ∈ V then .determined .yes else .underdetermined ⟨true, true, false⟩

theorem ofPoss_eq_verdictAt {n : ℕ} {V : Set (Finset ℕ)} (hV : IsUpperSet V) (hn : Finset.range n ∈ V)
    (K : ℕ → Bool) {p : Poss} (h : ∀ a, p.has a = true ↔
      ∃ S ⊆ Finset.range n, (∀ i < n, K i = true → i ∈ S) ∧ (a = .yes ∧ S ∈ V ∨ a = .no ∧ S ∉ V)) :
    Verdict.ofPoss p = verdictAt V (kept n K) := by
  have hk : ∀ S, (∀ i < n, K i = true → i ∈ S) ↔ kept n K ⊆ S := fun S => by simp [kept, Finset.subset_iff]
  simp only [hk] at h
  have hy : p.yes = true := (h .yes).2 ⟨_, subset_rfl, Finset.filter_subset _ _, .inl ⟨rfl, hn⟩⟩
  have hi : p.inap = false := by simpa [Poss.has] using (h .inapplicable).not
  have hno : p.no = true ↔ kept n K ∉ V := (h .no).trans
    ⟨fun ⟨S, _, hS, h⟩ hK => by simp [hV hS hK] at h,
      fun hK => ⟨_, Finset.filter_subset _ _, subset_rfl, .inr ⟨rfl, hK⟩⟩⟩
  obtain ⟨y, m, i⟩ := p
  by_cases hK : kept n K ∈ V <;> cases m <;> simp_all [verdictAt, Verdict.ofPoss]

theorem report_congr {S : Setting} [DecidableEq S.A] (C : Catalogue S) (p : S.Policy) {a b : S.Q} {n : ℕ}
    {V V' : Set (Finset ℕ)} {g : Verdict → S.A} {r : S.Id} (ha : C.size a = n) (hb : C.size b = n)
    (hn : Finset.range n ∈ V) (hn' : Finset.range n ∈ V') (tags : List Status)
    (hva : ∀ K, S.askWith p (C.keep a K) = .answered (g (verdictAt V (kept n K))) r)
    (hvb : ∀ K, S.askWith p (C.keep b K) = .answered (g (verdictAt V' (kept n K))) r)
    (h : ∀ K, K = warrantedSet tags ∨ K = unaddedSet tags ∨
        (∃ i < n, (statusAt tags i).warranted = false ∧ K = allBut i) → (kept n K ∈ V ↔ kept n K ∈ V')) :
    Setting.askScoped C p a tags = Setting.askScoped C p b tags := by
  have key : ∀ K, (kept n K ∈ V ↔ kept n K ∈ V') → S.askWith p (C.keep a K) = S.askWith p (C.keep b K) :=
    fun K hK => by rw [hva, hvb]; congr 2; unfold verdictAt; congr 1; exact propext hK
  refine askScoped_congr C p tags (ha.trans hb.symm) ?_ fun K hK => key K (h K (ha ▸ hK))
  rw [← C.keep_all a, ← C.keep_all b]
  exact key _ (by simp [kept, hn, hn'])

section Relational
open Cascade.Language

open Classical in
/-- One nullary symbol for each premise, true when `S` has it, and the symbol `n` for `S ∈ V`. -/
noncomputable def table (n : ℕ) (V : Set (Finset ℕ)) (S : Finset ℕ) : Table (codedSig fun _ => []) :=
  ⟨fun _ => [], fun _ => none, fun r : ℕ => if r = n ∧ S ∈ V ∨ r ≠ n ∧ r ∈ S then [[]] else []⟩

/-- All sets of premises as tables, the `n` symbols as premises, and the symbol `n` as the question. -/
noncomputable def relational (n : ℕ) (V : Set (Finset ℕ)) : RelationalAsk :=
  ⟨fun _ => [], fun _ => none,
    .listed ⟨(Finset.range n).powerset.toList.map (table n V), (List.range n).map fun i : ℕ => .rel i []⟩,
    ⟨.tt, .rel n []⟩⟩

theorem relational_verdict {n : ℕ} {V : Set (Finset ℕ)} (hV : IsUpperSet V) (hn : Finset.range n ∈ V)
    (K : ℕ → Bool) : Setting.relational.askWith .default ((relational n V).keepPremises K) =
      .answered (verdictAt V (kept n K)) .listed := by
  have hok : validateRelational ((relational n V).keepPremises K) = none := by
    refine if_pos ?_
    simp only [relationalOK, relational, RelationalAsk.keepPremises, RelationalFamily.keepConstraints,
      RelationalFamily.constraints, Bool.and_eq_true, List.all_eq_true, mem_keepFrom]
    refine ⟨rfl, ?_⟩
    rintro _ ⟨i, hi, -, rfl⟩
    rw [List.getElem_map]; rfl
  have hv : (Listed.verdict ⟨(Finset.range n).powerset.toList.map (table n V),
      keepFrom K 0 ((List.range n).map fun i : ℕ => .rel i [])⟩ (relational n V).q) =
        verdictAt V (kept n K) := by
    refine ofPoss_eq_verdictAt hV hn K fun a => (possOf_has _ _ _ a).trans ?_
    have hT : ∀ (S : Finset ℕ) (r : ℕ), sat (table n V S).toInterp Assign.empty (.rel r []) ↔
        r = n ∧ S ∈ V ∨ r ≠ n ∧ r ∈ S := fun S r => by simp [sat, Term.evalList, table, Table.toInterp]
    have htt : ∀ S, sat (table n V S).toInterp Assign.empty .tt := fun _ => trivial
    simp only [Question.field, Field.mem_iff, familyOf, relational, List.mem_map, Finset.mem_toList,
      Finset.mem_powerset, mem_keepFrom]
    constructor
    · rintro ⟨_, ⟨_, ⟨S, hS, rfl⟩, hc, rfl⟩, rfl⟩
      refine ⟨S, hS, fun i hi hK => ?_, ?_⟩
      · have := hc (.rel i []) ⟨i, by simpa using hi, by simpa using hK, by simp⟩
        simpa [hT, hi.ne] using this
      · by_cases hV : S ∈ V <;> simp [Question.answer, hT, htt, hV]
    · rintro ⟨S, hS, hk, ha⟩
      refine ⟨_, ⟨_, ⟨S, hS, rfl⟩, ?_, rfl⟩, ?_⟩
      · rintro _ ⟨i, hi, hK, rfl⟩
        have hi' : i < n := by simpa using hi
        simpa [hT, hi'.ne] using hk i hi' (by simpa using hK)
      · rcases ha with ⟨rfl, hV⟩ | ⟨rfl, hV⟩ <;> simp [Question.answer, hT, htt, hV]
  simp only [Setting.askWith, dispatch, hok]
  exact congrArg (Out.answered · _) hv

theorem relational_report {n : ℕ} {V V' : Set (Finset ℕ)} (hV : IsUpperSet V) (hV' : IsUpperSet V')
    (hn : Finset.range n ∈ V) (hn' : Finset.range n ∈ V') (tags : List Status)
    (h : ∀ K, K = warrantedSet tags ∨ K = unaddedSet tags ∨
        (∃ i < n, (statusAt tags i).warranted = false ∧ K = allBut i) → (kept n K ∈ V ↔ kept n K ∈ V')) :
    askRelationalScoped (relational n V) tags = askRelationalScoped (relational n V') tags :=
  have hs : ∀ V, relationalCatalogue.size (relational n V) = n := fun V => by
    simp [relationalCatalogue, relational, RelationalFamily.constraints]
  report_congr (g := fun v => v) relationalCatalogue _ (hs V) (hs V') hn hn' tags (relational_verdict hV hn)
    (relational_verdict hV' hn') h

end Relational
open Classical in
/-- The premises are "description `0` is a constituent of the whole `i`", for `i < n`; the question is the same for
the whole `n`; there is one supplier for each set `S` of premises, and it answers `yes` when `S ∈ V`. -/
noncomputable def supplied (n : ℕ) (V : Set (Finset ℕ)) : SuppliedAsk :=
  ⟨⟨1, [[some 0]], [], [], (List.range n).map fun i => .constituent i (.d 0), []⟩,
    .listed (n + 1) ((Finset.range n).powerset.toList.map fun S => ⟨n + 1,
      ((List.range (n + 1)).filter fun r => r = n ∧ S ∈ V ∨ r ≠ n ∧ r ∈ S).map fun r => (.constituent r, 0)⟩),
    ⟨.tt, .constituent n (.d 0)⟩⟩

theorem supplied_verdict {n : ℕ} {V : Set (Finset ℕ)} (hV : IsUpperSet V) (hn : Finset.range n ∈ V)
    (K : ℕ → Bool) : SuppliedCorrect ((supplied n V).keepPremises K) (verdictAt V (kept n K)) := by
  refine (ofPoss_eq_verdictAt hV hn K fun a => (possSemOver_has _ _ _ a).trans ?_).symm
  simp only [PossibleAnsOver, supplied, SuppliedAsk.keepPremises, keepInputPremises, SupplierFamily.denote,
    Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Finset.mem_powerset]
  constructor
  · rintro ⟨_, ⟨_, ⟨S, hS, rfl⟩, rfl⟩, W, hW, rfl⟩
    have h0 : W.ref 0 = some 0 := by simpa [InputA.candOf] using hW.dom 0
    refine ⟨S, hS, fun i hi hK => ?_, ?_⟩
    · have := hW.cons (.constituent i (.d 0)) ((mem_keepFrom _ _).2 ⟨i, by simpa using hi, by simpa using hK, by simp⟩)
      simpa [fsemA, Tm.eval, h0, AtomTable.toAtoms, Atoms.ofHolds, hi.ne, Nat.lt_succ_of_lt hi] using this
    · by_cases hV : S ∈ V <;> simp [answerOfA, fsemA, Tm.eval, h0, AtomTable.toAtoms, Atoms.ofHolds, hV]
  · rintro ⟨S, hS, hk, ha⟩
    refine ⟨_, ⟨_, ⟨S, hS, rfl⟩, rfl⟩, ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => true⟩,
      ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => ?_, fun r hr => ?_⟩, ?_⟩
    · by_cases hd : d = 0 <;> simp [InputA.candOf, hd]
    · obtain ⟨i, hi, hK, rfl⟩ := (mem_keepFrom _ _).1 hc
      have hi' : i < n := by simpa using hi
      simpa [fsemA, Tm.eval, AtomTable.toAtoms, Atoms.ofHolds, hi'.ne, hi'.le, Nat.lt_succ_of_lt hi'] using
        hk i hi' (by simpa using hK)
    · simp [keepFrom] at hr
    · rcases ha with ⟨rfl, hV⟩ | ⟨rfl, hV⟩ <;>
        simp [answerOfA, fsemA, Tm.eval, AtomTable.toAtoms, Atoms.ofHolds, hV]

theorem supplied_valid (n : ℕ) (V : Set (Finset ℕ)) : validateSupplied (supplied n V) = none := by
  refine (validateSupplied_eq_none_iff _).2 ⟨fun T hT => ?_, ?_, ?_⟩
  · obtain ⟨S, -, rfl⟩ := List.mem_map.1 hT
    refine ⟨rfl, fun e he => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
    exact List.mem_range.1 (List.mem_filter.1 hr).1
  · simp only [supplied, Supplied.checkWF, SupplierFamily.wholes, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨rfl, by simp⟩, fun c hc => ?_⟩, by simp⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    simp [Supplied.fmlOK, Supplied.tmOK, Nat.lt_succ_of_lt (List.mem_range.1 hi)]
  · simp [supplied, Supplied.checkQ, SupplierFamily.wholes, Supplied.fmlOK, Supplied.tmOK]

open Supplied Frontier Answer.Scope.Converse.Examples.DefaultBudget in
theorem run_ne_exhausted {n : ℕ} {V : Set (Finset ℕ)} (K : ℕ → Bool) (D : Decider) (k i : ℕ) :
    Supplied.run ((supplied n V).keepPremises K).input D (.polar (supplied n V).q) (some 100000) ≠
      .exhausted k i := by
  set I := ((supplied n V).keepPremises K).input with hI
  set q := (supplied n V).q with hq
  obtain ⟨vs, pos, lastPos, st, hsub, hp, h⟩ := runPolar_run I D q 100000
  have hc : ∀ i u, u ∈ (G.vars (Supplied.compile I D I.laws [] (.constituent i (.d 0)))) → u = .ref 0 := by
    intro i u hu
    rw [Supplied.compile] at hu
    exact G.vars_mkIn _ _ _ u hu
  have hvars : ∀ u ∈ allVars2 I D q, u = .ans ∨ u = .ref 0 ∨ u = .ex 0 := by
    have hG : ∀ u ∈ (constraintsG I D q).flatMap G.vars, u = .ans ∨ u = .ref 0 ∨ u = .ex 0 := by
      intro u hu
      obtain ⟨c, hcm, hu⟩ := List.mem_flatMap.1 hu
      simp only [constraintsG, List.mem_cons, List.mem_append, List.mem_map] at hcm
      rcases hcm with rfl | (hcm | ⟨φ, hφ, rfl⟩) | ⟨r, hr, -⟩
      · have ht : ∀ u, u ∉ G.vars (Supplied.compile I D I.laws [] q.presup) := fun u h => by
          change u ∈ G.vars (Supplied.compile I D I.laws [] .tt) at h
          rw [Supplied.compile] at h; cases h
        have hb := hc n
        simp only [ansG, G.vars, List.mem_append, List.mem_singleton] at hu
        rcases hu with ((h | h) | (h | h) | (h | h))
        · exact .inl h
        · exact .inr (.inl ((G.vars_mkAnd _ _ u h).elim (absurd · (ht u)) (hb u)))
        · exact .inl h
        · exact .inr (.inl ((G.vars_mkAnd _ _ u h).elim (absurd · (ht u)) fun h => hb u (G.vars_mkNot _ _ h)))
        · exact .inl h
        · exact absurd (G.vars_mkNot _ _ h) (ht u)
      · obtain ⟨d, hd, hcm⟩ := List.mem_flatMap.1 hcm
        obtain rfl : d = 0 := Nat.lt_one_iff.1 (List.mem_range.1 hd)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hcm
        obtain rfl : b = 0 := List.mem_singleton.1 hb
        rcases G.vars_mkOr _ _ u hu with h | h
        · exact .inr (.inl (G.vars_mkIn _ _ _ u (G.vars_mkNot _ _ h)))
        · exact .inr (.inr (List.mem_singleton.1 h))
      · obtain ⟨i, _, -, rfl⟩ := (mem_keepFrom _ _).1 hφ
        rw [show (supplied n V).input.constraints[i] = _ from List.getElem_map _] at hu
        exact .inr (.inl (hc _ u hu))
      · simp [hI, supplied, SuppliedAsk.keepPremises, keepInputPremises, keepFrom] at hr
    intro u hu
    simp only [allVars2, List.mem_cons, List.mem_append] at hu
    rcases hu with h | (h | h) | h
    · exact .inl h
    · exact hG u h
    · exact hG u h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      obtain rfl : d = 0 := Nat.lt_one_iff.1 (List.mem_range.1 hd)
      exact .inr (.inl rfl)
  obtain ⟨F, S, ops, mx, hr⟩ := Problem.run_done_of_bound hp (b := 100000) fun P F S hP hInv hS => by
    let g (x : ℕ × ℕ × ℕ) : GV → ℕ
      | .ans => x.1
      | .ref _ => x.2.1
      | _ => x.2.2
    have hdom : ∀ u, ∀ x ∈ gdom I u, x < 3 := by
      intro u x hx
      cases u with
      | ref d =>
        by_cases hd : d = 0 <;>
          simp_all [gdom, InputA.refDom, InputA.candOf, supplied, SuppliedAsk.keepPremises, keepInputPremises, codeOpt]
      | _ => simp [gdom] at hx; omega
    have hsubS : S.toFinset ⊆ (Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3).image fun x => F.map (g x) := by
      intro s hs
      obtain ⟨w, hw, rfl⟩ := (hInv.2.2 s).1 (List.mem_toFinset.1 hs)
      have hb : ∀ u, (if u ∈ P then w u else 0) < 3 := fun u => by
        split
        · exact hdom u _ (hw.1 u ‹_›)
        · omega
      refine Finset.mem_image.2 ⟨(_, _, _), by simpa using ⟨hb .ans, hb (.ref 0), hb (.ex 0)⟩, ?_⟩
      refine List.map_congr_left fun u hu => ?_
      have hu := hInv.1 u hu
      rcases hvars u (hsub (hP hu)) with rfl | rfl | rfl <;> simp [g, hu]
    calc S.length = S.toFinset.card := (List.toFinset_card_of_nodup hS).symm
      _ ≤ _ := Finset.card_le_card hsubS
      _ ≤ _ := Finset.card_image_le
      _ ≤ 100000 := by simp
  simp only [Supplied.run, Supplied.runStats]
  split
  · split
    · rw [h, hr]; simp [Reference.finishRun]
    · simp
  · simp

open Supplied in
theorem supplied_reply {n : ℕ} {V : Set (Finset ℕ)} (hV : IsUpperSet V) (hn : Finset.range n ∈ V)
    (K : ℕ → Bool) : Setting.supplied.askWith .default ((supplied n V).keepPremises K) =
      .answered (verdictAt V (kept n K)) .evaluator := by
  have hv := Answer.Scope.Converse.validateSupplied_keep K (supplied_valid n V)
  obtain ⟨h1, h2, h3⟩ := (validateSupplied_eq_none_iff _).1 hv
  have key : ∃ v, Setting.supplied.askWith .default ((supplied n V).keepPremises K) = .answered v .evaluator := by
    refine (Answer.Scope.Converse.supplied_answered_or_budget _ hv (Nat.zero_le _)).resolve_right fun h => ?_
    have hex : ∀ Ts k i, possMembers ((supplied n V).keepPremises K).input (supplied n V).q (some 100000) Ts ≠
        .error (.exhausted k i) := by
      intro Ts k i h
      induction Ts with
      | nil => cases h
      | cons T Ts ih =>
        simp only [possMembers] at h
        split at h
        · cases hr : possMembers ((supplied n V).keepPremises K).input (supplied n V).q (some 100000) Ts with
          | ok p => rw [hr] at h; cases h
          | error e =>
            rw [hr] at h
            obtain rfl : e = _ := by simpa [Except.map] using h
            exact ih hr
        · injection h with h; exact run_ne_exhausted K _ k i h
    rcases runFamily_cases ((supplied n V).keepPremises K).input (supplied n V).family (supplied n V).q
      (some 100000) 16 h1 h2 h3 with e | ⟨k, i, e⟩ | ⟨-, W, hW, -⟩
    · change dispatch validateSupplied [suppliedRoute (some 100000) 16] _ = _ at h
      simp only [dispatch, hv, tryRoutes, suppliedRoute, ite_true, suppliedExec] at h
      erw [e] at h
      cases h
    · simp only [runFamily] at e
      split at e
      · split at e
        · split at e
          · have e : joinMembers _ _ _ _ = _ := Option.some.inj e
            unfold joinMembers at e
            split at e
            · cases e
            · rename_i o ho; subst e; exact hex _ k i ho
          · simp at e
        · simp at e
      · simp at e
    · cases hW
  obtain ⟨v, h⟩ := key
  rw [h, suppliedCorrect_functional _ _ _ (Setting.askWith_sound h) (supplied_verdict hV hn K)]

theorem supplied_report {n : ℕ} {V V' : Set (Finset ℕ)} (hV : IsUpperSet V) (hV' : IsUpperSet V')
    (hn : Finset.range n ∈ V) (hn' : Finset.range n ∈ V') (tags : List Status)
    (h : ∀ K, K = warrantedSet tags ∨ K = unaddedSet tags ∨
        (∃ i < n, (statusAt tags i).warranted = false ∧ K = allBut i) → (kept n K ∈ V ↔ kept n K ∈ V')) :
    askSuppliedScoped (supplied n V) tags = askSuppliedScoped (supplied n V') tags :=
  have hs : ∀ V, suppliedCatalogue.size (supplied n V) = n := fun V => by simp [suppliedCatalogue, supplied]
  report_congr (g := fun v => v) suppliedCatalogue _ (hs V) (hs V') hn hn' tags (supplied_reply hV hn)
    (supplied_reply hV' hn') h

end Cascade.AskScoped.ScopeReport.RealizedFamilies
