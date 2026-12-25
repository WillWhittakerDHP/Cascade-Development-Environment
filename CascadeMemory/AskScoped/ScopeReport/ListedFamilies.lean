import CascadeMemory.AskScoped.ScopeReport.EnumeratedFamilies
import CascadeMemory.Answer.Scope.Converse.Instances
import CascadeMemory.Support.Comparisons.ReportClasses

/-!
# Listed relational questions with one report fill an interval class

Take the relational questions with `n` premises over listed tables that share one scope report.  The families of premise
sets warranting an answer, over these questions, are all those that the possible answers at the answered runs allow
(`families_eq_reported`), so they form an interval class (`exists_interval`), for every reply and all tags.

There are two steps.  Two listed questions with the same possible answers at the answered runs of one of them have the
same report (`report_eq`), since every run on listed tables is answered.  And the situations of any question matter only
through the premises that hold and the answer, so finitely many tables copy them (`question`).

The enumeration route fails the second step, because its allowance bounds the number of situations
(`Cascade.AskScoped.ScopeReport.EnumeratedFamilies.not_forall_exists_interval`).
-/

set_option autoImplicit false

namespace Cascade.AskScoped.ScopeReport.ListedFamilies
open Cascade.Answer Cascade.Language
open Cascade.Answer.Scope.Converse (possOf ofPoss_possOf_inj warranted_le_unadded)
open Support.Comparisons
open EnumeratedFamilies (families)
open Family.UpperSets.Boundary (Interval)
open Withdrawal (Warranting)

/-- The possible answers of `a` when the premises in `K` are kept. -/
noncomputable def answersAt (a : RelationalAsk) (K : ℕ → Bool) : Set Ans :=
  a.q.field (a.family.keepConstraints K).denote

/-- The possible answers of `a` when the premises in `R` are kept, for a question with `n` premises. -/
noncomputable def possible (n : ℕ) (a : RelationalAsk) (R : Set (Fin n)) : Set Ans :=
  (fun J => a.q.answer J) '' Support.fam (a.family.keepConstraints fun _ => false).denote
      (fun (i : Fin n) J => ∀ h : i < a.family.constraints.length, sat J Assign.empty a.family.constraints[i]) R

/-- The verdict that stands for a set of possible answers. -/
noncomputable def verdictOf (X : Set Ans) : Verdict := Verdict.ofPoss (possOf X)

theorem answersAt_eq {n : ℕ} (a : RelationalAsk) (hn : a.family.constraints.length = n) (K : ℕ → Bool) :
    answersAt a K = possible n a {i | K i = true} := by
  subst hn
  have : (a.family.keepConstraints K).denote = Support.fam (a.family.keepConstraints fun _ => false).denote
      (fun (i : Fin a.family.constraints.length) J => ∀ h : i < a.family.constraints.length,
        sat J Assign.empty a.family.constraints[i]) {i | K i = true} := by
    ext J
    rw [mem_keepConstraints_denote]
    exact and_congr_right fun _ => ⟨fun h i hi hl => h i hl hi, fun h i hl hi => h ⟨i, hl⟩ hi hl⟩
  rw [answersAt, this]; rfl

theorem ask_keep (a : RelationalAsk) (hl : relationalListedCls a = true) (hok : relationalOK a = true) (K : ℕ → Bool) :
    Setting.relational.askWith .default (a.keepPremises K) = .answered (verdictOf (answersAt a K)) .listed := by
  obtain ⟨ar, cs, L | V, q⟩ := a
  swap
  · cases hl
  have hok' : validateRelational (RelationalAsk.keepPremises ⟨ar, cs, .listed L, q⟩ K) = none := by
    refine if_pos ?_
    simp only [relationalOK, RelationalAsk.keepPremises, RelationalFamily.keepConstraints,
      RelationalFamily.constraints, Bool.and_eq_true, List.all_eq_true] at hok ⊢
    refine ⟨hok.1, fun c hc => ?_⟩
    obtain ⟨i, h, -, rfl⟩ := (mem_keepFrom _ _).1 hc
    exact hok.2 _ (List.getElem_mem h)
  simp only [Setting.askWith, dispatch, hok']
  exact congrArg (Out.answered · _) (Language.Listed.verdict_eq _ _)

theorem answersAt_anti (a : RelationalAsk) {K K' : ℕ → Bool} (h : ∀ i, K i = true → K' i = true) :
    answersAt a K' ⊆ answersAt a K := by
  rw [answersAt_eq a rfl, answersAt_eq a rfl]
  exact Set.image_mono (Support.fam_anti fun i hi => h i hi)

theorem report_eq {n : ℕ} {a b : RelationalAsk} (ha : a.family.constraints.length = n)
    (hb : b.family.constraints.length = n)
    (la : relationalListedCls a = true) (lb : relationalListedCls b = true)
    (oa : relationalOK a = true) (ob : relationalOK b = true) (tags : List Status)
    (h : ∀ K ∈ answeredRuns tags (askRelationalScoped a tags), answersAt b K = answersAt a K) :
    askRelationalScoped b tags = askRelationalScoped a tags := by
  have ka K := ask_keep a la oa K
  have kb K := ask_keep b lb ob K
  have a1 : Setting.relational.askWith .default a = .answered (verdictOf (answersAt a fun _ => true)) .listed := by
    rw [← ka]; exact congrArg _ (relationalCatalogue.keep_all a).symm
  have b1 : Setting.relational.askWith .default b = .answered (verdictOf (answersAt b fun _ => true)) .listed := by
    rw [← kb]; exact congrArg _ (relationalCatalogue.keep_all b).symm
  have hsa : relationalCatalogue.size a = n := ha
  have hsb : relationalCatalogue.size b = n := hb
  have hrep : askRelationalScoped a tags = ⟨.answered (verdictOf (answersAt a fun _ => true)) .listed,
      Setting.scopeOf relationalCatalogue .default a tags (verdictOf (answersAt a fun _ => true)),
      Setting.ablations relationalCatalogue .default a tags (verdictOf (answersAt a fun _ => true))⟩ := by
    show Setting.askScoped relationalCatalogue .default a tags = _
    unfold Setting.askScoped; rw [a1]
  have hrepb : askRelationalScoped b tags = ⟨.answered (verdictOf (answersAt b fun _ => true)) .listed,
      Setting.scopeOf relationalCatalogue .default b tags (verdictOf (answersAt b fun _ => true)),
      Setting.ablations relationalCatalogue .default b tags (verdictOf (answersAt b fun _ => true))⟩ := by
    show Setting.askScoped relationalCatalogue .default b tags = _
    unfold Setting.askScoped; rw [b1]
  have ka' K : Setting.relational.askWith .default (relationalCatalogue.keep a K) = _ := ka K
  have kb' K : Setting.relational.askWith .default (relationalCatalogue.keep b K) = _ := kb K
  have top : answersAt b (fun _ => true) = answersAt a fun _ => true := h _ (.inl ⟨rfl, by
    intro hs
    obtain ⟨r, hr⟩ := Setting.scope_noAnswer_iff.1 hs
    exact absurd (a1.symm.trans hr) (by simp)⟩)
  rw [hrep] at h
  rw [hrep, hrepb, top]
  congr 1
  · have hsc := fun K hK => h K hK
    simp only [answeredRuns, Set.mem_setOf_eq] at hsc
    have hW1 := hsc (warrantedSet tags)
    have hU1 := hsc (unaddedSet tags)
    clear hsc h
    have m1 : answersAt b (unaddedSet tags) ⊆ answersAt b (warrantedSet tags) :=
      answersAt_anti b (warranted_le_unadded tags)
    have m2 : answersAt b (fun _ => true) ⊆ answersAt b (unaddedSet tags) := answersAt_anti b fun _ _ => rfl
    have key : answersAt b (warrantedSet tags) = answersAt a (fun _ => true) →
        answersAt b (unaddedSet tags) = answersAt a fun _ => true := fun e =>
      (m1.trans e.subset).antisymm (top ▸ m2)
    have inj {X Y : Set Ans} : verdictOf X = verdictOf Y ↔ X = Y := ⟨ofPoss_possOf_inj X Y, fun h => h ▸ rfl⟩
    simp only [Setting.scopeOf, hsa, hsb, ka', kb', inj] at hW1 hU1 ⊢
    by_cases h1 : (List.range n).all (warrantedSet tags) = true
    · simp only [h1, if_true]
    simp only [h1] at hW1 hU1 ⊢
    by_cases h2 : answersAt a (warrantedSet tags) = answersAt a fun _ => true
    · have := hW1 (.inr (.inl ⟨by trivial, .inl (by simp [h2])⟩))
      simp [this, h2]
    simp only [h2, if_false] at hW1 hU1
    by_cases h3 : (List.range n).any (fun i => statusAt tags i == .unknown) = true
    · simp only [h3, if_true] at hW1 hU1 ⊢
      by_cases h4 : answersAt a (unaddedSet tags) = answersAt a fun _ => true
      · have e1 := hW1 (.inr (.inl ⟨by trivial, .inr ⟨_, by simp [h4]; rfl⟩⟩))
        have e2 := hU1 (.inr (.inr (.inl ⟨by trivial, _, .inr (by simp [h4]; rfl)⟩)))
        simp [e1, e2, h2, h4]
      · have e2 := hU1 (.inr (.inr (.inl ⟨by trivial, _, .inl (by simp [h4]; rfl)⟩)))
        have : answersAt b (warrantedSet tags) ≠ answersAt a fun _ => true := fun e => h4 (e2 ▸ key e)
        simp [this, e2, h2, h4]
    · simp only [h3] at hW1 hU1 ⊢
      have e2 := hU1 (.inr (.inr (.inl ⟨by trivial, _, .inl (by simp; rfl)⟩)))
      have hc : ∀ {c : RelationalAsk}, c.family.constraints.length = n →
          answersAt c (warrantedSet tags) = answersAt c (unaddedSet tags) := by
        intro c hc
        have := Setting.warranted_eq_unadded (C := relationalCatalogue) (q := c) (tags := tags) (by
          rw [show relationalCatalogue.size c = n from hc]; exact h3)
        rw [answersAt_eq c rfl, answersAt_eq c rfl]
        congr 2; ext i; simp [this i i.2]
      rw [hc ha] at h2 ⊢
      rw [hc hb, e2]
  · unfold Setting.ablations
    rw [hsa, hsb]
    refine List.map_congr_left fun i hi => ?_
    have : answersAt b (allBut i) = answersAt a (allBut i) := h _ (.inr (.inr (.inr ⟨i, rfl, by
      have hm : (i, Setting.ablate relationalCatalogue .default a (verdictOf (answersAt a fun _ => true)) i) ∈
          Setting.ablations relationalCatalogue .default a tags (verdictOf (answersAt a fun _ => true)) := by
        unfold Setting.ablations; rw [hsa]; exact List.mem_map_of_mem hi
      revert hm
      simp only [Setting.ablate, ka']
      split_ifs
      exacts [.inl, fun hm => .inr ⟨_, hm⟩]⟩)))
    simp only [Setting.ablate, ka', kb', this]

open Classical in
/-- Premise `i < n` holds when `S` has it; the symbols `n` and `n + 1` give the question the answer `x`. -/
noncomputable def table (n : ℕ) (S : Finset ℕ) (x : Ans) : Table (codedSig fun _ => []) :=
  ⟨fun _ => [], fun _ => none, fun r : ℕ =>
    if r < n ∧ r ∈ S ∨ r = n ∧ x ≠ .inapplicable ∨ r = n + 1 ∧ x = .yes then [[]] else []⟩

open Classical in
/-- The listed question with `n` premises whose situations are the pairs in `Z` of a set of premises and an answer. -/
noncomputable def question (n : ℕ) (Z : Set (Finset ℕ × Ans)) : RelationalAsk :=
  ⟨fun _ => [], fun _ => none,
    .listed ⟨(((Finset.range n).powerset ×ˢ {.yes, .no, .inapplicable}).filter (· ∈ Z)).toList.map
        fun m => table n m.1 m.2,
      (List.range n).map fun i : ℕ => .rel i []⟩, ⟨.rel n [], .rel (n + 1) []⟩⟩

theorem sat_table {n : ℕ} {S : Finset ℕ} {x : Ans} (r : ℕ) : sat (table n S x).toInterp Assign.empty (.rel r []) ↔
    r < n ∧ r ∈ S ∨ r = n ∧ x ≠ .inapplicable ∨ r = n + 1 ∧ x = .yes := by
  simp [sat, Term.evalList, table, Table.toInterp]

open Classical in
theorem ans_table {n : ℕ} {Z : Set (Finset ℕ × Ans)} {S : Finset ℕ} {x : Ans} :
    (question n Z).q.answer (table n S x).toInterp = x := by
  have h1 := sat_table (n := n) (S := S) (x := x) n
  have h2 := sat_table (n := n) (S := S) (x := x) (n + 1)
  unfold Question.answer
  simp only [question]
  cases x <;> simp_all

open Classical in
theorem denote_question {n : ℕ} {Z : Set (Finset ℕ × Ans)} (J) :
    J ∈ ((question n Z).family.keepConstraints fun _ => false).denote ↔
    ∃ S x, S ⊆ Finset.range n ∧ (S, x) ∈ Z ∧ (table n S x).toInterp = J := by
  simp only [question, RelationalFamily.keepConstraints, RelationalFamily.denote, Listed.family, familyOf]
  constructor
  · rintro ⟨_, hT, -, rfl⟩
    obtain ⟨⟨S, x⟩, hm, rfl⟩ := List.mem_map.1 hT
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hm
    exact ⟨S, x, hm.1.1, hm.2, rfl⟩
  · rintro ⟨S, x, hS, hZ, rfl⟩
    refine ⟨_, List.mem_map.2 ⟨(S, x), ?_, rfl⟩, fun c hc => ?_, rfl⟩
    · simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨hS, by cases x <;> simp⟩, hZ⟩
    · obtain ⟨_, _, h, _⟩ := (mem_keepFrom _ _).1 hc
      cases h

theorem len_question {n : ℕ} {Z : Set (Finset ℕ × Ans)} : (question n Z).family.constraints.length = n := by
  simp [question, RelationalFamily.constraints]

theorem ok_question {n : ℕ} {Z : Set (Finset ℕ × Ans)} : relationalOK (question n Z) = true := by
  simp only [relationalOK, question, RelationalFamily.constraints, Bool.and_eq_true, List.all_eq_true]
  refine ⟨rfl, ?_⟩
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  rfl

theorem prem_question {n : ℕ} {Z : Set (Finset ℕ × Ans)} {S : Finset ℕ} {x : Ans} (i : Fin n) :
    (∀ h : i < (question n Z).family.constraints.length,
      sat (table n S x).toInterp Assign.empty (question n Z).family.constraints[i]) ↔ (i : ℕ) ∈ S := by
  have e : ∀ h : i < (question n Z).family.constraints.length,
      (question n Z).family.constraints[i] = .rel (i : ℕ) [] := fun h => by
    refine (List.getElem_map (l := List.range n) (fun i : ℕ => (.rel i [] : Formula (codedSig fun _ => [])))).trans ?_
    simp; rfl
  have := sat_table (n := n) (S := S) (x := x) i
  constructor
  · intro h
    have h' := h (by rw [len_question]; exact i.2)
    rw [e] at h'
    have := this.1 h'
    have := i.2
    grind
  · intro h hl
    rw [e]
    exact this.2 (.inl ⟨i.2, h⟩)

theorem mem_warranting_iff {A P M : Type} {q : M → A} {base : Set M} {prem : P → M → Prop} {x : A} {K : Set P} :
    K ∈ Warranting (fun m b => q m = b) base prem x ↔ q '' Support.fam base prem K ⊆ {x} := by
  constructor
  · rintro h _ ⟨m, hm, rfl⟩; exact h m hm
  · exact fun h m hm => h ⟨m, hm, rfl⟩

theorem listed_of_reply {b : RelationalAsk} {tags : List Status} {v : Verdict}
    (h : (askRelationalScoped b tags).reply = .answered v .listed) :
    relationalListedCls b = true ∧ relationalOK b = true := by
  have h1 : Setting.relational.askWith .default b = .answered v .listed := by
    rw [← Setting.askScoped_reply (C := relationalCatalogue) (tags := tags)]
    exact h
  have hok : relationalOK b = true := by
    by_contra h
    simp [Setting.askWith, dispatch, validateRelational, h] at h1
  refine ⟨?_, hok⟩
  have h' : tryRoutes b (relationalRoutes 16) [] = .answered v .listed := by
    simp only [Setting.askWith, dispatch] at h1
    split at h1
    · cases h1
    · exact h1
  obtain ⟨r, hr, hid, hc, he⟩ := tryRoutes_inherits _ _ h'
  simp only [relationalRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨ar, cs, L | V, q⟩ := b
  · rfl
  · rcases hr with rfl | rfl | rfl | rfl <;> cases hid
    cases he

theorem families_eq_reported {n : ℕ} {a : RelationalAsk} {tags : List Status} {v : Verdict}
    (hn : a.family.constraints.length = n) (hr : (askRelationalScoped a tags).reply = .answered v .listed) (x : Ans) :
    families n tags (askRelationalScoped a tags) x =
      ReportedFamilies ((fun K : ℕ → Bool => {i : Fin n | K i = true}) ''
          answeredRuns tags (askRelationalScoped a tags))
        (possible n a) x := by
  classical
  obtain ⟨la, oa⟩ := listed_of_reply hr
  ext V
  constructor
  · rintro ⟨b, hb, hrb, rfl⟩
    refine ⟨_, (b.family.keepConstraints fun _ => false).denote, _, fun J => b.q.answer J, ?_, rfl⟩
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨c, hc⟩ := exists_correct_of_answeredRuns (C := relationalCatalogue) (p := .default) (q₀ := a) hK
    have e1 : c = verdictOf (answersAt b K) := hc b hrb
    have e2 : c = verdictOf (answersAt a K) := hc a rfl
    have := ofPoss_possOf_inj _ _ (e1.symm.trans e2)
    rwa [answersAt_eq b hb, answersAt_eq a hn] at this
  · rintro ⟨M, base, prem, q, hρ, rfl⟩
    let Z : Set (Finset ℕ × Ans) := {z | ∃ m ∈ base,
      z.1 = (Finset.range n).filter (fun i => ∃ h : i < n, prem ⟨i, h⟩ m) ∧ z.2 = q m}
    have hf (K : Set (Fin n)) : possible n (question n Z) K = q '' Support.fam base prem K := by
      ext y
      constructor
      · rintro ⟨J, ⟨hJ, hp⟩, rfl⟩
        obtain ⟨S, x, -, ⟨m, hm, hS, hx⟩, rfl⟩ := (denote_question J).1 hJ
        dsimp only at hS hx
        refine ⟨m, ⟨hm, fun i hi => ?_⟩, by rw [← hx]; exact ans_table.symm⟩
        have := (prem_question i).1 (hp i hi)
        rw [hS] at this
        simpa using this
      · rintro ⟨m, ⟨hm, hp⟩, rfl⟩
        refine ⟨(table n ((Finset.range n).filter (fun i => ∃ h : i < n, prem ⟨i, h⟩ m)) (q m)).toInterp,
          ⟨(denote_question _).2 ⟨_, _, Finset.filter_subset _ _, ⟨m, hm, rfl, rfl⟩, rfl⟩,
            fun i hi => (prem_question i).2 ?_⟩, ans_table⟩
        simpa using hp i hi
    refine ⟨question n Z, len_question, report_eq hn len_question la rfl oa ok_question tags fun K hK => ?_, ?_⟩
    · rw [answersAt_eq _ len_question, answersAt_eq a hn, hf]
      exact hρ _ ⟨K, hK, rfl⟩
    · ext K
      rw [mem_warranting_iff, mem_warranting_iff, ← hf]; rfl

theorem exists_interval {n : ℕ} {tags : List Status} {r : ScopeReport RelationalRoute Verdict} {v : Verdict}
    (hr : r.reply = .answered v .listed) (x : Ans) : ∃ L H, families n tags r x = Interval L H := by
  by_cases h0 : (families n tags r x).Nonempty
  · have h := h0
    obtain ⟨_, a, hn, rfl, -⟩ := h
    rw [families_eq_reported hn hr] at h0 ⊢
    exact ⟨_, _, warranting_reported_eq_interval h0⟩
  · refine ⟨Set.univ, ∅, (Set.not_nonempty_iff_eq_empty.1 h0).trans (Set.eq_empty_of_forall_notMem fun U hU => ?_).symm⟩
    exact hU.2.2 (hU.2.1 (Set.mem_univ ∅))

end Cascade.AskScoped.ScopeReport.ListedFamilies
