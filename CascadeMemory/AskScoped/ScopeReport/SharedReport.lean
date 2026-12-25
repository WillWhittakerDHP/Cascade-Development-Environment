import CascadeMemory.AskScoped.ScopeReport.SufficientFamilies
import CascadeMemory.AskScoped.ScopeReport.RealizedFamilies
import CascadeMemory.Answer.Scope.Converse.ConstraintKeeping

/-!
# What the shared scope report leaves open

The report of `one`, with its three premises tagged as hypotheses, fixes the number of premises and which pairs of them
determine `yes`, namely all, and it shows that the empty set does not.  So the families of premise sets that determine
`yes`, over all relational questions with this report, are the members of `R₈` (`yesFamilies_of_report`).  In the
setting of `one`, with any three well-typed premises, the report is this one iff every two different premises hold
together in row `0` alone (`report_iff`); a single premise then determines `yes` iff it holds in row `0` alone
(`singleton_mem_yesFamily`), which the report does not show.
-/

set_option autoImplicit false

namespace Cascade.AskScoped.ScopeReport.Collisions
open Cascade.Answer Cascade.Language Cascade.Answer.Scope.Converse.Relational
open Cascade.Support.Comparisons (F3 R₈)

section Class
variable {a : RelationalAsk} {v : Verdict} {r : RelationalRoute}

theorem mem_yesFamily (h : Setting.relational.askWith .default a = .answered v r) (K : F3) : K ∈ yesFamily a ↔
    RelationalCorrect (a.keepPremises fun j => (∑ j ∈ K, 2 ^ j.val).testBit j) (.determined .yes) := by
  obtain ⟨w, r', h'⟩ := relational_keep_answered h fun j => (∑ j ∈ K, 2 ^ j.val).testBit j
  have hc := Setting.askWith_sound h'
  have hr : (askRelationalScoped (a.keepPremises fun j => (∑ j ∈ K, 2 ^ j.val).testBit j) []).reply = .answered w r' :=
    (Setting.askScoped_reply (S := Setting.relational)).trans h'
  have hw : RelationalCorrect (a.keepPremises fun j => (∑ j ∈ K, 2 ^ j.val).testBit j) (.determined .yes) ↔
      w = .determined .yes := ⟨relationalCorrect_functional _ _ _ hc, fun e => e ▸ hc⟩
  rw [hw]
  simp only [yesFamily, Set.mem_ofPred_eq, yesOn, hr]
  split <;> simp_all

theorem yesFamily_mem_R₈ (h : askRelationalScoped a allAdded = askRelationalScoped one allAdded) :
    a.family.constraints.length = 3 ∧ yesFamily a ∈ R₈ := by
  have ha : Setting.relational.askWith .default a = .answered (.determined .yes) .listed := by
    rw [← Setting.askScoped_reply (C := relationalCatalogue) (tags := allAdded)]
    exact (congrArg ScopeReport.reply h).trans (by decide)
  have hs : a.family.constraints.length = 3 := by
    have h1 := Setting.ablations_cover (C := relationalCatalogue) (tags := allAdded) ha
    have h2 : (askRelationalScoped a allAdded).ablations.map Prod.fst = [0, 1, 2] := by rw [h]; decide
    have h3 : ∀ i, (statusAt allAdded i).warranted = false := by
      rintro (_ | _ | _ | i) <;> rfl
    have := congrArg List.length (h1.symm.trans h2)
    simpa [h3, relationalCatalogue] using this
  have congr (K K' : ℕ → Bool) (e : ∀ j < 3, K j = K' j) : a.keepPremises K = a.keepPremises K' :=
    relationalCatalogue.keep_congr a K K' (by simpa [relationalCatalogue, hs] using e)
  have anti (K K' : ℕ → Bool) (e : ∀ j < 3, K j = true → K' j = true) :
      a.q.field (a.family.keepConstraints K').denote ⊆ a.q.field (a.family.keepConstraints K).denote :=
    Field.mono (fun J hJ => by
      rw [mem_keepConstraints_denote] at hJ ⊢
      exact ⟨hJ.1, fun i hi hK => hJ.2 i hi (e i (hs ▸ hi) hK)⟩) _
  have yes (K : ℕ → Bool) : RelationalCorrect (a.keepPremises K) (.determined .yes) ↔
      a.q.field (a.family.keepConstraints K).denote = {.yes} :=
    eq_comm.trans (Question.verdict_determined_iff _ _ _)
  refine ⟨hs, fun K K' hK h1 => ?_, fun h0 => ?_, fun K hK => ?_⟩
  · rw [mem_yesFamily ha, yes] at h1 ⊢
    have full := (yes fun _ => true).1 (by
      have := Setting.askWith_sound ha
      rwa [← relationalCatalogue.keep_all a] at this)
    have hb : ∀ K K' : F3, K ⊆ K' → ∀ j < 3, (∑ j ∈ K, 2 ^ j.val).testBit j = true →
        (∑ j ∈ K', 2 ^ j.val).testBit j = true := by decide
    exact (h1 ▸ anti _ _ (hb K K' hK)).antisymm (full ▸ anti _ _ fun _ _ _ => rfl)
  · rw [mem_yesFamily ha] at h0
    have hb : (askRelationalScoped a allAdded).scope = .restsOnAdded (.underdetermined ⟨true, true, false⟩) := by
      rw [h]; decide
    refine Setting.scope_restsOnAdded_not relational_functional ha hb ?_
    change RelationalCorrect (a.keepPremises _) _
    rwa [congr (unaddedSet allAdded) (fun j => (∑ j ∈ (∅ : F3), 2 ^ j.val).testBit j) (by decide)]
  · rw [mem_yesFamily ha]
    have hb : ∀ K : F3, K.card = 2 → ∃ i < 3, ∀ j < 3, (∑ j ∈ K, 2 ^ j.val).testBit j = allBut i j := by decide
    obtain ⟨i, hi, e⟩ := hb K hK
    rw [congr _ _ e]
    have hm : ∀ i < 3, (i, Ablation.dispensable) ∈ (askRelationalScoped one allAdded).ablations := by decide
    exact (Setting.ablation_dispensable ha (h ▸ hm i hi)).2.2

theorem yesFamilies_of_report :
    {U | ∃ a, askRelationalScoped a allAdded = askRelationalScoped one allAdded ∧ yesFamily a = U} = R₈ := by
  ext U
  refine ⟨fun ⟨a, h, e⟩ => e ▸ (yesFamily_mem_R₈ h).2, fun hU => ?_⟩
  obtain ⟨s, hs, rfl⟩ := bijOn_yesFamily.surjOn hU
  exact ⟨witness s, witness_report s hs, rfl⟩

end Class

/-- The listed rows in which a premise holds. -/
def truthSet (c : Formula (codedSig arity)) : Set (Fin 4) := {i | sat (row i).toInterp Assign.empty c}

theorem truthSet_atom : truthSet (atom 0) = {0} := by
  ext i
  fin_cases i <;> simp [truthSet, atom, sat, Term.evalList, Term.eval, row, Table.toInterp]

theorem correct_mk_iff (cs : List (Formula (codedSig arity))) :
    RelationalCorrect (mk cs) (.determined .yes) ↔ {i | ∀ c ∈ cs, i ∈ truthSet c} = {0} := by
  have hd J : J ∈ (mk cs).family.denote ↔ ∃ i : Fin 4, (∀ c ∈ cs, i ∈ truthSet c) ∧ (row i).toInterp = J := by
    simp only [Fin.exists_fin_succ]
    change (∃ T ∈ [row 0, row 1, row 2, row 3], _) ↔ _
    simp [truthSet, eq_comm (a := J)]
    rfl
  have hq (i : Fin 4) : (mk cs).q.answer (row i).toInterp = if i = 0 then .yes else .no := by
    have : sat (row i).toInterp Assign.empty (atom 0) ↔ i = 0 := by
      exact Set.ext_iff.1 truthSet_atom i
    simp [mk, Question.answer, this, sat]
  rw [RelationalCorrect, eq_comm, Question.verdict_determined_iff, Set.eq_singleton_iff_unique_mem,
    Set.eq_singleton_iff_unique_mem]
  have hf x : x ∈ (mk cs).q.field (mk cs).family.denote ↔
      ∃ i : Fin 4, (∀ c ∈ cs, i ∈ truthSet c) ∧ (if i = 0 then Ans.yes else .no) = x := by
    simp only [Question.field, Field.mem_iff, hd]
    exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ => ⟨i, hi, hq i ▸ h⟩, fun ⟨i, hi, h⟩ => ⟨_, ⟨i, hi, rfl⟩, (hq i).trans h⟩⟩
  simp only [hf]
  constructor
  · rintro ⟨⟨i, hi, h⟩, hu⟩
    have key i (hi : ∀ c ∈ cs, i ∈ truthSet c) : i = 0 := by
      by_contra h; simpa [h] using hu _ ⟨i, hi, rfl⟩
    exact ⟨key i hi ▸ hi, key⟩
  · exact fun ⟨h0, hu⟩ => ⟨⟨0, h0, rfl⟩, by rintro _ ⟨i, hi, rfl⟩; simp [hu i hi]⟩

theorem askWith_mk {cs : List (Formula (codedSig arity))}
    (h : ∀ c ∈ cs, c.wellTyped one.constSort (fun _ => none) = true) :
    Setting.relational.askWith .default (mk cs) = .answered ((mk cs).q.verdict (mk cs).family.denote) .listed := by
  have hok : validateRelational (mk cs) = none :=
    if_pos (Bool.and_eq_true_iff.2 ⟨(by decide : one.q.wellTyped one.constSort = true), List.all_eq_true.2 h⟩)
  simp only [Setting.askWith, dispatch, hok]
  exact congrArg (Out.answered · _) (Listed.verdict_eq _ _)

variable {p : Fin 3 → Formula (codedSig arity)} (hp : ∀ j, (p j).wellTyped one.constSort (fun _ => none) = true)
include hp

theorem wellTyped_map (l : List (Fin 3)) : ∀ c ∈ l.map p, c.wellTyped one.constSort (fun _ => none) = true :=
  List.forall_mem_map.2 fun j _ => hp j

theorem mem_yesFamily_mk (K : F3) :
    K ∈ yesFamily (mk [p 0, p 1, p 2]) ↔ {i | ∀ j ∈ K, i ∈ truthSet (p j)} = {0} := by
  refine (mem_yesFamily (askWith_mk (wellTyped_map hp [0, 1, 2])) K).trans ?_
  refine (correct_mk_iff (keepFrom _ 0 [p 0, p 1, p 2])).trans ?_
  have hb : ∀ K : F3, ∀ j : Fin 3, (∑ j ∈ K, 2 ^ j.val).testBit j = true ↔ j ∈ K := by decide
  have h0 := hb K 0; have h1 := hb K 1; have h2 := hb K 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  suffices ∀ i, (∀ c ∈ keepFrom (fun j => (∑ j ∈ K, 2 ^ j.val).testBit j) 0 [p 0, p 1, p 2], i ∈ truthSet c) ↔
      ∀ j ∈ K, i ∈ truthSet (p j) by simp only [this]
  intro i
  simp only [keepFrom, Fin.forall_fin_succ, h0, h1, h2]
  by_cases k0 : (0 : Fin 3) ∈ K <;> by_cases k1 : (1 : Fin 3) ∈ K <;> by_cases k2 : (2 : Fin 3) ∈ K <;>
    simp [k0, k1, k2]

theorem report_iff : askRelationalScoped (mk [p 0, p 1, p 2]) allAdded = askRelationalScoped one allAdded ↔
    Pairwise fun i j => truthSet (p i) ∩ truthSet (p j) = {0} := by
  constructor
  · intro h i j hij
    have := (mem_yesFamily_mk hp {i, j}).1 ((yesFamily_mem_R₈ h).2.2.2 _ (Finset.card_pair hij))
    rw [← this]; ext r; simp
  · intro h
    have run (l : List (Fin 3)) (h : {i | ∀ j ∈ l, i ∈ truthSet (p j)} = {0}) :
        Setting.relational.askWith .default (mk (l.map p)) = .answered (.determined .yes) .listed :=
      (askWith_mk (wellTyped_map hp l)).trans (congrArg (Out.answered · _)
        ((correct_mk_iff (l.map p)).2 (by simpa only [List.forall_mem_map] using h)).symm)
    have pair (i j : Fin 3) (hij : i ≠ j) : {r | ∀ k ∈ [i, j], r ∈ truthSet (p k)} = {0} := by
      rw [← h hij]; ext r; simp
    refine RealizedFamilies.askScoped_congr relationalCatalogue _ _ rfl ?_ ?_
    · refine (run [0, 1, 2] (subset_antisymm (fun i hi => ?_) ?_)).trans (by decide)
      · exact (pair 0 1 (by decide)).le fun k hk => hi k (by revert k; decide)
      · rintro _ rfl k -
        obtain ⟨j, hj⟩ := exists_ne k
        exact (pair k j hj.symm).ge rfl k (by simp)
    · rintro K (rfl | rfl | ⟨i, hi, -, rfl⟩)
      · rfl
      · rfl
      · have hi : i < 3 := hi
        interval_cases i
        · exact (run [1, 2] (pair 1 2 (by decide))).trans (by decide)
        · exact (run [0, 2] (pair 0 2 (by decide))).trans (by decide)
        · exact (run [0, 1] (pair 0 1 (by decide))).trans (by decide)

theorem singleton_mem_yesFamily (j : Fin 3) : {j} ∈ yesFamily (mk [p 0, p 1, p 2]) ↔ truthSet (p j) = {0} := by
  simp [mem_yesFamily_mk hp]

end Cascade.AskScoped.ScopeReport.Collisions
