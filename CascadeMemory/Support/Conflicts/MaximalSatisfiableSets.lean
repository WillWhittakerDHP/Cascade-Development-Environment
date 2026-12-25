import CascadeMemory.Inquiry.RestrictionFutures.MeetFutures
import CascadeMemory.State.Present.RecordProfiles
import CascadeMemory.Support.Transversals.MaximalNonexcluding
import CascadeMemory.Withdrawal.Supports.Nogoods

/-!
# Maximal jointly satisfiable sets of entries

Entries `ι` with contents `c` over a base `Γ` of cases.  A set `S` of entries is jointly satisfiable when some case of
`Γ` meets all its contents, `(fam Γ c S).Nonempty`.

* The maximal jointly satisfiable sets are the inclusion-maximal ones among the profiles of cases of `Γ`, the sets of
  entries a case meets (`maximal_satisfiable_iff`).  The union of their families consists of the cases with such a
  profile (`biUnion_fam_maximal`), so a conclusion holds throughout the family of every maximal set exactly when it
  holds in each of these cases.
* For finitely many entries, those common to all maximal sets are the ones in no minimal inconsistent set
  (`sInter_maximal_satisfiable`).  What they say together can be weaker than what holds in the family of every maximal
  set (`Examples.common_entries_weaker`).
* The union of the families does not determine the union after an entry is withdrawn
  (`Examples.equal_unions_part`).
* `keep P l` goes through the list `l` and keeps each entry that leaves `P` true of what is kept.  For finitely many
  entries and an antitone `P` that holds of `∅`, the sets obtained from orderings of all the entries are the maximal
  sets with `P` (`maximal_iff_exists_keep`).  Joint satisfiability is antitone (`antitone_satisfiable`), and holds of
  `∅` when `Γ` is nonempty.
-/

set_option autoImplicit false

namespace Cascade.Support.Conflicts

open _root_.Organization.Incidence (fib)
open State.Present.Accounts (profile_coherent maximal_is_profile)
open Withdrawal.Supports (Nogoods Inconsistent)

variable {M ι : Type} {Γ : Set M} {c : ι → M → Prop}

theorem antitone_satisfiable (Γ : Set M) (c : ι → M → Prop) : Antitone fun S => (fam Γ c S).Nonempty :=
  fun _ _ h hT => hT.mono (fam_anti h)

theorem maximal_satisfiable_iff {S : Set ι} :
    Maximal (fun S => (fam Γ c S).Nonempty) S ↔ ∃ m, MaximalFor (· ∈ Γ) (fib c) m ∧ fib c m = S := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := maximal_is_profile c h
    exact ⟨m, ⟨hm, fun m' hm' => h.2 (profile_coherent c hm')⟩, rfl⟩
  · rintro ⟨m, h, rfl⟩
    exact ⟨profile_coherent c h.1, fun T ⟨m', hm', hT⟩ hS => fun i hi => h.2 hm' (hS.trans hT) (hT i hi)⟩

theorem biUnion_fam_maximal :
    ⋃ S ∈ {S | Maximal (fun S => (fam Γ c S).Nonempty) S}, fam Γ c S = {m | MaximalFor (· ∈ Γ) (fib c) m} := by
  ext m
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨S, hS, hm, hSm : S ⊆ fib c m⟩
    exact ⟨hm, fun m' hm' h => (hS.2 (profile_coherent c hm') (hSm.trans h)).trans hSm⟩
  · exact fun h => ⟨_, maximal_satisfiable_iff.2 ⟨m, h, rfl⟩, h.1, fun _ => id⟩

theorem sInter_maximal_satisfiable [Finite ι] :
    ⋂₀ {S | Maximal (fun S => (fam Γ c S).Nonempty) S} = (⋃₀ Nogoods Γ c)ᶜ := by
  have hU : IsUpperSet {S | Inconsistent Γ c S} := fun S T h hS =>
    Set.subset_eq_empty (fam_anti h) hS
  have hN : Nogoods Γ c = Withdrawal.Grounds {S | Inconsistent Γ c S} Set.univ := by
    ext S
    simp [Nogoods, Withdrawal.Grounds, Inquiry.RestrictionFutures.MeetFutures.isGround_iff_minimal]
  have hM (S : Set ι) : Maximal (fun S => (fam Γ c S).Nonempty) S ↔
      ¬ Inconsistent Γ c S ∧ ∀ i ∉ S, Inconsistent Γ c (insert i S) := by
    rw [Set.maximal_iff_forall_insert fun _ _ h hS => antitone_satisfiable Γ c hS h]
    simp only [Inconsistent, Set.nonempty_iff_ne_empty, ne_eq, not_not]
  ext i
  rw [Set.mem_compl_iff, Set.mem_sUnion, hN, Transversals.mem_ground_iff_maximal hU Set.finite_univ]
  simp only [Set.mem_sInter, Set.mem_ofPred_eq, hM, Set.subset_univ, true_and, Set.mem_sdiff, Set.mem_univ]
  exact ⟨fun h ⟨S, hi, hS⟩ => hi (h S hS), fun h S hS => by_contra fun hi => h ⟨S, hi, hS⟩⟩

/-! ## Keeping entries in order -/

section Order

variable {α : Type*} {P : Set α → Prop}

open Classical in
/-- What is kept when the entries of `l` are taken in turn, each kept if `P` holds of it with those kept before. -/
noncomputable def keep (P : Set α → Prop) (l : List α) : Set α :=
  l.foldl (fun K i => if P (insert i K) then insert i K else K) ∅

theorem maximal_iff_exists_keep [Finite α] (hP : Antitone P) (h0 : P ∅) {S : Set α} :
    Maximal P S ↔ ∃ l : List α, l.Nodup ∧ (∀ i, i ∈ l) ∧ keep P l = S := by
  classical
  constructor
  · intro hS
    have h1 (l : List α) : ∀ K ⊆ S, (∀ i ∈ l, i ∈ S) →
        l.foldl (fun K i => if P (insert i K) then insert i K else K) K = K ∪ {i | i ∈ l} := by
      induction l with
      | nil => simp
      | cons i l ih =>
        intro K hK hl
        have hi : insert i K ⊆ S := Set.insert_subset (hl i (by simp)) hK
        rw [List.foldl_cons, if_pos (hP hi hS.1), ih _ hi fun j hj => hl j (by simp [hj])]
        ext j; simp; tauto
    have h2 (l : List α) (hl : ∀ i ∈ l, i ∉ S) :
        l.foldl (fun K i => if P (insert i K) then insert i K else K) S = S := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.foldl_cons, if_neg fun h => hl i (by simp) (hS.2 h (Set.subset_insert i S) (Set.mem_insert i S))]
        exact ih fun j hj => hl j (by simp [hj])
    refine ⟨S.toFinite.toFinset.toList ++ Sᶜ.toFinite.toFinset.toList, ?_, fun i => ?_, ?_⟩
    · exact List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb e => by
        subst e; simp at ha hb; exact hb ha⟩
    · simpa using em (i ∈ S)
    · rw [keep, List.foldl_append, h1 _ ∅ (Set.empty_subset S) (by simp)]
      simpa using h2 Sᶜ.toFinite.toFinset.toList (by simp)
  · rintro ⟨l, -, hl, rfl⟩
    have key (l : List α) : ∀ K, P K →
        let R := l.foldl (fun K i => if P (insert i K) then insert i K else K) K
        P R ∧ K ⊆ R ∧ ∀ i ∈ l, P (insert i R) → i ∈ R := by
      induction l with
      | nil => exact fun K hK => ⟨hK, subset_rfl, by simp⟩
      | cons i l ih =>
        intro K hK
        rw [List.foldl_cons]
        split_ifs with h
        · obtain ⟨a, b, d⟩ := ih _ h
          exact ⟨a, (Set.subset_insert i K).trans b, List.forall_mem_cons.2 ⟨fun _ => b (Set.mem_insert i K), d⟩⟩
        · obtain ⟨a, b, d⟩ := ih K hK
          exact ⟨a, b, List.forall_mem_cons.2 ⟨fun h' => absurd (hP (Set.insert_subset_insert b) h') h, d⟩⟩
    obtain ⟨a, -, d⟩ := key l ∅ h0
    exact ⟨a, fun T hT h i hi => d i (hl i) (hP (Set.insert_subset hi h) hT)⟩

end Order

/-! ## Examples -/

theorem Examples.common_entries_weaker :
    let c : Fin 2 → Bool × Bool → Prop := ![fun m => m.1 = true ∧ m.2 = true, fun m => m.1 = false ∧ m.2 = true]
    ⋂₀ {S | Maximal (fun S => (fam Set.univ c S).Nonempty) S} = ∅ ∧
      ⋃ S ∈ {S | Maximal (fun S => (fam Set.univ c S).Nonempty) S}, fam Set.univ c S = {m | m.2 = true} := by
  intro c
  have h : {m | MaximalFor (· ∈ Set.univ) (fib c) m} = {m | m.2 = true} := by
    ext m
    simp only [MaximalFor, Set.mem_univ, true_and, forall_const, fib, Set.ofPred_subset_ofPred,
      Set.mem_ofPred_eq, c, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    revert m; decide
  refine ⟨Set.eq_empty_of_forall_notMem fun i hi => ?_, biUnion_fam_maximal.trans h⟩
  have k (m : Bool × Bool) (hm : m.2 = true) : i ∈ fib c m :=
    hi _ (maximal_satisfiable_iff.2 ⟨m, h.symm.subset hm, rfl⟩)
  have a := k (true, true) rfl
  have b := k (false, true) rfl
  fin_cases i
  · simp [fib, c] at b
  · simp [fib, c] at a

theorem Examples.equal_unions_part :
    let u (n : ℕ) (c : Fin n → Bool → Prop) : Set Bool :=
      ⋃ S ∈ {S | Maximal (fun S => (fam Set.univ c S).Nonempty) S}, fam Set.univ c S
    let c : Fin 2 → Bool → Prop := fun _ _ => True
    let c' : Fin 2 → Bool → Prop := ![fun m => m = true, fun m => m = false]
    u 2 c = u 2 c' ∧ u 1 (c ∘ Fin.castSucc) ≠ u 1 (c' ∘ Fin.castSucc) := by
  intro u c c'
  simp only [u, biUnion_fam_maximal]
  constructor
  · ext m
    simp only [MaximalFor, Set.mem_univ, true_and, forall_const, fib, Set.ofPred_subset_ofPred,
      Set.mem_ofPred_eq, c, c', Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    revert m; decide
  · intro h
    have := congrArg (false ∈ ·) h
    simp [MaximalFor, fib, c, c'] at this

end Cascade.Support.Conflicts
