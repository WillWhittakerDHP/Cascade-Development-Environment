import CascadeMemory.Dynamics.FutureEquivalence.NamedEdits
import CascadeMemory.Language.ConsequenceSystems.PairFacts

/-!
# Edits that may each fail unseen

A set of named items is known at the start.  Items are then added or deleted one at a time, and each edit is made or
fails and changes nothing (`Course`).  Item `i` stands for the fact `f i`, and several items may stand for one fact.
After each edit all consequences of the items present are read, `cl (f '' S)` for a consequence system `cl`; whether the
edit was made is not reported.

Let the fact `p` be a consequence at the start, and let `cl` have exchange.  Along any course, each edit was certain to
leave `p` a consequence, given the readings before it, iff `p` follows from the items present at the start that no edit
was to delete (`certain_iff`).  So with these readings `p` cannot be moved with certainty to items added later, however
the edits are chosen from the readings.  Exchange cannot be dropped (`Limits.NoExchange.certain`).

For any consequence system, some edits, one of them to change whether `e` is present, are each certain to keep `p` along
the course on which the readings never change, and leave it certain at its end that `e` is as at the start, iff `p`
follows from the items at the start other than `e` and `f e` does not (`findable_iff`).

Named edges of a graph are such items when it is read which vertices reach each other.  The edges present let `u` reach
`v` iff the pair `uv` follows from their pairs by identification on unordered pairs (`mk_mem_symCl_iff_reachable`), a
consequence system with exchange (`Cascade.Language.ConsequenceSystems.Ident.symCl_exchange`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.FailingEdits

open NamedEdits (edit mem_edit)
open Language.ConsequenceSystems (IsConsequence Exchange Ident.symCl Ident.mk_mem_symCl)

variable {ι E : Type*} {cl : Set E → Set E} {f : ι → E} {p : E} {op : ℕ → Bool × ι} {S : ℕ → Set ι} {A : Set ι} {N : ℕ}

/-- `S 0, …, S n` can be the successive sets under the first `n` edits of `op`, each of which is made or fails. -/
def Course (op : ℕ → Bool × ι) (n : ℕ) (S : ℕ → Set ι) : Prop :=
  ∀ k < n, S (k + 1) = S k ∨ S (k + 1) = edit (S k) (op k)

/-- The items of `A` that none of the first `n` edits is to delete. -/
def undeleted (op : ℕ → Bool × ι) (n : ℕ) (A : Set ι) : Set ι := {i ∈ A | ∀ k < n, op k ≠ (false, i)}

private theorem made_or_failed_iff {A A' : Set ι} {o : Bool × ι} : A' = A ∨ A' = edit A o ↔
    ∀ i, (i ∈ A → i ∈ A' ∨ o = (false, i)) ∧ (i ∈ A' → i ∈ A ∨ o = (true, i)) := by
  obtain ⟨b, j⟩ := o
  constructor
  · rintro (rfl | rfl) i
    · exact ⟨.inl, .inl⟩
    · by_cases h : i = j <;> cases b <;> simp [mem_edit, h, Ne.symm]
  · intro h
    by_cases hj : j ∈ A' ↔ j ∈ A
    · refine .inl (Set.ext fun i => ?_)
      by_cases e : i = j
      · exact e ▸ hj
      · simpa [Ne.symm e, iff_def, and_comm] using h i
    · refine .inr (Set.ext fun i => ?_)
      have := h i
      rw [mem_edit]
      by_cases e : i = j
      · subst e
        cases b <;> simp at this ⊢ <;> tauto
      · simp only [Prod.mk.injEq, Ne.symm e, and_false, or_false] at this
        tauto

private theorem course_iff {n : ℕ} : Course op n S ↔ ∀ k < n, ∀ i,
    (i ∈ S k → i ∈ S (k + 1) ∨ op k = (false, i)) ∧ (i ∈ S (k + 1) → i ∈ S k ∨ op k = (true, i)) :=
  forall₂_congr fun _ _ => made_or_failed_iff

theorem Course.undeleted_subset {n : ℕ} (h : Course op n S) : undeleted op n (S 0) ⊆ S n := by
  rw [course_iff] at h
  rintro i ⟨h₀, hi⟩
  have key : ∀ k ≤ n, i ∈ S k := by
    intro k hk
    induction k with
    | zero => exact h₀
    | succ k ih => exact ((h k hk i).1 (ih (by omega))).resolve_right (hi k hk)
  exact key n le_rfl

-- items can be added until all facts of `R` follow, without `p` coming to follow in a new way
private theorem exists_extension (h : IsConsequence cl) (hx : Exchange cl) {C R U : Set ι} (hR : R.Finite)
    (hp : p ∈ cl (f '' C)) (hC : ∀ D ⊆ C, p ∈ cl (f '' D) → p ∈ cl (f '' (D ∩ U))) :
    ∃ T, C ⊆ T ∧ T ⊆ C ∪ R ∧ (∀ D ⊆ T, p ∈ cl (f '' D) → p ∈ cl (f '' (D ∩ U))) ∧ f '' R ⊆ cl (f '' T) := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨C, subset_rfl, Set.subset_union_left, hC, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨T, h1, h2, h3, h4⟩ := ih
    have h2' := h2.trans (Set.union_subset_union_right C (Set.subset_insert r R))
    by_cases hr : f r ∈ cl (f '' T)
    · exact ⟨T, h1, h2', h3, by rw [Set.image_insert_eq]; exact Set.insert_subset hr h4⟩
    refine ⟨insert r T, h1.trans (Set.subset_insert _ _), Set.insert_subset (.inr (.inl rfl)) h2',
      fun D hD hpD => ?_, ?_⟩
    · have hD' : D \ {r} ⊆ T := fun z hz => (hD hz.1).resolve_left hz.2
      by_cases hq : p ∈ cl (f '' (D \ {r}))
      · exact h.mono (Set.image_mono (Set.inter_subset_inter_left _ Set.sdiff_subset)) (h3 _ hD' hq)
      · have hi : p ∈ cl (insert (f r) (f '' (D \ {r}))) :=
          h.mono (by rw [← Set.image_insert_eq]; exact Set.image_mono (by simp)) hpD
        refine (hr ?_).elim
        rw [← h.idem]
        exact h.mono (Set.insert_subset (h.mono (Set.image_mono h1) hp) ((Set.image_mono hD').trans (h.ext _)))
          (hx _ _ _ hi hq)
    · rw [Set.image_insert_eq]
      exact Set.insert_subset (h.ext _ (Set.mem_image_of_mem f (Set.mem_insert _ _)))
        (h4.trans (h.mono (Set.image_mono (Set.subset_insert _ _))))

theorem certain_iff (h : IsConsequence cl) (hx : Exchange cl) (hS : Course op N S) (h₀ : p ∈ cl (f '' S 0)) :
    (∀ n < N, ∀ S', Course op (n + 1) S' → S' 0 = S 0 → (∀ k ≤ n, cl (f '' S' k) = cl (f '' S k)) →
      p ∈ cl (f '' S' (n + 1))) ↔ p ∈ cl (f '' undeleted op N (S 0)) := by
  constructor
  · intro hsafe
    rw [course_iff] at hS
    -- a course with the same readings on which `p` follows from items only through those never to be deleted
    have shadow : ∀ n ≤ N, ∃ S', Course op n S' ∧ S' 0 = S 0 ∧
        (∀ k ≤ n, S' k ⊆ S k ∧ cl (f '' S' k) = cl (f '' S k)) ∧ (S n \ S' n).Finite ∧ p ∈ cl (f '' S' n) ∧
          ∀ D ⊆ S' n, p ∈ cl (f '' D) → p ∈ cl (f '' (D ∩ undeleted op n (S 0))) := by
      intro n hn
      induction n with
      | zero =>
        exact ⟨S, fun k hk => by omega, rfl, fun k _ => ⟨subset_rfl, rfl⟩, by simp, h₀,
          fun D hD hr => h.mono (Set.image_mono (t := D ∩ undeleted op 0 (S 0)) fun i hi =>
            ⟨hi, hD hi, fun k hk => by omega⟩) hr⟩
      | succ n ih =>
        obtain ⟨S', h1, h2, h3, hfin, h4, h5⟩ := ih (by omega)
        rw [course_iff] at h1
        -- a deletion is made and an addition fails
        obtain ⟨C, hC⟩ : ∃ C, C = {i ∈ S' n | op n ≠ (false, i)} := ⟨_, rfl⟩
        have hCr : p ∈ cl (f '' C) := by
          have := hsafe n (by omega) (fun k => if k ≤ n then S' k else C) (course_iff.2 fun k hk i => ?_)
            (by simpa using h2) fun k hk => by simpa [hk] using (h3 k hk).2
          · simpa using this
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
            · simpa only [ite_eq_left hk.le, ite_eq_left (Nat.succ_le_of_lt hk)] using h1 k hk i
            · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, hC, Set.mem_ofPred_eq]
              tauto
        have hCI : ∀ D ⊆ C, p ∈ cl (f '' D) → p ∈ cl (f '' (D ∩ undeleted op (n + 1) (S 0))) := by
          intro D hD hr
          refine h.mono (Set.image_mono ?_) (h5 D (hD.trans (hC ▸ Set.sep_subset _ _)) hr)
          rintro i ⟨hi, hi0, hin⟩
          refine ⟨hi, hi0, fun k hk => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · exact hin k hk
          · have := hD hi
            rw [hC] at this
            exact this.2
        have hCS : C ⊆ S (n + 1) := by
          intro i hi
          rw [hC] at hi
          exact ((hS n (by omega) i).1 ((h3 n le_rfl).1 hi.1)).resolve_right hi.2
        have hCf : (S (n + 1) \ C).Finite := by
          refine (hfin.union (Set.finite_singleton (op n).2)).subset ?_
          rintro i ⟨hi, hiC⟩
          by_cases ho : (op n).2 = i
          · exact .inr ho.symm
          · have hne (b : Bool) : op n ≠ (b, i) := fun e => ho (by rw [e])
            refine .inl ⟨((hS n (by omega) i).2 hi).resolve_right (hne _), fun hi' => hiC ?_⟩
            rw [hC]
            exact ⟨hi', hne _⟩
        obtain ⟨T, hT1, hT2, hT3, hT4⟩ := exists_extension h hx hCf hCr hCI
        rw [Set.union_sdiff_cancel hCS] at hT2
        have hTS : cl (f '' T) = cl (f '' S (n + 1)) := by
          refine (h.mono (Set.image_mono hT2)).antisymm ?_
          rw [← h.idem (f '' T)]
          refine h.mono ?_
          rintro _ ⟨i, hi, rfl⟩
          by_cases hiC : i ∈ C
          · exact h.ext _ ⟨i, hT1 hiC, rfl⟩
          · exact hT4 ⟨i, ⟨hi, hiC⟩, rfl⟩
        refine ⟨fun k => if k ≤ n then S' k ∪ {i ∈ T | ∀ j, k ≤ j → j ≤ n + 1 → i ∈ S j} else T,
          course_iff.2 ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk i
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · simp only [ite_eq_left hk.le, ite_eq_left (Nat.succ_le_of_lt hk)]
            constructor
            · rintro (hi | ⟨hi, hj⟩)
              · exact ((h1 k hk i).1 hi).imp_left .inl
              · exact .inl (.inr ⟨hi, fun j hj1 => hj j (by omega)⟩)
            · rintro (hi | ⟨hi, hj⟩)
              · exact ((h1 k hk i).2 hi).imp_left .inl
              · refine ((hS k (by omega) i).2 (hj (k + 1) le_rfl (by omega))).imp_left fun hk' =>
                  .inr ⟨hi, fun j hj1 hj2 => ?_⟩
                rcases hj1.eq_or_lt with rfl | h
                · exact hk'
                · exact hj j h hj2
          · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
            constructor
            · rintro (hi | ⟨hi, -⟩)
              · by_cases h : op k = (false, i)
                · exact .inr h
                · exact .inl (hT1 (hC ▸ ⟨hi, h⟩))
              · exact .inl hi
            · intro hi
              refine ((hS k (by omega) i).2 (hT2 hi)).imp_left fun hn => .inr ⟨hi, fun j hj1 hj2 => ?_⟩
              obtain rfl | rfl : j = k ∨ j = k + 1 := by omega
              · exact hn
              · exact hT2 hi
        · beta_reduce
          rw [ite_eq_left (Nat.zero_le n), h2]
          exact Set.union_eq_left.2 fun i hi => hi.2 0 le_rfl (Nat.zero_le _)
        · intro k hk
          by_cases hkn : k ≤ n
          · simp only [ite_eq_left hkn]
            have sub := Set.union_subset (h3 k hkn).1
              fun i (hi : i ∈ {i ∈ T | ∀ j, k ≤ j → j ≤ n + 1 → i ∈ S j}) => hi.2 k le_rfl hk
            exact ⟨sub, (h.mono (Set.image_mono sub)).antisymm
              ((h3 k hkn).2 ▸ h.mono (Set.image_mono Set.subset_union_left))⟩
          · obtain rfl : k = n + 1 := by omega
            simp only [ite_eq_right hkn]
            exact ⟨hT2, hTS⟩
        · simpa using hCf.subset (Set.sdiff_subset_sdiff_right hT1)
        · simpa using h.mono (Set.image_mono hT1) hCr
        · simpa using hT3
    obtain ⟨S', -, -, -, -, h4, h5⟩ := shadow N le_rfl
    exact h.mono (Set.image_mono Set.inter_subset_right) (h5 _ subset_rfl h4)
  · intro hp n hn S' hS' h0 _
    have hsub : undeleted op N (S 0) ⊆ undeleted op (n + 1) (S' 0) := by
      rintro i ⟨hi, hk⟩
      exact ⟨h0 ▸ hi, fun k hkn => hk k (by omega)⟩
    exact h.mono (Set.image_mono (hsub.trans hS'.undeleted_subset)) hp

theorem findable_iff (h : IsConsequence cl) {e : ι} :
    (∃ op n, (∃ k < n, ∃ b, op k = (b, e) ∧ (b = true ↔ e ∉ A)) ∧
      (∀ m < n, ∀ S, Course op (m + 1) S → S 0 = A → (∀ k ≤ m, cl (f '' S k) = cl (f '' A)) →
        p ∈ cl (f '' S (m + 1))) ∧
      ∀ S, Course op n S → S 0 = A → (∀ k ≤ n, cl (f '' S k) = cl (f '' A)) → (e ∈ S n ↔ e ∈ A)) ↔
        p ∈ cl (f '' (A \ {e})) ∧ f e ∉ cl (f '' (A \ {e})) := by
  constructor
  · rintro ⟨op, n, ⟨k, hk, b, hop, hb⟩, hsafe, hknown⟩
    -- all edits fail except the one of `e`
    have hc (n : ℕ) : Course op n fun j => if j ≤ k then A else edit A (b, e) := by
      intro j _
      beta_reduce
      rcases lt_trichotomy j k with h | rfl | h
      · exact .inl (by rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)])
      · exact .inr (by rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _), hop])
      · exact .inl (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    constructor
    · by_cases heA : e ∈ A
      · obtain rfl : b = false := by simpa [heA] using hb
        simpa [edit] using hsafe k hk _ (hc _) (by simp) fun j hj => by simp [hj]
      · rw [Set.sdiff_singleton_eq_self heA]
        exact hsafe 0 (by omega) (fun _ => A) (fun _ _ => .inl rfl) rfl fun _ _ => rfl
    · intro he
      have same {F : Set ι} (h1 : A \ {e} ⊆ F) (h2 : F ⊆ insert e A) : cl (f '' F) = cl (f '' (A \ {e})) := by
        refine Set.Subset.antisymm ?_ (h.mono (Set.image_mono h1))
        rw [← h.idem (f '' (A \ {e}))]
        refine h.mono ?_
        rintro _ ⟨i, hi, rfl⟩
        by_cases hie : i = e
        · exact hie ▸ he
        · exact h.ext _ ⟨i, ⟨(h2 hi).resolve_left hie, hie⟩, rfl⟩
      have hF : cl (f '' edit A (b, e)) = cl (f '' A) := by
        refine (same (fun i hi => mem_edit.2 (.inr ⟨hi.2, hi.1⟩)) fun i hi => ?_).trans
          (same Set.sdiff_subset (Set.subset_insert _ _)).symm
        exact (mem_edit.1 hi).imp And.left And.right
      have := hknown _ (hc n) (by simp) fun j _ => by
        split_ifs
        exacts [rfl, hF]
      simp only [ite_eq_right (not_le.2 hk), mem_edit] at this
      simp [hb] at this
  · rintro ⟨hp, he⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, b = true ↔ e ∉ A := by
      by_cases h : e ∈ A
      exacts [⟨false, by simpa using h⟩, ⟨true, by simpa using h⟩]
    refine ⟨fun _ => (b, e), 1, ⟨0, one_pos, b, rfl, hb⟩, fun m hm S hS h0 _ => ?_, fun S hS h0 hj => ?_⟩
    · obtain rfl : m = 0 := by omega
      refine h.mono (Set.image_mono fun i hi => ?_) hp
      rcases hS 0 one_pos with h1 | h1 <;> rw [h1, h0]
      exacts [hi.1, mem_edit.2 (.inr ⟨hi.2, hi.1⟩)]
    · rcases hS 0 one_pos with h1 | h1 <;> rw [zero_add, h0] at h1
      · rw [h1]
      have hj := hj 1 le_rfl
      rw [h1] at hj
      by_cases heA : e ∈ A
      · obtain rfl : b = false := by simpa [heA] using hb
        exact (he (hj ▸ h.ext _ ⟨e, heA, rfl⟩ : f e ∈ cl (f '' edit A (false, e)))).elim
      · obtain rfl : b = true := hb.2 heA
        rw [Set.sdiff_singleton_eq_self heA, ← hj] at he
        exact (he (h.ext _ ⟨e, by simp [edit], rfl⟩)).elim

/-! ## Edges of a graph -/

open SimpleGraph in
theorem mk_mem_symCl_iff_reachable {V : Type*} {B : Set (Sym2 V)} {u v : V} :
    s(u, v) ∈ Ident.symCl B ↔ (fromEdgeSet B).Reachable u v := by
  rw [Ident.mk_mem_symCl]
  constructor
  · refine fun h => (reachable_is_equivalence _).eqvGen_iff.1 (Relation.EqvGen.mono (fun x y hxy => ?_) _ _ h)
    by_cases e : x = y
    · exact e ▸ .refl _
    · exact Adj.reachable ((fromEdgeSet_adj B).2 ⟨hxy, e⟩)
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact .trans _ _ _ (.rel _ _ ((fromEdgeSet_adj B).1 h).1) ih

namespace Limits.NoExchange

/-- Add `1`, then delete `0`. -/
def move (k : ℕ) : Bool × Fin 2 := if k = 0 then (true, 1) else (false, 0)

theorem certain : ∃ S : ℕ → Set (Fin 2), Course move 2 S ∧ (0 : Fin 2) ∈ (lowerClosure (S 0) : Set (Fin 2)) ∧
    (∀ n < 2, ∀ S', Course move (n + 1) S' → S' 0 = S 0 →
      (∀ k ≤ n, (lowerClosure (S' k) : Set (Fin 2)) = lowerClosure (S k)) →
        (0 : Fin 2) ∈ (lowerClosure (S' (n + 1)) : Set (Fin 2))) ∧
      (0 : Fin 2) ∉ (lowerClosure (undeleted move 2 (S 0)) : Set (Fin 2)) := by
  have bot {A : Set (Fin 2)} {i : Fin 2} (h : i ∈ A) : (0 : Fin 2) ∈ (lowerClosure A : Set (Fin 2)) :=
    ⟨i, h, Fin.zero_le i⟩
  refine ⟨fun k => if k = 0 then {0} else if k = 1 then {0, 1} else {1}, ?_, bot (i := 0) (by simp), ?_, ?_⟩
  · intro k hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals
      refine .inr ?_
      ext i
      fin_cases i <;> simp [move, mem_edit]
  · intro n hn S' hS' h0 hk
    rw [course_iff] at hS'
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact bot (((hS' 0 (by omega) 0).1 (by simp [h0])).resolve_right (by simp [move]))
    · -- the reading shows that `1` was added
      have h1 : (1 : Fin 2) ∈ S' 1 := by
        obtain ⟨i, hi, h1i⟩ : (1 : Fin 2) ∈ (lowerClosure (S' 1) : Set (Fin 2)) :=
          hk 1 le_rfl ▸ ⟨1, by simp, le_rfl⟩
        obtain rfl : i = 1 := le_antisymm (Fin.le_last i) h1i
        exact hi
      exact bot (((hS' 1 (by omega) 1).1 h1).resolve_right (by simp [move]))
  · rintro ⟨i, ⟨hi, hd⟩, -⟩
    obtain rfl : i = 0 := by simpa using hi
    exact hd 1 (by omega) rfl

end Limits.NoExchange

end Cascade.Dynamics.FutureEquivalence.FailingEdits
