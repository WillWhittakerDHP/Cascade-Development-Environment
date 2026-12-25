import Cascade.Reference.Varying
import CascadeMemory.PartialClassification.Marginals.Basic

/-!
# Which families of suppliers an interval presents

In an interval of suppliers each open entry varies independently of the others.  A family of suppliers is the
family of an interval iff it is closed under mixing its members entry by entry and only finitely many entries hold in
some member (`exists_interval_iff`).  So no interval presents a family with exclusive alternatives, or with an entry
that may hold only if another does.

An interval together with a decidable condition on suppliers presents such a family without listing it.  That family
is also a declared listed one, of the tables of the interval that satisfy the condition
(`AtomInterval.listedWhere_denote`), admitted when every entry names a declared whole
(`AtomInterval.listedWhere_admitted`).  The evaluator of listed families is exact for it
(`Cascade.Supplied.runFamily_eq_semanticAnswerOver`).  When the constraints and the condition of an answer are oriented
and the conditions on suppliers are clauses, the extreme members decide that answer
(`AtomInterval.possibleAnsOver_iff_maximal`).
-/

set_option autoImplicit false

namespace Cascade.Reference
open PartialClassification.Marginals (MixClosed)

/-- The extent of a supplier, as a function on (key, bearer) entries. -/
def Atoms.entry (A : Atoms) : Key × ℕ → Prop := fun e => A.holds e.1 e.2

theorem exists_interval_iff {𝒜 : Set Atoms} : (∃ V : AtomInterval, V.family = 𝒜) ↔
    MixClosed (Atoms.entry '' 𝒜) ∧ {e | ∃ A ∈ 𝒜, A.entry e}.Finite := by
  classical
  constructor
  · rintro ⟨V, rfl⟩
    refine ⟨?_, V.possible.toFinset.finite_toSet.subset fun e ⟨A, hA, h⟩ => by simpa using hA.2 _ _ h⟩
    rintro _ _ z ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ h
    refine ⟨.ofHolds fun k b => z (k, b), ⟨fun e he => ?_, fun k b hz => ?_⟩, by funext e; simp [Atoms.entry]⟩
    · rw [Atoms.holds_ofHolds]
      obtain h | h := h e <;> rw [h]
      exacts [hA.1 e he, hB.1 e he]
    · rw [Atoms.holds_ofHolds] at hz
      obtain h | h := h (k, b) <;> rw [h] at hz
      exacts [hA.2 k b hz, hB.2 k b hz]
  · rintro ⟨hm, hfin⟩
    obtain rfl | hne := 𝒜.eq_empty_or_nonempty
    · exact ⟨⟨0, [(.constituent 0, 0)], []⟩, Set.eq_empty_of_forall_notMem fun A hA => by
        simpa using hA.2 _ _ (hA.1 _ (List.mem_singleton_self _))⟩
    have hk : {e | ∀ A ∈ 𝒜, A.entry e}.Finite := hfin.subset fun e h => ⟨_, hne.some_mem, h _ hne.some_mem⟩
    refine ⟨⟨0, hk.toFinset.toList, hfin.toFinset.toList⟩, Set.ext fun A => ⟨fun hA => ?_, fun hA => ⟨fun e he => ?_,
      fun k b h => by simpa using ⟨A, hA, h⟩⟩⟩⟩
    · -- a member that agrees with `A` on `s`, for growing `s`
      have key (s : Finset (Key × ℕ)) : ∃ B ∈ 𝒜, ∀ e ∈ s, B.entry e ↔ A.entry e := by
        induction s using Finset.induction_on with
        | empty => exact ⟨_, hne.some_mem, by simp⟩
        | insert e s _ ih =>
          obtain ⟨B, hB, hBs⟩ := ih
          obtain ⟨C, hC, hCe⟩ : ∃ C ∈ 𝒜, C.entry e ↔ A.entry e := by
            by_cases h : A.entry e
            · obtain ⟨C, hC, h'⟩ : ∃ C ∈ 𝒜, C.entry e := by simpa using hA.2 e.1 e.2 h
              exact ⟨C, hC, iff_of_true h' h⟩
            · by_contra! hc
              exact h (hA.1 e (by simpa [h] using hc))
          obtain ⟨M, hM, h⟩ := hm B.entry C.entry (Function.update B.entry e (C.entry e)) ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩
            fun i => by by_cases h : i = e <;> simp [h]
          refine ⟨M, hM, fun i hi => ?_⟩
          rw [h]
          by_cases hie : i = e
          · simpa [hie] using hCe
          · simpa [hie] using hBs i (Finset.mem_of_mem_insert_of_ne hi hie)
      obtain ⟨B, hB, h⟩ := key hfin.toFinset
      rwa [Atoms.ext_holds fun k b => ⟨fun h' => (h (k, b) (by simpa using hA.2 k b h')).2 h',
        fun h' => (h (k, b) (by simpa using ⟨B, hB, h'⟩)).1 h'⟩]
    · exact (show ∀ A ∈ 𝒜, A.entry e by simpa using he) A hA

namespace AtomInterval
variable {V : AtomInterval} (p : Atoms → Prop) [DecidablePred fun T : AtomTable => p T.toAtoms]

/-- The listed family of the tables of an interval whose suppliers satisfy `p`; empty if a known entry is not
possible. -/
def listedWhere (V : AtomInterval) (p : Atoms → Prop) [DecidablePred fun T : AtomTable => p T.toAtoms] :
    SupplierFamily :=
  .listed V.wholes
    (((Language.subsets V.openEntries).map fun S => ⟨V.wholes, V.known ++ S⟩).filter fun T =>
      (∀ e ∈ V.known, e ∈ V.possible) ∧ p T.toAtoms)

theorem listedWhere_admitted (hV : V.InVocabulary) : (V.listedWhere p).Admitted := by
  intro T hT
  obtain ⟨⟨S, hS, rfl⟩, -⟩ := by simpa only [listedWhere, List.mem_filter, List.mem_map] using hT
  refine ⟨rfl, fun e he => hV e ?_⟩
  simp only [List.mem_append] at he ⊢
  exact he.imp_right fun h => List.mem_of_mem_filter ((Language.sublist_of_mem_subsets hS).subset h)

theorem listedWhere_denote : (V.listedWhere p).denote = {A ∈ V.family | p A} := by
  classical
  ext A
  simp only [listedWhere, SupplierFamily.denote, List.mem_filter, List.mem_map, decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨⟨S, hS, rfl⟩, hV, hp⟩, rfl⟩
    refine ⟨⟨fun e he => ?_, fun k b h => ?_⟩, hp⟩
    · simp [AtomTable.toAtoms, he]
    · obtain h | h : (k, b) ∈ V.known ∨ (k, b) ∈ S := by simpa [AtomTable.toAtoms] using h
      exacts [hV _ h, List.mem_of_mem_filter ((Language.sublist_of_mem_subsets hS).subset h)]
  · rintro ⟨hA, hp⟩
    have e : A = (⟨V.wholes, V.known ++ V.openEntries.filter fun e => A.holds e.1 e.2⟩ : AtomTable).toAtoms := by
      refine Atoms.ext_holds fun k b => ?_
      have h1 := hA.1 (k, b)
      have h2 := hA.2 k b
      by_cases hk : (k, b) ∈ V.known <;> simp_all [AtomTable.toAtoms, openEntries]
    exact ⟨_, ⟨⟨_, Language.mem_subsets List.filter_sublist, rfl⟩, V.family_nonempty_iff.1 ⟨A, hA⟩, e ▸ hp⟩, e⟩

end AtomInterval

end Cascade.Reference
