import Research.B020.BoundaryEdits

open Research.A008.Partner (ProfileEq profileEq_of_subset_unionClosure subset_unionClosure)


/-!
# B020 critic-1: probes of svq87cz7 (adequate interfaces; edits on hitting profiles)

1. `finer_preserves_not_performs`: for a saved profile on a family 𝒮 finer than 𝒯, answer
   preservation after every acceptance sequence does not give performability of the edits on 𝒮
   (pg9r8kkf §5's separation, instantiated in the hitting-profile setting).
2. `adequate_not_factors_empty`: the `[Nonempty X]` hypothesis of `B020.adequate_iff_factors` is
   needed for adequate ⇒ factors.
-/

namespace B020.Critic1

open B020

/-- Tests `{false}`; edits `{true}`; saved family `{false}, univ` (finer than the tests). -/
def 𝒯₀ : Set (Set Bool) := {{false}}
def 𝒜₀ : Set (Set Bool) := {{true}}
def 𝒮₀ : Set (Set Bool) := {{false}, Set.univ}

theorem close_sub : Close 𝒯₀ 𝒜₀ ⊆ ({{false}, ∅} : Set (Set Bool)) := by
  apply close_least
  · intro S hS
    simp only [𝒯₀, Set.mem_singleton_iff] at hS
    simp [hS]
  · intro S hS A hA
    simp only [𝒜₀, Set.mem_singleton_iff] at hA
    subst hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS ⊢
    right
    rcases hS with rfl | rfl
    · ext t; cases t <;> simp
    · simp

theorem finer : 𝒯₀ ⊆ 𝒮₀ := by
  intro S hS; simp only [𝒯₀, Set.mem_singleton_iff] at hS; simp [𝒮₀, hS]

theorem finer_preserves_not_performs :
    PreservesAnswers Unit 𝒯₀ 𝒜₀ 𝒮₀ ∧ ¬ PerformsEdits Unit 𝒜₀ 𝒮₀ := by
  constructor
  · intro L L' h w hw
    apply (profileEq_close_iff 𝒯₀ 𝒜₀ L L').2 ?_ w hw
    apply profileEq_of_subset_unionClosure _ h
    intro S hS
    have := close_sub hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl
    · exact subset_unionClosure _ (by simp [𝒮₀])
    · exact ⟨∅, Set.empty_subset _, Set.sUnion_empty.symm⟩
  · intro hP
    have hp : ProfileEq 𝒮₀ (fun (_ : Unit) (_ : Bool) => True) (fun _ t => t = false) := by
      intro u S hS
      simp only [𝒮₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
      rcases hS with rfl | rfl
      · exact ⟨fun _ => ⟨false, rfl, rfl⟩, fun _ => ⟨false, rfl, trivial⟩⟩
      · exact ⟨fun _ => ⟨false, trivial, rfl⟩, fun _ => ⟨false, trivial, trivial⟩⟩
    have := (hP _ _ hp {true} (by simp [𝒜₀]) () Set.univ (by simp [𝒮₀])).1
      ⟨true, trivial, trivial, rfl⟩
    obtain ⟨t, -, ht, htr⟩ := this
    rw [Set.mem_singleton_iff] at htr
    subst htr
    exact Bool.noConfusion ht

/-- With no left parts every interface is adequate, but nothing factors from a nonempty
interface type into the empty quotient. -/
theorem adequate_not_factors_empty :
    Adequate (fun (_ : Empty) (_ : Unit) => True) (fun _ _ => ()) (fun _ => ()) ∧
    ¬ ∃ f : Unit → Quotient (KSetoid (fun (_ : Empty) (_ : Unit) => True)
        (fun (_ : Empty) (_ : Unit) => ())),
      ∀ x, f ((fun (_ : Empty) => ()) x) = Quotient.mk _ x := by
  refine ⟨⟨fun _ _ => True, fun _ _ => (), fun x => x.elim, fun x => x.elim⟩, ?_⟩
  rintro ⟨f, -⟩
  exact (f ()).inductionOn (fun x => x.elim)

end B020.Critic1
