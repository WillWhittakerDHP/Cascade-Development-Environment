import CascadeMemory.Histories.Edits.MissingInformation

/-!
# Limits of the statements about missing information

Counterexamples and exact conditions for `Histories/Edits/MissingInformation.lean`.

* The equivalences `Examples.MissingA2.silence_settles_iff` and `Examples.MissingA2.silent_eq_unperformed_on_iff` about
  a silent detector hold for the family of all histories.  Under a prior each direction that uses it fails: silence can
  settle "nothing in `S`" without `S ⊆ Cov` (`settles_without_cover`), and `S ∩ Cov = ∅` is neither sufficient
  (`disjoint_not_untested`) nor necessary (`untested_without_disjoint`) for `S` to be left as if untested.
* Correcting a supplied law need not reopen (`law_correction_conservative`), and correcting a reply that supplies the
  law need not change the family (`interpretive_correction_inert`;
  `ExactConditions.interp_correction_unchanged_iff` gives the exact condition).  When the reply's content is
  the same on `Γ` before and after, a correction changes the family only if the law depends on the reply, and that is
  not sufficient.
* On the joint carrier of laws and situations a correction of the law moves from one slice to another, which on a
  nonempty `Γ` reopens (`correction_is_slice_change`); the slice at a law carries the fields under that law
  (`field_slice`).
* Re-admission gives the same status whether or not the outcome had been withdrawn (`readmit_forgets`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.Limits.MissingInformation

open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

/-! ## Re-admission forgets the withdrawal -/

theorem readmit_forgets {O : Type} (o : O) :
    Examples.MissingA1.Status.readmit (Examples.MissingA1.Status.withdrawn o) =
        Examples.MissingA1.Status.readmit (Examples.MissingA1.Status.standing o) ∧
      Examples.MissingA1.Status.withdrawn o ≠ Examples.MissingA1.Status.standing o :=
  ⟨rfl, fun h => by cases h⟩

/-! ## A silent detector under a prior -/

/-- A prior in which an event at `false` occurs only together with one at `true`. -/
def corrPrior : Set (Set Bool) := {h | h = ∅ ∨ h = Set.univ}

theorem corr_silent : corrPrior ∩ Examples.MissingA2.silentExact ({true} : Set Bool) = {∅} := by
  ext h
  simp only [corrPrior, Examples.MissingA2.silentExact, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h2⟩
    · rfl
    · exfalso
      have : true ∈ (Set.univ ∩ ({true} : Set Bool)) := ⟨trivial, rfl⟩
      rw [h2] at this; exact this
  · rintro rfl; exact ⟨Or.inl rfl, Set.empty_inter _⟩

theorem settles_without_cover :
    (∀ h ∈ corrPrior ∩ Examples.MissingA2.silentExact ({true} : Set Bool),
        ∀ t ∈ ({false} : Set Bool), t ∉ h) ∧
      ¬ ({false} : Set Bool) ⊆ {true} := by
  refine ⟨?_, fun h => by simpa using h (Set.mem_singleton false)⟩
  rw [corr_silent]
  rintro h rfl t - ht
  exact ht

theorem disjoint_not_untested :
    ({false} : Set Bool) ∩ {true} = ∅ ∧
      (· ∩ ({false} : Set Bool)) '' (corrPrior ∩ Examples.MissingA2.silentExact ({true} : Set Bool)) ≠
        (· ∩ ({false} : Set Bool)) '' corrPrior := by
  refine ⟨by ext t; cases t <;> simp, ?_⟩
  rw [corr_silent]
  intro h
  have hm : ({false} : Set Bool) ∈ (· ∩ ({false} : Set Bool)) '' corrPrior :=
    ⟨Set.univ, Or.inr rfl, Set.univ_inter _⟩
  rw [← h] at hm
  obtain ⟨k, hk, hke⟩ := hm
  rw [Set.mem_singleton_iff] at hk
  subst hk
  have hke' : (∅ : Set Bool) ∩ {false} = {false} := hke
  have : false ∈ (∅ : Set Bool) ∩ {false} := by rw [hke']; rfl
  exact this.1

theorem untested_without_disjoint :
    ({true} : Set Bool) ∩ {true} ≠ ∅ ∧
      (· ∩ ({true} : Set Bool)) '' ({∅} ∩ Examples.MissingA2.silentExact ({true} : Set Bool)) =
        (· ∩ ({true} : Set Bool)) '' ({∅} : Set (Set Bool)) := by
  refine ⟨fun h => by simpa using congrArg (true ∈ ·) h, ?_⟩
  congr 1
  ext h
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Examples.MissingA2.silentExact, Set.mem_ofPred_eq]
  constructor
  · exact fun h' => h'.1
  · rintro rfl; exact ⟨rfl, Set.empty_inter _⟩

/-! ## Correcting a law -/

/-- Two different reading laws with the same preimage of the recorded result. -/
def lawOpt : Bool → Bool → Option Bool
  | false, m => some m
  | true, m => if m then some true else none

theorem law_correction_conservative :
    lawOpt false ≠ lawOpt true ∧
      Conservative (Examples.MissingA3.supplied (Set.univ : Set Bool) lawOpt (some true) false)
        (Examples.MissingA3.supplied (Set.univ : Set Bool) lawOpt (some true) true) id := by
  refine ⟨fun h => by simpa [lawOpt] using congrFun h false, ?_⟩
  show id '' _ = _
  rw [Set.image_id]
  ext m
  cases m <;> simp [Examples.MissingA3.supplied, restrict, lawOpt]

/-- The slice of the joint carrier at law `σ`. -/
def slice {Λ M : Type} (Γ : Set M) (σ : Λ) : Set (Λ × M) :=
  restrict ((Set.univ : Set Λ) ×ˢ Γ) (fun p => p.1 = σ)

theorem field_slice {Λ M A : Type} (Γ : Set M) (read : Λ → M → A) (σ : Λ) :
    Field (slice Γ σ) (fun p => read p.1 p.2) = Field Γ (read σ) := by
  ext a
  simp only [Field.mem_iff, slice, restrict, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨l, m⟩, ⟨hm, rfl⟩, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨(σ, m), ⟨hm, rfl⟩, rfl⟩

theorem correction_is_slice_change {Λ M : Type} (Γ : Set M) (hΓ : Γ.Nonempty) (σ σ' : Λ)
    (hne : σ ≠ σ') :
    Restricting ((Set.univ : Set Λ) ×ˢ Γ) (slice Γ σ) id ∧
      Restricting ((Set.univ : Set Λ) ×ˢ Γ) (slice Γ σ') id ∧
      Reopening (slice Γ σ) (slice Γ σ') id := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hp.1
  · rintro _ ⟨p, hp, rfl⟩; exact hp.1
  · intro h
    obtain ⟨m, hm⟩ := hΓ
    have := h ⟨(σ', m), ⟨⟨trivial, hm⟩, rfl⟩, rfl⟩
    exact hne this.2.symm

/-! ## Correcting a reply that supplies the law -/

theorem interpretive_correction_inert :
    (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m) false ≠
        (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m) true ∧
      Examples.MissingB1.famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m)
          ((⟨false, (), some true⟩ : Examples.MissingB1.Occasion Bool Unit (Option Bool)).correct true) =
        Examples.MissingB1.famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m)
          (⟨false, (), some true⟩ : Examples.MissingB1.Occasion Bool Unit (Option Bool)) := by
  refine ⟨fun h => by simpa [lawOpt] using congrFun (congrFun h ()) false, ?_⟩
  ext m
  cases m <;> simp [Examples.MissingB1.famOccI, restrict, lawOpt, Examples.MissingB1.Occasion.correct]

end Cascade.Histories.Edits.Limits.MissingInformation
