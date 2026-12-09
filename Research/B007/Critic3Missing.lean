import Research.B007.Missing

/-!
# B007 critic-3 · witnesses against the stated scope of `B007.Missing`

Nothing here is adopted.  Each block names the claim it narrows.
-/

set_option autoImplicit false

namespace B007.Critic3

open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation
open B007.Missing

/-! ## A1: the "record-only act" quantifier carries no content -/

/-- For ANY fixed object `x` (not only the not-performed record), an act sending `x` to the
performed family of the actual outcome exists iff `out` is constant on `Γ`.  So
`A1.notPerformed_uniform_iff` says only that the (i) record does not vary with the situation. -/
theorem fixed_input_uniform_iff {M O X : Type} (Γ : Set M) (out : M → O) (x : X) :
    (∃ act : X → Set M, ∀ m ∈ Γ, act x = restrict Γ (fun m' => out m' = out m)) ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, out m = out m' := by
  constructor
  · rintro ⟨act, h⟩ m hm m' hm'
    have hx : m ∈ restrict Γ (fun y => out y = out m) := ⟨hm, rfl⟩
    rw [← h m hm, h m' hm'] at hx
    exact hx.2
  · intro h
    refine ⟨fun _ => Γ, fun m hm => ?_⟩
    ext y
    exact ⟨fun hy => ⟨hy, h y hy m hm⟩, fun hy => hy.1⟩

/-- A1 single-status encoding: re-admission forgets that a withdrawal happened, so
"was it ever withdrawn?" is not a function of the post-readmission status.  The joint-carrier
equality `A1.readmit_withdrawn` (readmitted = never-withdrawn) rests on this forgetting. -/
theorem readmit_forgets {O : Type} (o : O) :
    A1.Status.readmit (A1.Status.withdrawn o) = A1.Status.readmit (A1.Status.standing o) ∧
      A1.Status.withdrawn o ≠ A1.Status.standing o :=
  ⟨rfl, fun h => by cases h⟩

/-! ## A2: both iffs need `Γ` = all histories -/

/-- A prior in which an event at `false` occurs only together with one at `true`. -/
def corrPrior : Set (Set Bool) := {h | h = ∅ ∨ h = Set.univ}

theorem corr_silent : corrPrior ∩ A2.silentExact ({true} : Set Bool) = {∅} := by
  ext h
  simp only [corrPrior, A2.silentExact, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h2⟩
    · rfl
    · exfalso
      have : true ∈ (Set.univ ∩ ({true} : Set Bool)) := ⟨trivial, rfl⟩
      rw [h2] at this; exact this
  · rintro rfl; exact ⟨Or.inl rfl, Set.empty_inter _⟩

/-- **Under a prior, silence settles "nothing in `S`" without `S ⊆ Cov`** (necessity in
`A2.silence_settles_iff` fails off `Γ = univ`). -/
theorem settles_without_cover :
    (∀ h ∈ corrPrior ∩ A2.silentExact ({true} : Set Bool), ∀ t ∈ ({false} : Set Bool), t ∉ h) ∧
      ¬ ({false} : Set Bool) ⊆ {true} := by
  refine ⟨?_, fun h => by simpa using h (Set.mem_singleton false)⟩
  rw [corr_silent]
  rintro h rfl t - ht
  exact ht

/-- **Under a prior, `S ∩ Cov = ∅` does not leave `S` as if untested** (sufficiency in
`A2.silent_eq_unperformed_on_iff` fails off `Γ = univ`). -/
theorem disjoint_not_untested :
    ({false} : Set Bool) ∩ {true} = ∅ ∧
      (· ∩ ({false} : Set Bool)) '' (corrPrior ∩ A2.silentExact ({true} : Set Bool)) ≠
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

/-- And necessity of `S ∩ Cov = ∅` fails too: a prior that never has an event in `Cov`. -/
theorem untested_without_disjoint :
    ({true} : Set Bool) ∩ {true} ≠ ∅ ∧
      (· ∩ ({true} : Set Bool)) '' ({∅} ∩ A2.silentExact ({true} : Set Bool)) =
        (· ∩ ({true} : Set Bool)) '' ({∅} : Set (Set Bool)) := by
  refine ⟨fun h => by simpa using congrArg (true ∈ ·) h, ?_⟩
  congr 1
  ext h
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, A2.silentExact, Set.mem_ofPred_eq]
  constructor
  · exact fun h' => h'.1
  · rintro rfl; exact ⟨rfl, Set.empty_inter _⟩

/-! ## A3: correcting a law need not reopen; the bridge to the release -/

/-- Two different reading laws with the same preimage of the recorded result. -/
def lawOpt : Bool → Bool → Option Bool
  | false, m => some m
  | true, m => if m then some true else none

/-- **Correcting a supplied law can be conservative** (the laws differ, the supplied families
coincide): `A3.law_correction_reopens` is a witness, not a general law. -/
theorem law_correction_conservative :
    lawOpt false ≠ lawOpt true ∧
      Conservative (A3.supplied (Set.univ : Set Bool) lawOpt (some true) false)
        (A3.supplied (Set.univ : Set Bool) lawOpt (some true) true) id := by
  refine ⟨fun h => by simpa [lawOpt] using congrFun h false, ?_⟩
  show id '' _ = _
  rw [Set.image_id]
  ext m
  cases m <;> simp [A3.supplied, restrict, lawOpt]

/-- The slice of the joint carrier at law `σ`. -/
def slice {Λ M : Type} (Γ : Set M) (σ : Λ) : Set (Λ × M) :=
  restrict ((Set.univ : Set Λ) ×ˢ Γ) (fun p => p.1 = σ)

/-- **Bridge**: the release's per-meaning field `Field Γ (read σ)` is the joint field on the
slice at `σ`.  So the release's fixed-carrier representation and B007's joint carrier carry the
same fields. -/
theorem field_slice {Λ M A : Type} (Γ : Set M) (read : Λ → M → A) (σ : Λ) :
    Field (slice Γ σ) (fun p => read p.1 p.2) = Field Γ (read σ) := by
  ext a
  simp only [Field.mem_iff, slice, restrict, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨l, m⟩, ⟨hm, rfl⟩, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨(σ, m), ⟨hm, rfl⟩, rfl⟩

/-- **Exact relation**: on the joint carrier both slices restrict the pooled family, and moving
from one slice to another (a correction) reopens relative to the first, whenever `Γ` is
nonempty and the laws differ.  `meaning_change_not_restriction` is the field-level shadow of
this, via `field_slice`. -/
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

/-! ## B1: reply-dependence of the law is necessary, not sufficient, for reach -/

/-- **A reply-supplied law whose correction does not reach the result**: the laws differ, yet the
outcome's preimage is the same, so the family is unchanged. -/
theorem interpretive_correction_inert :
    (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m) false ≠
        (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m) true ∧
      B1.famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m)
          ((⟨false, (), some true⟩ : B1.Occasion Bool Unit (Option Bool)).correct true) =
        B1.famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m)
          (⟨false, (), some true⟩ : B1.Occasion Bool Unit (Option Bool)) := by
  refine ⟨fun h => by simpa [lawOpt] using congrFun (congrFun h ()) false, ?_⟩
  ext m
  cases m <;> simp [B1.famOccI, restrict, lawOpt, B1.Occasion.correct]

end B007.Critic3
