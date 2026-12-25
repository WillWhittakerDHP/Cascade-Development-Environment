import CascadeMemory.Language.Polarity.StrongKleene
import CascadeMemory.Language.Preservation.DepthAndVariables

/-!
# Which subsets of a finite family a class of formulas defines

Let `C` be a class of formulas closed under finite conjunction and disjunction, and let finitely many interpretations
be given, each with an assignment.  One formula of `C` holds at all of `P` and at none of `N` iff `C` is not carried
from any member of `P` to any member of `N` (`exists_formula_between_iff`).  So the subsets that `C` defines within the
family are those closed upward under `Carries C` (`definable_iff_upClosed`).

* For all formulas these are the unions of classes of agreement (`definable_iff_agree`).
* For the formulas of depth at most `n` in the variables `X` with quantifiers from `W`, over finite domains, a subset is
  defined iff each member is told from each non-member within `n` rounds (`definable_bounded_iff`).  So a defining
  formula needs no greater depth than the deepest of the formulas that separate the pairs.
* A pair of sets `T`, `F` is the truth set and falsity set of one formula, in the strong Kleene sense over partial
  extents, iff no strict or tolerant reading that `T` and `F` require passes to one that they exclude
  (`kleene_definable_iff`).  Over partial extents transfer is not symmetric, so a union of classes of agreement need
  not be definable (`OpenAtom.not_definable`).
-/

set_option autoImplicit false

namespace Cascade.Language.Definability

variable {σ : Signature} {K : Type} {D : K → Type}

theorem exists_between_iff {𝒰 : Set (Set K)} (h0 : ∅ ∈ 𝒰) (h1 : Set.univ ∈ 𝒰) (hi : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰)
    (hu : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰) {P N : Set K} (hP : P.Finite) (hN : N.Finite) :
    (∃ U ∈ 𝒰, P ⊆ U ∧ Disjoint U N) ↔ ∀ p ∈ P, ∀ q ∈ N, ∃ U ∈ 𝒰, p ∈ U ∧ q ∉ U := by
  constructor
  · rintro ⟨U, hU, h, h'⟩ p hp q hq
    exact ⟨U, hU, h hp, fun hq' => Set.disjoint_left.1 h' hq' hq⟩
  · intro h
    have one : ∀ p ∈ P, ∃ U ∈ 𝒰, p ∈ U ∧ Disjoint U N := by
      intro p hp
      replace h := h p hp
      clear hP
      induction N, hN using Set.Finite.induction_on with
      | empty => exact ⟨_, h1, trivial, Set.disjoint_empty _⟩
      | insert _ _ ih =>
        obtain ⟨U, hU, hpU, hd⟩ := ih fun q hq => h q (.inr hq)
        obtain ⟨V, hV, hpV, hq⟩ := h _ (.inl rfl)
        exact ⟨_, hi U hU V hV, ⟨hpU, hpV⟩, Set.disjoint_insert_right.2
          ⟨fun h => hq h.2, hd.mono_left Set.inter_subset_left⟩⟩
    clear h
    induction P, hP using Set.Finite.induction_on with
    | empty => exact ⟨_, h0, Set.empty_subset _, Set.empty_disjoint _⟩
    | insert _ _ ih =>
      obtain ⟨U, hU, hPU, hd⟩ := ih fun p hp => one p (.inr hp)
      obtain ⟨V, hV, hpV, hd'⟩ := one _ (.inl rfl)
      exact ⟨_, hu V hV U hU, Set.insert_subset (.inl hpV) (hPU.trans Set.subset_union_right),
        Set.disjoint_union_left.2 ⟨hd', hd⟩⟩

/-- The class contains the constants and is closed under conjunction and disjunction. -/
structure LatticeClosed (C : Set (Formula σ)) : Prop where
  tt : .tt ∈ C
  ff : .ff ∈ C
  and : ∀ φ ∈ C, ∀ ψ ∈ C, .and φ ψ ∈ C
  or : ∀ φ ∈ C, ∀ ψ ∈ C, .or φ ψ ∈ C

variable {C : Set (Formula σ)} {M : ∀ k, Interp σ (D k)} {ρ : ∀ k, Assign (D k)}

theorem exists_formula_between_iff (hC : LatticeClosed C) {P N : Set K} (hP : P.Finite) (hN : N.Finite) :
    (∃ φ ∈ C, (∀ p ∈ P, sat (M p) (ρ p) φ) ∧ ∀ q ∈ N, ¬ sat (M q) (ρ q) φ) ↔
      ∀ p ∈ P, ∀ q ∈ N, ¬ Carries C (M p) (ρ p) (M q) (ρ q) := by
  have key := exists_between_iff (𝒰 := (fun φ => {k | sat (M k) (ρ k) φ}) '' C) ⟨_, hC.ff, rfl⟩
    ⟨_, hC.tt, Set.eq_univ_of_forall fun _ => trivial⟩
    (by rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩; exact ⟨_, hC.and φ hφ ψ hψ, rfl⟩)
    (by rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩; exact ⟨_, hC.or φ hφ ψ hψ, rfl⟩) hP hN
  simp only [Set.exists_mem_image, Set.disjoint_right, Set.subset_def, Set.mem_setOf_eq] at key
  rw [key]
  simp [Carries]

theorem definable_iff_upClosed [Finite K] (hC : LatticeClosed C) (S : Set K) :
    (∃ φ ∈ C, ∀ k, sat (M k) (ρ k) φ ↔ k ∈ S) ↔
      ∀ k ∈ S, ∀ l, Carries C (M k) (ρ k) (M l) (ρ l) → l ∈ S := by
  have key := exists_formula_between_iff (M := M) (ρ := ρ) hC S.toFinite Sᶜ.toFinite
  have e (φ) : (∀ k, sat (M k) (ρ k) φ ↔ k ∈ S) ↔
      (∀ k ∈ S, sat (M k) (ρ k) φ) ∧ ∀ k ∈ Sᶜ, ¬ sat (M k) (ρ k) φ :=
    ⟨fun h => ⟨fun k => (h k).2, fun k hk hs => hk ((h k).1 hs)⟩,
      fun h k => ⟨fun hs => by_contra fun hk => h.2 k hk hs, h.1 k⟩⟩
  simp only [e, key]
  exact forall₂_congr fun k _ => forall_congr' fun l =>
    ⟨fun h hc => by_contra fun hl => h hl hc, fun h hl hc => hl (h hc)⟩

theorem definable_iff_agree [Finite K] (S : Set K) :
    (∃ φ, ∀ k, sat (M k) (ρ k) φ ↔ k ∈ S) ↔
      ∀ k ∈ S, ∀ l, (∀ φ, sat (M k) (ρ k) φ ↔ sat (M l) (ρ l) φ) → l ∈ S := by
  have key := definable_iff_upClosed (M := M) (ρ := ρ) (C := Set.univ)
    ⟨trivial, trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ S
  simp only [Set.mem_univ, true_and] at key
  rw [key]
  refine forall₂_congr fun k _ => forall_congr' fun l => imp_congr_left ⟨fun h φ => ?_, fun h φ _ => (h φ).1⟩
  exact ⟨h φ trivial, h.symm (C' := Set.univ) (fun _ _ => trivial) φ trivial⟩

theorem latticeClosed_withinVars {X : Set ℕ} {W : Set (ℕ × σ.sort)} {A B : Set σ.rel} :
    LatticeClosed (WithinVars X W A B) where
  tt := ⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, trivial⟩
  ff := ⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, trivial⟩
  and _ h _ h' := ⟨and_mem_polarized.2 ⟨h.1, h'.1⟩, h.2, h'.2⟩
  or φ h ψ h' := ⟨and_mem_polarized (φ := φ) (ψ := ψ).2 ⟨h.1, h'.1⟩, h.2, h'.2⟩

theorem latticeClosed_polarized {A B : Set σ.rel} : LatticeClosed (Polarized A B) :=
  withinVars_univ (A := A) (B := B) ▸ latticeClosed_withinVars

theorem latticeClosed_bounded {X : Set ℕ} {W : Set (ℕ × σ.sort)} {n : ℕ} {A B : Set σ.rel} :
    LatticeClosed (Bounded X W n A B) where
  tt := ⟨⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, trivial⟩, Nat.zero_le _⟩
  ff := ⟨⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, trivial⟩, Nat.zero_le _⟩
  and _ h _ h' := and_mem_bounded.2 ⟨h, h'⟩
  or φ h ψ h' := and_mem_bounded (φ := φ) (ψ := ψ).2 ⟨h, h'⟩

theorem definable_bounded_iff [Finite K] (hM : ∀ k s, ((M k).dom s).Finite) {X : Set ℕ}
    {W : Set (ℕ × σ.sort)} {n : ℕ} {A B : Set σ.rel} (S : Set K) :
    (∃ φ ∈ Bounded X W n A B, ∀ k, sat (M k) (ρ k) φ ↔ k ∈ S) ↔
      ∀ k ∈ S, ∀ l, Survives X W A B (M k) (M l) n (ρ k) (ρ l) → l ∈ S := by
  simp only [definable_iff_upClosed latticeClosed_bounded, carries_bounded_iff (hM _) (hM _)]

/-! ## Truth and falsity over partial extents -/

section Partial

variable (base : ∀ k, Interp σ (D k)) (lo up : ∀ k, σ.rel → List (D k) → Prop)

/-- The strict reading (`true`: the sentence is true) or the tolerant one (`false`: it is not false) at a member of the
family with known extents `lo` and possible extents `up`. -/
def Reads (p : Bool × K) (φ : Formula σ) : Prop :=
  if p.1 then splitSat (base p.2) (lo p.2) (up p.2) Assign.empty φ
  else splitSat (base p.2) (up p.2) (lo p.2) Assign.empty φ

/-- The readings that hold of a sentence true exactly on `T` and false exactly on `F`. -/
def required (T F : Set K) : Set (Bool × K) := {p | if p.1 then p.2 ∈ T else p.2 ∉ F}

theorem kleene_definable_iff [Finite K] (T F : Set K) :
    (∃ φ, (∀ k, splitSat (base k) (lo k) (up k) Assign.empty φ ↔ k ∈ T) ∧
        ∀ k, ¬ splitSat (base k) (up k) (lo k) Assign.empty φ ↔ k ∈ F) ↔
      ∀ p ∈ required T F, ∀ q, (∀ φ, Reads base lo up p φ → Reads base lo up q φ) → q ∈ required T F := by
  have key := exists_between_iff (𝒰 := Set.range fun φ => {p | Reads base lo up p φ})
    ⟨.ff, Set.eq_empty_of_forall_notMem fun p => by simp [Reads, splitSat]⟩
    ⟨.tt, Set.eq_univ_of_forall fun p => by simp [Reads, splitSat]⟩
    (by
      rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
      exact ⟨.and φ ψ, Set.ext fun ⟨b, k⟩ => by cases b <;> simp [Reads, splitSat]⟩)
    (by
      rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
      exact ⟨.or φ ψ, Set.ext fun ⟨b, k⟩ => by cases b <;> simp [Reads, splitSat]⟩)
    (required T F).toFinite (required T F)ᶜ.toFinite
  have e (φ) : ((∀ k, splitSat (base k) (lo k) (up k) Assign.empty φ ↔ k ∈ T) ∧
      ∀ k, ¬ splitSat (base k) (up k) (lo k) Assign.empty φ ↔ k ∈ F) ↔
      required T F ⊆ {p | Reads base lo up p φ} ∧ Disjoint {p | Reads base lo up p φ} (required T F)ᶜ := by
    rw [Set.disjoint_compl_right_iff_subset, ← Set.Subset.antisymm_iff, Set.ext_iff, Prod.forall, Bool.forall_bool]
    simp only [required, Reads, Set.mem_setOf_eq, if_true, Bool.false_eq_true, if_false]
    constructor
    · exact fun ⟨h, h'⟩ => ⟨fun k => not_iff_comm.1 (h' k), fun k => (h k).symm⟩
    · exact fun ⟨h, h'⟩ => ⟨fun k => (h' k).symm, fun k => not_iff_comm.2 (h k)⟩
  simp only [Set.exists_range_iff, ← e] at key
  rw [key]
  refine forall₂_congr fun p _ => forall_congr' fun q => ?_
  constructor
  · intro h hq
    by_contra hn
    obtain ⟨φ, h1, h2⟩ := h hn
    exact h2 (hq φ h1)
  · intro h hq
    by_contra hn
    push Not at hn
    exact hq (h hn)

end Partial

namespace OpenAtom

/-- One relation symbol without arguments. -/
def sig : Signature := ⟨Unit, Unit, fun _ => []⟩

/-- One element; the relation of this interpretation is not used. -/
def base (_ : Bool) : Interp sig Unit := ⟨fun _ => Set.univ, fun _ => none, fun _ _ => False⟩

/-- The atom is known at `true` only. -/
def lo (k : Bool) (_ : sig.rel) (_ : List Unit) : Prop := k = true

/-- The atom is possible at both members, so that it is open at `false`. -/
def up (_ : Bool) (_ : sig.rel) (_ : List Unit) : Prop := True

theorem distinguished : ∃ φ, splitSat (base true) (lo true) (up true) Assign.empty φ ∧
    ¬ splitSat (base false) (lo false) (up false) Assign.empty φ :=
  ⟨.rel () [], ⟨[], rfl, rfl⟩, fun ⟨_, _, h⟩ => Bool.false_ne_true h⟩

theorem not_definable : ¬ ∃ φ, ∀ k, splitSat (base k) (lo k) (up k) Assign.empty φ ↔ k = false := by
  rintro ⟨φ, h⟩
  exact Bool.noConfusion ((h true).1 (splitSat_mono (N := up false) (fun _ _ _ h => absurd h Bool.false_ne_true)
    (fun _ _ _ h => h) ((h false).2 rfl)))

end OpenAtom

end Cascade.Language.Definability
