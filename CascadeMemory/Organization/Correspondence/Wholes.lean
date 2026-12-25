import Cascade.Sufficiency
import Cascade.Answer.Field
import Cascade.Observation
import Organization.Incidence

/-!
# Identifying wholes: stability, recovery maps and families of correspondences

1. **Stability of a readout**: a coarse readout `g` is constant on the fibres of a fine subject `s` over an admitted
   family `Γ`.  This is `Cascade.Observation.Resolves Γ s g`.  It is equivalent to sufficiency of `s` for `g`
   (`Cascade.Sufficiency.SuffOn`; `Cascade.Observation.resolves_iff_factor`), to field transport along one map on every
   restriction, if `Y` is nonempty (`resolves_iff_field`), and to "on every restriction, determination of `s`
   gives determination of `g`" (`resolves_iff_restrict`).  The implication on the whole family alone is strictly weaker
   (`whole_family_not_stable`).
2. **Later answers**: a description `r` of the states in `Γ` supports every later answer exactly when states with equal
   descriptions agree on every later answer, if the type of answers is nonempty (`retained_supports_iff`).  Sets are
   recoverable from their intersections with `C` exactly when `C` is everything (`restore_iff_univ`).
3. **Recovery after adjoining a whole**: a retraction fixing old participants and wholes and preserving positive
   incidence exists iff an old fibre contains the new contents (`presRetraction_iff`); if it must also reflect
   incidence, iff an old fibre equals them (`reflRetraction_iff`).  Every such retraction is non-injective on wholes
   (`retraction_not_injective`).  If the pair law holds, adjoining breaks it exactly when some old whole contains two
   distinct members of the new contents (`adjoin_pairLaw_iff`).  If a retraction exists and the new contents have two
   members, the pair law fails after adjoining (`presRetraction_breaks_pairLaw`); the converse fails
   (`Limits.pairLaw_fails_without_retraction`).
4. **Pooling a family of correspondences**: a unary answer is preserved by the pooled relation iff it is preserved by
   each correspondence (`pres1_pooled_iff`); a binary answer iff it is preserved by every *mixed* pair
   (`pres2_pooled_iff`), which is strictly more than preservation by each correspondence (`swap_pooled_loses_equality`).
-/

namespace Cascade.Organization.Correspondence.Wholes

open Cascade
open Cascade.Observation (Resolves resolves_iff_factor)

section Stability

variable {Ω X Y : Type}

/-! That `g` is constant on the realized fibres of `s` over `Γ` is `Resolves Γ s g`.  With a grain map `π ω` that may
vary with the alternative, it is `Resolves Γ s (fun ω => π ω (s ω))`. -/

theorem resolves_iff_restrict {Γ : Set Ω} {s : Ω → X} {g : Ω → Y} :
    Resolves Γ s g ↔
      ∀ Δ ⊆ Γ, ∀ x, Answer.Field.Determined Δ s x → ∃ y, Answer.Field.Determined Δ g y := by
  constructor
  · rintro hst Δ hΔ x ⟨⟨m, hm⟩, hx⟩
    exact ⟨g m, ⟨m, hm⟩, fun m' hm' =>
      hst m' (hΔ hm') m (hΔ hm) ((hx m' hm').trans (hx m hm).symm)⟩
  · intro hr ω hω ω' hω' hs
    have hsub : ({ω, ω'} : Set Ω) ⊆ Γ := by
      intro m hm
      rcases hm with rfl | hm
      · exact hω
      · rw [Set.mem_singleton_iff] at hm; subst hm; exact hω'
    obtain ⟨y, -, hy⟩ := hr {ω, ω'} hsub (s ω) ⟨⟨ω, Or.inl rfl⟩, fun m hm => by
      rcases hm with rfl | hm
      · rfl
      · rw [Set.mem_singleton_iff] at hm; subst hm; exact hs.symm⟩
    exact (hy ω (Or.inl rfl)).trans (hy ω' (Or.inr rfl)).symm

theorem resolves_iff_field [Nonempty Y] {Γ : Set Ω} {s : Ω → X} {g : Ω → Y} :
    Resolves Γ s g ↔ ∃ h : X → Y, ∀ Δ ⊆ Γ, Answer.Field Δ g = h '' Answer.Field Δ s := by
  rw [resolves_iff_factor]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun Δ hΔ => ?_⟩
    show g '' Δ = h '' (s '' Δ)
    rw [Set.image_image]
    exact Set.image_congr (fun m hm => hh m (hΔ hm))
  · rintro ⟨h, hh⟩
    refine ⟨h, fun m hm => ?_⟩
    have e := hh {m} (Set.singleton_subset_iff.2 hm)
    have : g m ∈ Answer.Field ({m} : Set Ω) g := ⟨m, rfl, rfl⟩
    rw [e] at this
    obtain ⟨x, ⟨m', hm', rfl⟩, hx⟩ := this
    rw [Set.mem_singleton_iff] at hm'
    subst hm'
    exact hx.symm

theorem whole_family_not_stable :
    let s : Fin 3 → Bool := fun i => decide (i = 2)
    let g : Fin 3 → Bool := fun i => decide (i = 1)
    (∀ x, Answer.Field.Determined (Set.univ : Set (Fin 3)) s x →
        ∃ y, Answer.Field.Determined (Set.univ : Set (Fin 3)) g y) ∧
      ¬ Resolves (Set.univ : Set (Fin 3)) s g := by
  intro s g
  refine ⟨fun x ⟨_, hx⟩ => ?_, fun hst => ?_⟩
  · exact absurd ((hx 0 trivial).trans (hx 2 trivial).symm) (by decide)
  · exact absurd (hst 0 trivial 1 trivial (by decide)) (by decide)

theorem retained_supports_iff {S D O Q A : Type} [Nonempty A] (Γ : Set S) (r : S → D)
    (run : O → S → S) (ans : S → Q → A) :
    (∃ F : D → O → Q → A, ∀ σ ∈ Γ, ∀ o q, ans (run o σ) q = F (r σ) o q) ↔
      ∀ σ ∈ Γ, ∀ σ' ∈ Γ, r σ = r σ' → ∀ o q, ans (run o σ) q = ans (run o σ') q := by
  have key := resolves_iff_factor (Γ := Γ) (obs := r) (q := fun σ o q => ans (run o σ) q)
  constructor
  · rintro ⟨F, hF⟩
    have : Resolves Γ r (fun σ o q => ans (run o σ) q) :=
      key.2 ⟨F, fun σ hσ => funext fun o => funext fun q => hF σ hσ o q⟩
    intro σ hσ σ' hσ' hr o q
    exact congrFun (congrFun (this σ hσ σ' hσ' hr) o) q
  · intro h
    obtain ⟨F, hF⟩ := key.1 (fun σ hσ σ' hσ' hr => funext fun o => funext fun q => h σ hσ σ' hσ' hr o q)
    exact ⟨F, fun σ hσ o q => congrFun (congrFun (hF σ hσ) o) q⟩

theorem restore_iff_univ {X : Type} (C : Set X) :
    (∃ F : Set X → Set X, ∀ A, F (A ∩ C) = A) ↔ C = Set.univ :=
  ⟨fun ⟨F, hF⟩ => (hF C).symm.trans ((congrArg F (by simp)).trans (hF Set.univ)),
    fun h => ⟨id, fun A => by simp [h]⟩⟩

end Stability

section Recovery

variable {M W : Type}

open _root_.Organization.Incidence (fib)

/-! The contents of a whole `w` under the incidence `I` are its fibre `fib I w = {m | I m w}`
(`Organization.Incidence.fib`). -/

/-- Adjoin one fresh whole (`none`) with contents `S`, keeping every old incidence.  With `S = fib I U ∪ fib I V` this
is one reading of "`U` and `V` as a single whole"; the merge `JoinTranslation.push` is another, with different answers
(`AdjoinedWholeQuestions.separating_questions`). -/
def adjoin (I : M → W → Prop) (S : Set M) : M → Option W → Prop
  | m, none => m ∈ S
  | m, some w => I m w

/-- The pair law: two distinct participants lie together in at most one whole.  With participants as points and wholes
as lines this is the axiom of a partial linear space. -/
def PairLaw {M W : Type*} (I : M → W → Prop) : Prop :=
  ∀ a b u v, a ≠ b → I a u → I b u → I a v → I b v → u = v

/-- A retraction fixing every old participant and whole that preserves positive incidence. -/
def PresRetraction (I : M → W → Prop) (S : Set M) (r : Option W → W) : Prop :=
  (∀ w, r (some w) = w) ∧ ∀ m x, adjoin I S m x → I m (r x)

/-- A retraction fixing old objects that preserves and reflects incidence. -/
def ReflRetraction (I : M → W → Prop) (S : Set M) (r : Option W → W) : Prop :=
  (∀ w, r (some w) = w) ∧ ∀ m x, adjoin I S m x ↔ I m (r x)

theorem presRetraction_iff (I : M → W → Prop) (S : Set M) :
    (∃ r, PresRetraction I S r) ↔ ∃ w, S ⊆ fib I w := by
  constructor
  · rintro ⟨r, -, hr⟩
    exact ⟨r none, fun m hm => hr m none hm⟩
  · rintro ⟨w, hw⟩
    refine ⟨fun x => x.getD w, fun _ => rfl, fun m x hx => ?_⟩
    cases x with
    | none => exact hw hx
    | some v => exact hx

theorem reflRetraction_iff (I : M → W → Prop) (S : Set M) :
    (∃ r, ReflRetraction I S r) ↔ ∃ w, S = fib I w := by
  constructor
  · rintro ⟨r, -, hr⟩
    exact ⟨r none, Set.ext fun m => hr m none⟩
  · rintro ⟨w, hw⟩
    refine ⟨fun x => x.getD w, fun _ => rfl, fun m x => ?_⟩
    cases x with
    | none => show m ∈ S ↔ I m w; rw [hw]; rfl
    | some v => exact Iff.rfl

theorem retraction_not_injective (r : Option W → W)
    (hfix : ∀ w, r (some w) = w) : r none = r (some (r none)) ∧ (none : Option W) ≠ some (r none) :=
  ⟨(hfix _).symm, by simp⟩

theorem adjoin_pairLaw_iff (I : M → W → Prop) (S : Set M) (hI : PairLaw I) :
    PairLaw (adjoin I S) ↔
      ∀ a b w, a ≠ b → a ∈ S → b ∈ S → I a w → I b w → False := by
  constructor
  · intro h a b w hab ha hb hawI hbwI
    exact absurd (h a b none (some w) hab ha hb hawI hbwI) (by simp)
  · intro h a b u v hab hau hbu hav hbv
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some w => exact (h a b w hab hau hbu hav hbv).elim
    | some u =>
      cases v with
      | none => exact (h a b u hab hav hbv hau hbu).elim
      | some v => exact congrArg some (hI a b u v hab hau hbu hav hbv)

theorem adjoin_pairLaw_fails (I : M → W → Prop) (S : Set M) {a b : M} (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (w : W) (hw : S ⊆ fib I w) : ¬ PairLaw (adjoin I S) := by
  intro h
  exact absurd (h a b none (some w) hab ha hb (hw ha) (hw hb)) (by simp)

theorem presRetraction_breaks_pairLaw (I : M → W → Prop) (S : Set M) {a b : M} (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (h : ∃ r, PresRetraction I S r) : ¬ PairLaw (adjoin I S) := by
  obtain ⟨w, hw⟩ := (presRetraction_iff I S).1 h
  exact adjoin_pairLaw_fails I S hab ha hb w hw

theorem pairLaw_within_levels_nested : ∃ I : Fin 3 → Bool → Prop,
    (∀ ℓ, PairLaw fun m (w : {w : Bool // w = ℓ}) => I m w) ∧ fib I false ⊂ fib I true ∧
      ∃ a b, a ≠ b ∧ fib I false = {a, b} := by
  refine ⟨fun m w => w = true ∨ m ≠ 2, fun ℓ _ _ u v _ _ _ _ _ => Subtype.ext (u.2.trans v.2.symm), ?_, ?_⟩
  · refine ⟨fun _ _ => .inl rfl, fun h => ?_⟩
    have := h (show (2 : Fin 3) ∈ fib _ true from .inl rfl)
    simp [fib] at this
  · exact ⟨0, 1, by decide, by ext m; fin_cases m <;> simp [fib]⟩

end Recovery

section Pooling

variable {M N A : Type}

/-- The pooled relation: possible under some admitted correspondence. -/
def pooled (R : Set (M → N → Prop)) : M → N → Prop := fun x y => ∃ ρ ∈ R, ρ x y

/-- A correspondence preserves a unary answer. -/
def Pres1 {M N A : Type*} (ρ : M → N → Prop) (p : M → A) (q : N → A) : Prop :=
  ∀ x y, ρ x y → p x = q y

/-- Two correspondences, used for the two arguments, preserve a binary answer. -/
def Pres2 (ρ σ : M → N → Prop) (P : M → M → Prop) (Q : N → N → Prop) : Prop :=
  ∀ x x' y y', ρ x y → σ x' y' → (P x x' ↔ Q y y')

theorem pres1_pooled_iff (R : Set (M → N → Prop)) (p : M → A) (q : N → A) :
    Pres1 (pooled R) p q ↔ ∀ ρ ∈ R, Pres1 ρ p q := by
  constructor
  · intro h ρ hρ x y hxy; exact h x y ⟨ρ, hρ, hxy⟩
  · rintro h x y ⟨ρ, hρ, hxy⟩; exact h ρ hρ x y hxy

theorem pres2_pooled_iff (R : Set (M → N → Prop)) (P : M → M → Prop) (Q : N → N → Prop) :
    Pres2 (pooled R) (pooled R) P Q ↔ ∀ ρ ∈ R, ∀ σ ∈ R, Pres2 ρ σ P Q := by
  constructor
  · intro h ρ hρ σ hσ x x' y y' h1 h2; exact h x x' y y' ⟨ρ, hρ, h1⟩ ⟨σ, hσ, h2⟩
  · rintro h x x' y y' ⟨ρ, hρ, h1⟩ ⟨σ, hσ, h2⟩; exact h ρ hρ σ hσ x x' y y' h1 h2

theorem swap_pooled_loses_equality :
    let ρ : Bool → Bool → Prop := fun x y => y = x
    let σ : Bool → Bool → Prop := fun x y => y = !x
    Pres2 ρ ρ (· = ·) (· = ·) ∧ Pres2 σ σ (· = ·) (· = ·) ∧
      ¬ Pres2 (pooled {ρ, σ}) (pooled {ρ, σ}) (· = ·) (· = ·) := by
  intro ρ σ
  refine ⟨?_, ?_, fun h => ?_⟩
  · rintro x x' y y' rfl rfl; exact ⟨fun h => h ▸ rfl, fun h => h⟩
  · rintro x x' y y' rfl rfl
    constructor
    · intro h; rw [h]
    · intro h; cases x <;> cases x' <;> simp_all
  · have := (h false false false true ⟨ρ, Or.inl rfl, rfl⟩ ⟨σ, Or.inr rfl, rfl⟩).1 rfl
    exact absurd this (by decide)

theorem swap_pooled_pres1 {r s : Bool → A}
    (h : Pres1 (pooled {fun x y : Bool => y = x, fun x y => y = !x}) r s) : r false = r true :=
  (h false false ⟨_, .inl rfl, rfl⟩).trans (h true false ⟨_, .inr rfl, rfl⟩).symm

end Pooling

end Cascade.Organization.Correspondence.Wholes
