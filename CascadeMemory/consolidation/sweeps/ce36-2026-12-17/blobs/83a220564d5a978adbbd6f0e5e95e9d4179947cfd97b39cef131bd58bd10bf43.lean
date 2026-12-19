import Cascade.Sufficiency
import Cascade.Answer.Field

/-!
# Identifying wholes: stability, recovery maps and families of correspondences

Three small exact results bearing on when a subject can be carried across a change.

1. **Stability of a readout** (`Stable`): a coarse readout `g` is constant on the fibres of a
   fine subject `s` over an admitted family `Γ`.  It is equivalent to sufficiency of `s` for `g`
   (`Cascade.Sufficiency.SuffOn`), to field transport along one map on every restriction, and to the
   restriction criterion "on every restriction, determination of `s` gives determination of `g`".
   The whole-family implication alone is strictly weaker.
2. **Recovery after adjoining a composite**: a retraction fixing old participants and wholes,
   preserving positive incidence, exists iff an old fibre contains the new contents; if it must also
   reflect incidence, iff an old fibre *equals* them.  Every such retraction is non-injective on
   wholes, and the pair law fails after adjoining whenever the new contents have two members.
3. **Pooling a family of correspondences**: unary label agreement survives pooling the family into
   one relation; binary (relational) answers under the pooled relation are exactly those preserved
   under every *mixed* pair of admitted correspondences, strictly more demanding than preservation
   under each correspondence.
-/

namespace CascadeResearch.Wholes

open Cascade

section Stability

variable {Ω X Y : Type}

/-- The readout `g` is constant on the realized fibres of the subject `s` over `Γ`. -/
def Stable (Γ : Set Ω) (s : Ω → X) (g : Ω → Y) : Prop :=
  ∀ ω ∈ Γ, ∀ ω' ∈ Γ, s ω = s ω' → g ω = g ω'

/-- The original form: a grain map `π ω` that may vary with the alternative, applied to the subject. -/
def StableVarying (Γ : Set Ω) (π : Ω → X → Y) (s : Ω → X) : Prop :=
  ∀ ω ∈ Γ, ∀ ω' ∈ Γ, s ω = s ω' → π ω (s ω) = π ω' (s ω')

theorem stableVarying_iff (Γ : Set Ω) (π : Ω → X → Y) (s : Ω → X) :
    StableVarying Γ π s ↔ Stable Γ s (fun ω => π ω (s ω)) := Iff.rfl

/-- Stability is sufficiency: the readout factors through the subject on the family. -/
theorem stable_iff_suffOn [Nonempty Y] {Γ : Set Ω} {s : Ω → X} {g : Ω → Y} :
    Stable Γ s g ↔ ∃ h : X → Y, Sufficiency.SuffOn Γ g s h := by
  classical
  constructor
  · intro hst
    refine ⟨fun x => if hx : ∃ ω ∈ Γ, s ω = x then g (Classical.choose hx)
      else Classical.arbitrary Y, fun m hm => ?_⟩
    have hx : ∃ ω ∈ Γ, s ω = s m := ⟨m, hm, rfl⟩
    show g m = dite _ _ _
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    obtain ⟨hω, hs⟩ := Classical.choose_spec hx
    exact hst m hm _ hω hs.symm
  · rintro ⟨h, hh⟩ ω hω ω' hω' hs
    rw [hh ω hω, hh ω' hω', hs]

/-- Stability is the restriction criterion: on every restriction of the family, determination of
the subject yields determination of the readout.  Two-point restrictions suffice. -/
theorem stable_iff_restrict {Γ : Set Ω} {s : Ω → X} {g : Ω → Y} :
    Stable Γ s g ↔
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

/-- Stability is field transport along one map on every restriction. -/
theorem stable_iff_field [Nonempty Y] {Γ : Set Ω} {s : Ω → X} {g : Ω → Y} :
    Stable Γ s g ↔ ∃ h : X → Y, ∀ Δ ⊆ Γ, Answer.Field Δ g = h '' Answer.Field Δ s := by
  rw [stable_iff_suffOn]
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

/-- The whole-family implication does not force stability: with three alternatives the subject is
undetermined on the whole family, so the implication holds vacuously, yet the readout differs on
one fibre of the subject. -/
theorem whole_family_not_stable :
    let s : Fin 3 → Bool := fun i => decide (i = 2)
    let g : Fin 3 → Bool := fun i => decide (i = 1)
    (∀ x, Answer.Field.Determined (Set.univ : Set (Fin 3)) s x →
        ∃ y, Answer.Field.Determined (Set.univ : Set (Fin 3)) g y) ∧
      ¬ Stable (Set.univ : Set (Fin 3)) s g := by
  intro s g
  refine ⟨fun x ⟨_, hx⟩ => ?_, fun hst => ?_⟩
  · exact absurd ((hx 0 trivial).trans (hx 2 trivial).symm) (by decide)
  · exact absurd (hst 0 trivial 1 trivial (by decide)) (by decide)

/-- **Retention for later operations.** A retained description `r` of the states in `Γ` supports
every later answer (the answer to `q` after operation `o`, where `o` may be a correction, a
withdrawal or any sequence of revisions coded as one operation) exactly when states with equal
retained descriptions agree on every later answer.  Any description with that kernel works; none is
uniquely necessary. -/
theorem retained_supports_iff {S D O Q A : Type} [Nonempty A] (Γ : Set S) (r : S → D)
    (run : O → S → S) (ans : S → Q → A) :
    (∃ F : D → O → Q → A, ∀ σ ∈ Γ, ∀ o q, ans (run o σ) q = F (r σ) o q) ↔
      ∀ σ ∈ Γ, ∀ σ' ∈ Γ, r σ = r σ' → ∀ o q, ans (run o σ) q = ans (run o σ') q := by
  have key := stable_iff_suffOn (Γ := Γ) (s := r) (g := fun σ o q => ans (run o σ) q)
  constructor
  · rintro ⟨F, hF⟩
    have : Stable Γ r (fun σ o q => ans (run o σ) q) :=
      key.2 ⟨F, fun σ hσ => funext fun o => funext fun q => hF σ hσ o q⟩
    intro σ hσ σ' hσ' hr o q
    exact congrFun (congrFun (this σ hσ σ' hσ' hr) o) q
  · intro h
    obtain ⟨F, hF⟩ := key.1 (fun σ hσ σ' hσ' hr => funext fun o => funext fun q => h σ hσ σ' hσ' hr o q)
    exact ⟨F, fun σ hσ o q => congrFun (congrFun (hF σ hσ) o) q⟩

end Stability

section Recovery

variable {M W : Type}

/-- The contents of a whole. -/
def C (I : M → W → Prop) (w : W) : Set M := {m | I m w}

/-- Adjoin one fresh whole (`none`) with contents `S`, keeping every old incidence. -/
def adjoin (I : M → W → Prop) (S : Set M) : M → Option W → Prop
  | m, none => m ∈ S
  | m, some w => I m w

/-- The pair law: two distinct participants lie together in at most one whole. -/
def PairLaw (I : M → W → Prop) : Prop :=
  ∀ a b u v, a ≠ b → I a u → I b u → I a v → I b v → u = v

/-- A retraction fixing every old participant and whole that preserves positive incidence. -/
def PresRetraction (I : M → W → Prop) (S : Set M) (r : Option W → W) : Prop :=
  (∀ w, r (some w) = w) ∧ ∀ m x, adjoin I S m x → I m (r x)

/-- A retraction fixing old objects that preserves and reflects incidence. -/
def ReflRetraction (I : M → W → Prop) (S : Set M) (r : Option W → W) : Prop :=
  (∀ w, r (some w) = w) ∧ ∀ m x, adjoin I S m x ↔ I m (r x)

theorem presRetraction_iff (I : M → W → Prop) (S : Set M) :
    (∃ r, PresRetraction I S r) ↔ ∃ w, S ⊆ C I w := by
  constructor
  · rintro ⟨r, -, hr⟩
    exact ⟨r none, fun m hm => hr m none hm⟩
  · rintro ⟨w, hw⟩
    refine ⟨fun x => x.getD w, fun _ => rfl, fun m x hx => ?_⟩
    cases x with
    | none => exact hw hx
    | some v => exact hx

/-- Requiring the retraction also to reflect incidence turns containment into equality. -/
theorem reflRetraction_iff (I : M → W → Prop) (S : Set M) :
    (∃ r, ReflRetraction I S r) ↔ ∃ w, S = C I w := by
  constructor
  · rintro ⟨r, -, hr⟩
    exact ⟨r none, Set.ext fun m => hr m none⟩
  · rintro ⟨w, hw⟩
    refine ⟨fun x => x.getD w, fun _ => rfl, fun m x => ?_⟩
    cases x with
    | none => show m ∈ S ↔ I m w; rw [hw]; rfl
    | some v => exact Iff.rfl

/-- No fixed-object retraction distinguishes the adjoined whole from every old one: it sends the
new whole to an old whole that it also fixes.  Reflecting incidence does not reflect identity. -/
theorem retraction_not_injective (r : Option W → W)
    (hfix : ∀ w, r (some w) = w) : r none = r (some (r none)) ∧ (none : Option W) ≠ some (r none) :=
  ⟨(hfix _).symm, by simp⟩

/-- After adjoining contents with two distinct members, any old whole containing them violates the
pair law together with the new whole.  So a positive-incidence retraction can exist exactly when the
adjoined structure breaks the pair law at those two members. -/
theorem adjoin_pairLaw_fails (I : M → W → Prop) (S : Set M) {a b : M} (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (w : W) (hw : S ⊆ C I w) : ¬ PairLaw (adjoin I S) := by
  intro h
  exact absurd (h a b none (some w) hab ha hb (hw ha) (hw hb)) (by simp)

/-- Hence, for two-member contents, a retraction preserving positive incidence forces failure of the
pair law in the adjoined structure. -/
theorem presRetraction_breaks_pairLaw (I : M → W → Prop) (S : Set M) {a b : M} (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (h : ∃ r, PresRetraction I S r) : ¬ PairLaw (adjoin I S) := by
  obtain ⟨w, hw⟩ := (presRetraction_iff I S).1 h
  exact adjoin_pairLaw_fails I S hab ha hb w hw

end Recovery

section Pooling

variable {M N A : Type}

/-- The pooled relation: possible under some admitted correspondence. -/
def pooled (R : Set (M → N → Prop)) : M → N → Prop := fun x y => ∃ ρ ∈ R, ρ x y

/-- A correspondence preserves a unary answer. -/
def Pres1 (ρ : M → N → Prop) (p : M → A) (q : N → A) : Prop := ∀ x y, ρ x y → p x = q y

/-- Two correspondences, used for the two arguments, preserve a binary answer. -/
def Pres2 (ρ σ : M → N → Prop) (P : M → M → Prop) (Q : N → N → Prop) : Prop :=
  ∀ x x' y y', ρ x y → σ x' y' → (P x x' ↔ Q y y')

/-- Unary answers: preservation under the pooled relation is preservation under each correspondence. -/
theorem pres1_pooled_iff (R : Set (M → N → Prop)) (p : M → A) (q : N → A) :
    Pres1 (pooled R) p q ↔ ∀ ρ ∈ R, Pres1 ρ p q := by
  constructor
  · intro h ρ hρ x y hxy; exact h x y ⟨ρ, hρ, hxy⟩
  · rintro h x y ⟨ρ, hρ, hxy⟩; exact h ρ hρ x y hxy

/-- Binary answers: preservation under the pooled relation is preservation under every *mixed*
pair of admitted correspondences. -/
theorem pres2_pooled_iff (R : Set (M → N → Prop)) (P : M → M → Prop) (Q : N → N → Prop) :
    Pres2 (pooled R) (pooled R) P Q ↔ ∀ ρ ∈ R, ∀ σ ∈ R, Pres2 ρ σ P Q := by
  constructor
  · intro h ρ hρ σ hσ x x' y y' h1 h2; exact h x x' y y' ⟨ρ, hρ, h1⟩ ⟨σ, hσ, h2⟩
  · rintro h x x' y y' ⟨ρ, hρ, h1⟩ ⟨σ, hσ, h2⟩; exact h ρ hρ σ hσ x x' y y' h1 h2

/-- The swap: two bijections of `Bool`, each preserving equality, whose pooled relation does not.
Each alternative has a complete matching; no counterpart is fixed across them. -/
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

end Pooling

section Readings

/-! ### Pooling admitted readings: what the arity of a conclusion decides

Evidence under an open reading is a family of slices `J œÉ`, one per admitted reading `œÉ ‚àà A`.
A conclusion that is a per-case condition holds of the pooled evidence iff it holds of every slice;
a pairwise condition holds of the pool iff it holds across every *pair* of slices; a nonemptiness
condition does not pass to the slices at all.  Violation of a fixed permitted set combines both. -/

variable {R S : Type}

/-- The pooled evidence. -/
def pool (A : Set R) (J : R ‚Üí Set S) : Set S := {x | ‚àÉ œÉ ‚àà A, x ‚àà J œÉ}

theorem unary_pool_iff (A : Set R) (J : R ‚Üí Set S) (œÜ : S ‚Üí Prop) :
    (‚àÄ x ‚àà pool A J, œÜ x) ‚Üî ‚àÄ œÉ ‚àà A, ‚àÄ x ‚àà J œÉ, œÜ x := by
  constructor
  ¬∑ intro h œÉ hœÉ x hx; exact h x ‚ü®œÉ, hœÉ, hx‚ü©
  ¬∑ rintro h x ‚ü®œÉ, hœÉ, hx‚ü©; exact h œÉ hœÉ x hx

theorem pairwise_pool_iff (A : Set R) (J : R ‚Üí Set S) (œà : S ‚Üí S ‚Üí Prop) :
    (‚àÄ x ‚àà pool A J, ‚àÄ y ‚àà pool A J, œà x y) ‚Üî
      ‚àÄ œÉ ‚àà A, ‚àÄ œÑ ‚àà A, ‚àÄ x ‚àà J œÉ, ‚àÄ y ‚àà J œÑ, œà x y := by
  constructor
  ¬∑ intro h œÉ hœÉ œÑ hœÑ x hx y hy; exact h x ‚ü®œÉ, hœÉ, hx‚ü© y ‚ü®œÑ, hœÑ, hy‚ü©
  ¬∑ rintro h x ‚ü®œÉ, hœÉ, hx‚ü© y ‚ü®œÑ, hœÑ, hy‚ü©; exact h œÉ hœÉ œÑ hœÑ x hx y hy

/-- A violation of the permitted set `C`: nonempty evidence, none of it permitted. -/
def Violates (J C : Set S) : Prop := J.Nonempty ‚àß ‚àÄ x ‚àà J, x ‚àâ C

/-- **Robust violation for a fixed permitted set.** Every admitted reading yields a violation iff
every admitted slice is nonempty and the pooled evidence avoids `C`.  With at least one admitted
reading, the pool then violates; conversely the pool's violation passes to every *nonempty* slice,
but an admitted empty slice blocks robustness. -/
theorem robust_violation_iff (A : Set R) (J : R ‚Üí Set S) (C : Set S) :
    (‚àÄ œÉ ‚àà A, Violates (J œÉ) C) ‚Üî (‚àÄ œÉ ‚àà A, (J œÉ).Nonempty) ‚àß ‚àÄ x ‚àà pool A J, x ‚àâ C := by
  rw [unary_pool_iff]
  constructor
  ¬∑ intro h; exact ‚ü®fun œÉ hœÉ => (h œÉ hœÉ).1, fun œÉ hœÉ => (h œÉ hœÉ).2‚ü©
  ¬∑ rintro ‚ü®h1, h2‚ü© œÉ hœÉ; exact ‚ü®h1 œÉ hœÉ, h2 œÉ hœÉ‚ü©

theorem pool_violates_of_robust {A : Set R} {J : R ‚Üí Set S} {C : Set S} (hA : A.Nonempty)
    (h : ‚àÄ œÉ ‚àà A, Violates (J œÉ) C) : Violates (pool A J) C := by
  obtain ‚ü®œÉ, hœÉ‚ü© := hA
  obtain ‚ü®x, hx‚ü© := (h œÉ hœÉ).1
  exact ‚ü®‚ü®x, œÉ, hœÉ, hx‚ü©, ((robust_violation_iff A J C).1 h).2‚ü©

theorem slice_violates_of_pool {A : Set R} {J : R ‚Üí Set S} {C : Set S} (h : Violates (pool A J) C)
    {œÉ : R} (hœÉ : œÉ ‚àà A) (hne : (J œÉ).Nonempty) : Violates (J œÉ) C :=
  ‚ü®hne, fun x hx => h.2 x ‚ü®œÉ, hœÉ, hx‚ü©‚ü©

/-- An admitted reading under which the evidence is empty blocks robustness although the pool
violates. -/
theorem empty_slice_blocks :
    let J : Bool ‚Üí Set Bool := fun œÉ => if œÉ then {true} else ‚àÖ
    Violates (pool Set.univ J) {false} ‚àß ¬¨ ‚àÄ œÉ ‚àà (Set.univ : Set Bool), Violates (J œÉ) {false} := by
  intro J
  refine ‚ü®‚ü®‚ü®true, true, trivial, rfl‚ü©, ?_‚ü©, fun h => ?_‚ü©
  ¬∑ rintro x ‚ü®œÉ, -, hx‚ü©
    cases œÉ
    ¬∑ exact absurd hx (Set.notMem_empty x)
    ¬∑ rw [Set.mem_singleton_iff.1 hx]; simp
  ¬∑ obtain ‚ü®x, hx‚ü© := (h false trivial).1
    exact absurd hx (Set.notMem_empty x)

end Readings

end CascadeResearch.Wholes
