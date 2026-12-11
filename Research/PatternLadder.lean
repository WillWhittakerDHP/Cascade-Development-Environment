import Mathlib
import Organization.Occurrence

/-!
# What a description of unnamed constituents must retain, for a ladder of question languages

Finite unary setting. `F` is a finite property inventory. A *description* is a finite type `X`
of unnamed constituents with `t : X → Finset F`, the complete property pattern of each
constituent. For each question language we prove that two descriptions answer every question of
the language alike iff a named invariant agrees (necessity and sufficiency in one `iff`).

* A  marginals                        ↔ union of patterns
* B  positive conjunctive existentials ↔ down-closure of the support (≡ maximal patterns)
* C  arbitrary Boolean existentials    ↔ support
* D  threshold counting up to `r`      ↔ multiplicities clipped at `r`
* E  full multiplicity                 ↔ isomorphism over patterns
       (a specialization of `Organization.Occurrence.iso_iff_mult`)
* H  the support invariant is realized everywhere and minimal for language C
-/

namespace Research.PatternLadder

open Finset

variable {F : Type} [Fintype F] [DecidableEq F]
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The support of a description: the set of realized patterns. -/
def supp (t : X → Finset F) : Finset (Finset F) := univ.image t

/-- The multiplicity of a pattern `T`: how many constituents have exactly pattern `T`. -/
def mult (t : X → Finset F) (T : Finset F) : ℕ := (univ.filter fun x => t x = T).card

/-- The down-closure (lower closure under `⊆`) of a family of patterns. -/
def down (S : Finset (Finset F)) : Finset (Finset F) := univ.filter fun T => ∃ U ∈ S, T ⊆ U

/-- The `⊆`-maximal members of a family of patterns. -/
def maxPat (S : Finset (Finset F)) : Finset (Finset F) :=
  S.filter fun T => ∀ U ∈ S, T ⊆ U → U = T

lemma mem_supp {t : X → Finset F} {T : Finset F} : T ∈ supp t ↔ ∃ x, t x = T := by
  simp [supp]

/-! ## A. Marginals -/

/-- **A.** Two descriptions agree on every marginal question "does some constituent have `f`?"
iff the unions of their patterns agree. -/
theorem marginals_iff (t : X → Finset F) (u : Y → Finset F) :
    (∀ f, (∃ x, f ∈ t x) ↔ (∃ y, f ∈ u y)) ↔ univ.biUnion t = univ.biUnion u := by
  constructor
  · intro h; ext f; simpa using h f
  · intro h f
    have := congrArg (f ∈ ·) h
    simpa using this

/-! ## B. Positive conjunctive co-occurrence -/

lemma mem_down_supp {t : X → Finset F} {S : Finset F} : S ∈ down (supp t) ↔ ∃ x, S ⊆ t x := by
  simp [down, supp]

/-- **B.** Two descriptions agree on every positive conjunctive existential
"is there a constituent having all of `S`?" iff the down-closures of their supports agree. -/
theorem conj_iff_down (t : X → Finset F) (u : Y → Finset F) :
    (∀ S : Finset F, (∃ x, S ⊆ t x) ↔ (∃ y, S ⊆ u y)) ↔ down (supp t) = down (supp u) := by
  constructor
  · intro h; ext S; rw [mem_down_supp, mem_down_supp]; exact h S
  · intro h S; rw [← mem_down_supp, ← mem_down_supp, h]

lemma exists_maxPat_above {S : Finset (Finset F)} {U : Finset F} (hU : U ∈ S) :
    ∃ M ∈ maxPat S, U ⊆ M := by
  obtain ⟨M, hUM, hM⟩ := (S.finite_toSet).exists_le_maximal (a := U) hU
  refine ⟨M, ?_, hUM⟩
  simp only [maxPat, mem_filter]
  refine ⟨hM.prop, fun V hV hMV => ?_⟩
  exact le_antisymm (hM.2 hV hMV) hMV

lemma down_maxPat (S : Finset (Finset F)) : down (maxPat S) = down S := by
  ext T
  simp only [down, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨U, hU, hTU⟩; exact ⟨U, (mem_filter.1 hU).1, hTU⟩
  · rintro ⟨U, hU, hTU⟩
    obtain ⟨M, hM, hUM⟩ := exists_maxPat_above hU
    exact ⟨M, hM, hTU.trans hUM⟩

lemma maxPat_down (S : Finset (Finset F)) : maxPat (down S) = maxPat S := by
  ext T
  simp only [maxPat, down, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨U, hU, hTU⟩, hmax⟩
    have hUT : U = T := hmax U ⟨U, hU, le_rfl⟩ hTU
    subst hUT
    refine ⟨hU, fun V hV hUV => hmax V ⟨V, hV, le_rfl⟩ hUV⟩
  · rintro ⟨hT, hmax⟩
    refine ⟨⟨T, hT, le_rfl⟩, fun V ⟨W, hW, hVW⟩ hTV => ?_⟩
    have hWT : W = T := hmax W hW (hTV.trans hVW)
    subst hWT
    exact le_antisymm hVW hTV

/-- Down-closures agree iff the sets of maximal members agree. -/
theorem down_eq_iff_maxPat_eq (S S' : Finset (Finset F)) :
    down S = down S' ↔ maxPat S = maxPat S' := by
  constructor
  · intro h; rw [← maxPat_down S, ← maxPat_down S', h]
  · intro h; rw [← down_maxPat S, ← down_maxPat S', h]

/-- **B′.** Same as `conj_iff_down`, phrased with the `⊆`-maximal realized patterns. -/
theorem conj_iff_maxPat (t : X → Finset F) (u : Y → Finset F) :
    (∀ S : Finset F, (∃ x, S ⊆ t x) ↔ (∃ y, S ⊆ u y)) ↔ maxPat (supp t) = maxPat (supp u) := by
  rw [conj_iff_down, down_eq_iff_maxPat_eq]

/-! ## C. Arbitrary Boolean existential tests -/

/-- **C.** Two descriptions agree on every existential test `∃ x, φ (t x)` with `φ` an arbitrary
predicate on patterns iff their supports agree. -/
theorem bool_iff_supp (t : X → Finset F) (u : Y → Finset F) :
    (∀ φ : Finset F → Prop, (∃ x, φ (t x)) ↔ (∃ y, φ (u y))) ↔ supp t = supp u := by
  constructor
  · intro h; ext T; rw [mem_supp, mem_supp]; exact h (· = T)
  · intro h φ
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := mem_supp.1 (h ▸ mem_supp.2 ⟨x, rfl⟩ : t x ∈ supp u)
      exact ⟨y, hy ▸ hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := mem_supp.1 (h.symm ▸ mem_supp.2 ⟨y, rfl⟩ : u y ∈ supp t)
      exact ⟨x, hx ▸ hy⟩

/-! ## D. Threshold counting up to `r` -/

lemma clip_iff (a b r : ℕ) : (∀ j ≤ r, (j ≤ a ↔ j ≤ b)) ↔ min a r = min b r := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h (min b r) (min_le_right _ _)
      have h1 : min b r ≤ b := min_le_left _ _
      have h2 : ¬ min b r ≤ a := by omega
      exact h2 (this.2 h1)
    · have := h (min a r) (min_le_right _ _)
      have h1 : min a r ≤ a := min_le_left _ _
      have h2 : ¬ min a r ≤ b := by omega
      exact h2 (this.1 h1)
  · intro h j hj
    omega

lemma min_sum_clip {ι : Type*} (s : Finset ι) (a : ι → ℕ) (r : ℕ) :
    min (∑ i ∈ s, a i) r = min (∑ i ∈ s, min (a i) r) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    omega

lemma card_filter_eq_sum_mult (t : X → Finset F) (φ : Finset F → Prop) [DecidablePred φ] :
    (univ.filter fun x => φ (t x)).card = ∑ T ∈ univ.filter φ, mult t T := by
  rw [card_eq_sum_card_fiberwise (f := t) (t := univ.filter φ)]
  · refine sum_congr rfl fun T hT => ?_
    unfold mult
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hT, h⟩
  · intro x hx; simpa using hx

/-- **D.** Two descriptions agree on every threshold counting question
"do at least `j` constituents satisfy `φ`?" for `j ≤ r` iff their multiplicities clipped at `r`
agree on every pattern. (`r = 2`, `φ = (P ∈ ·)` is "two distinct constituents have `P`".) -/
theorem count_iff_clipped (r : ℕ) (t : X → Finset F) (u : Y → Finset F) :
    (∀ (φ : Finset F → Prop) [DecidablePred φ], ∀ j ≤ r,
        (j ≤ (univ.filter fun x => φ (t x)).card ↔ j ≤ (univ.filter fun y => φ (u y)).card)) ↔
      ∀ T, min (mult t T) r = min (mult u T) r := by
  constructor
  · intro h T
    rw [← clip_iff]
    exact h (· = T)
  · intro h φ _ j hj
    revert j
    rw [clip_iff, card_filter_eq_sum_mult, card_filter_eq_sum_mult, min_sum_clip,
      min_sum_clip (a := mult u)]
    simp_rw [h]

/-! ## E. Full multiplicity, as a specialization of `iso_iff_mult` -/

/-- A description as an occurrence structure with the pattern as one endpoint and a singleton
(`Unit`) as the other. -/
def asOcc (t : X → Finset F) : X → Finset F × Unit := fun x => (t x, ())

lemma card_fibre_asOcc (t : X → Finset F) (T : Finset F) :
    Fintype.card (Organization.Occurrence.fibre (asOcc t) (T, ())) = mult t T := by
  classical
  unfold Organization.Occurrence.fibre mult asOcc
  rw [Fintype.card_subtype]
  congr 1
  ext x; simp

/-- **E.** Two descriptions are isomorphic over patterns (a bijection of constituents preserving
patterns) iff every pattern has the same multiplicity. Derived from the release theorem
`Organization.Occurrence.iso_iff_mult` with endpoints `Finset F × Unit`. -/
theorem iso_iff_mult (t : X → Finset F) (u : Y → Finset F) :
    (∃ e : X ≃ Y, ∀ x, u (e x) = t x) ↔ ∀ T, mult t T = mult u T := by
  have key := Organization.Occurrence.iso_iff_mult (asOcc t) (asOcc u)
  have hiso : Organization.Occurrence.IsoOver (asOcc t) (asOcc u) ↔
      ∃ e : X ≃ Y, ∀ x, u (e x) = t x := by
    unfold Organization.Occurrence.IsoOver asOcc
    simp
  rw [← hiso, key]
  constructor
  · intro h T
    rw [← card_fibre_asOcc, ← card_fibre_asOcc]
    exact h (T, ())
  · rintro h ⟨T, ⟨⟩⟩
    rw [card_fibre_asOcc, card_fibre_asOcc]
    exact h T

/-! ## H. The support invariant is realized everywhere and is minimal for language C -/

/-- Every family of patterns is the support of some description (constituents = the family). -/
theorem supp_surjective (S : Finset (Finset F)) :
    ∃ (X : Type) (_ : Fintype X) (t : X → Finset F), supp t = S :=
  ⟨S, inferInstance, Subtype.val, by simp [supp]⟩

/-- Language-C equivalence of two descriptions. -/
def CEquiv (t : X → Finset F) (u : Y → Finset F) : Prop :=
  ∀ φ : Finset F → Prop, (∃ x, φ (t x)) ↔ (∃ y, φ (u y))

/-- **H.** Any invariant `ι` of descriptions (valued in a finite type `β`) that separates
language-C-inequivalent descriptions has at least `2 ^ 2 ^ n` values (`n = card F`). -/
theorem complete_C_invariant_card {β : Type} [Fintype β]
    (ι : ∀ (X : Type) [Fintype X], (X → Finset F) → β)
    (hι : ∀ (X Y : Type) [Fintype X] [Fintype Y] (t : X → Finset F) (u : Y → Finset F),
      ι X t = ι Y u → CEquiv t u) :
    2 ^ 2 ^ Fintype.card F ≤ Fintype.card β := by
  have hinj : Function.Injective (fun S : Finset (Finset F) => ι S (Subtype.val)) := by
    intro S S' h
    have := (bool_iff_supp _ _).1 (hι _ _ _ _ h)
    simpa [supp] using this
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_finset] using this

end Research.PatternLadder
