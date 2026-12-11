import Mathlib

/-!
# Minimal defeating edits and singleton actual causes over multivalued root coordinates (B036)

Setting: a finite index type `ι`, coordinate value types `α i` with decidable equality, an effect
`f : (∀ i, α i) → Prop`, an actual configuration `a`.  Every configuration is admitted, every
coordinate is independently settable, and unchanged coordinates keep their actual values (a flat,
root-only model).  Nothing here is adopted; nothing in Cascade is used or changed.

* `diff a b`  : the coordinates where `b` departs from `a`.
* `patch a b S` : `b` on `S`, `a` elsewhere (a sub-edit of `b` when `S ⊆ diff a b`).
* `MinimalDefeatingEdit f a b` : `¬ f b`, and every strict sub-edit keeps `f`.
* `UpdatedCause`, `OriginalCause`, `ModifiedCause` : this file's reading of Halpern's (2015) updated,
  original and modified singleton definitions specialised to root-only models (restoring `Z` to its
  actual values is a no-op there).  These are readings, not a general structural-equation semantics.

Results:
1. `updatedCause_iff_mem_minimalDefeatingEdit`.
2. `Hypergraph.exists_minimal_edge_mem_iff` (general finite-hypergraph lemma) and its instance
   `mem_minimalDefeatingEdit_iff_mem_minimal_exclusionCertificate` for exclusion observations.
3. `modifiedCause_iff_mem_all_minimal_exactCertificate`.
4. `Separating.*`: `X : Bool`, `Y : Fin 3`, `f = (Y = 0 ∨ (Y = 1 ∧ X))` at `(true, 0)`.
5. Exact certificates: `mem_minimal_exactCertificate_imp_updatedCause` (all value types) and
   `updatedCause_iff_mem_minimal_exactCertificate_of_twoValued` (two-valued coordinates, e.g. Bool).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EditCausation

/-! ## A finite-hypergraph lemma -/

namespace Hypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `T` meets every edge of `E`. -/
def IsTransversal (E : Set (Finset V)) (T : Finset V) : Prop := ∀ e ∈ E, (e ∩ T).Nonempty

/-- **A vertex lies in some inclusion-minimal edge iff it lies in some inclusion-minimal
transversal.** -/
theorem exists_minimal_edge_mem_iff (E : Set (Finset V)) (v : V) :
    (∃ e, Minimal (· ∈ E) e ∧ v ∈ e) ↔ ∃ T, Minimal (IsTransversal E) T ∧ v ∈ T := by
  constructor
  · rintro ⟨e, he, hv⟩
    have hT0 : IsTransversal E (Finset.univ \ e.erase v) := by
      intro e' he'
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsub : e' ⊆ e.erase v := by
        intro w hw
        by_contra hw'
        have : w ∈ e' ∩ (Finset.univ \ e.erase v) := by simp [hw, hw']
        rw [hne] at this
        simp at this
      have hle : e ≤ e' := he.2 he' (hsub.trans (Finset.erase_subset _ _))
      have := hsub (hle hv)
      simp at this
    obtain ⟨T, hTle, hT⟩ := exists_minimal_le_of_wellFoundedLT _ _ hT0
    refine ⟨T, hT, ?_⟩
    obtain ⟨w, hw⟩ := hT.1 e he.1
    rw [Finset.mem_inter] at hw
    have hw0 := hTle hw.2
    by_cases hwv : w = v
    · exact hwv ▸ hw.2
    · simp [hwv, hw.1] at hw0
  · rintro ⟨T, hT, hv⟩
    have hnot : ¬ IsTransversal E (T.erase v) := by
      intro h
      have := hT.2 h (Finset.erase_subset _ _)
      have := this hv
      simp at this
    simp only [IsTransversal, not_forall, Finset.not_nonempty_iff_eq_empty] at hnot
    obtain ⟨e', he', hempty⟩ := hnot
    obtain ⟨e, hele, he⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) e' he'
    refine ⟨e, he, ?_⟩
    obtain ⟨w, hw⟩ := hT.1 e he.1
    rw [Finset.mem_inter] at hw
    by_cases hwv : w = v
    · exact hwv ▸ hw.1
    · have : w ∈ e' ∩ T.erase v := by simp [hele hw.1, hw.2, hwv]
      rw [hempty] at this
      simp at this

end Hypergraph

/-! ## Edits -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]

/-- The coordinates on which `b` departs from `a`. -/
def diff (a b : ∀ i, α i) : Finset ι := Finset.univ.filter fun j => b j ≠ a j

/-- `b` on `S`, `a` elsewhere. -/
def patch (a b : ∀ i, α i) (S : Finset ι) : ∀ i, α i := fun j => if j ∈ S then b j else a j

omit [Fintype ι] in
@[simp] theorem patch_apply (a b : ∀ i, α i) (S : Finset ι) (j : ι) :
    patch a b S j = if j ∈ S then b j else a j := rfl

@[simp] theorem mem_diff {a b : ∀ i, α i} {j : ι} : j ∈ diff a b ↔ b j ≠ a j := by
  simp [diff]

omit [Fintype ι] [∀ i, DecidableEq (α i)] in
theorem patch_empty (a b : ∀ i, α i) : patch a b ∅ = a := by
  funext j; simp [patch]

theorem patch_diff (a b : ∀ i, α i) : patch a b (diff a b) = b := by
  funext j; by_cases h : b j = a j <;> simp [patch, h]

theorem diff_patch {a b : ∀ i, α i} {S : Finset ι} (hS : S ⊆ diff a b) :
    diff a (patch a b S) = S := by
  ext j
  by_cases h : j ∈ S
  · simpa [h] using hS h
  · simp [h]

omit [Fintype ι] [∀ i, DecidableEq (α i)] in
theorem patch_patch {a b : ∀ i, α i} {S T : Finset ι} (h : S ⊆ T) :
    patch a (patch a b T) S = patch a b S := by
  funext j
  by_cases hj : j ∈ S
  · simp [hj, h hj]
  · simp [hj]

/-- `b` defeats `f`, and every strict sub-edit of `b` keeps `f`. -/
def MinimalDefeatingEdit (f : (∀ i, α i) → Prop) (a b : ∀ i, α i) : Prop :=
  ¬ f b ∧ ∀ S, S ⊂ diff a b → f (patch a b S)

/-- Every defeating edit has a minimal defeating sub-edit. -/
theorem exists_minimalDefeatingEdit_sub {f : (∀ i, α i) → Prop} {a e : ∀ i, α i} (he : ¬ f e) :
    ∃ T ⊆ diff a e, MinimalDefeatingEdit f a (patch a e T) := by
  obtain ⟨T, -, hT⟩ := exists_minimal_le_of_wellFoundedLT
    (fun T : Finset ι => T ⊆ diff a e ∧ ¬ f (patch a e T)) (diff a e)
    ⟨subset_rfl, by rwa [patch_diff]⟩
  refine ⟨T, hT.1.1, hT.1.2, fun S hS => ?_⟩
  rw [diff_patch hT.1.1] at hS
  rw [patch_patch hS.subset]
  by_contra hf
  exact hS.not_subset (hT.2 ⟨hS.subset.trans hT.1.1, hf⟩ hS.subset)

/-! ## Three singleton readings -/

/-- Updated singleton cause (Halpern 2015, AC1 + AC2(a) + AC2(bᵘ), root-only reading): the
contingency `b` keeps coordinate `i` actual, flipping `i` to `x'` in `b` defeats `f`, and every
sub-edit of `b` keeps `f`. -/
def UpdatedCause (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) : Prop :=
  f a ∧ ∃ (b : ∀ i, α i) (x' : α i), b i = a i ∧ ¬ f (Function.update b i x') ∧
    ∀ S, S ⊆ diff a b → f (patch a b S)

/-- Original singleton cause (AC1 + AC2(a) + AC2(b), root-only reading). -/
def OriginalCause (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) : Prop :=
  f a ∧ ∃ (b : ∀ i, α i) (x' : α i), b i = a i ∧ f b ∧ ¬ f (Function.update b i x')

/-- Modified singleton cause (AC1 + AC2(aᵐ), root-only reading): actual but-for. -/
def ModifiedCause (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) : Prop :=
  f a ∧ ∃ x' : α i, ¬ f (Function.update a i x')

theorem ModifiedCause.updatedCause {f : (∀ i, α i) → Prop} {a : ∀ i, α i} {i : ι}
    (h : ModifiedCause f a i) : UpdatedCause f a i := by
  obtain ⟨ha, x', hx'⟩ := h
  refine ⟨ha, a, x', rfl, hx', fun S _ => ?_⟩
  have : patch a a S = a := by funext j; simp
  rwa [this]

theorem UpdatedCause.originalCause {f : (∀ i, α i) → Prop} {a : ∀ i, α i} {i : ι}
    (h : UpdatedCause f a i) : OriginalCause f a i := by
  obtain ⟨ha, b, x', hbi, hfail, hall⟩ := h
  exact ⟨ha, b, x', hbi, by simpa [patch_diff] using hall _ subset_rfl, hfail⟩

/-! ## 1. Updated causes are the coordinates of minimal defeating edits -/

/-- **Theorem 1.** `i` is an updated singleton cause iff `i` is changed by some minimal defeating
edit. -/
theorem updatedCause_iff_mem_minimalDefeatingEdit (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) :
    UpdatedCause f a i ↔ ∃ b, MinimalDefeatingEdit f a b ∧ i ∈ diff a b := by
  constructor
  · rintro ⟨-, b, x', hbi, hfail, hall⟩
    have hb : f b := by simpa [patch_diff] using hall _ subset_rfl
    obtain ⟨T, hTsub, hmin⟩ := exists_minimalDefeatingEdit_sub (a := a) hfail
    refine ⟨_, hmin, ?_⟩
    rw [diff_patch hTsub]
    by_contra hiT
    apply hmin.1
    have he : patch a (Function.update b i x') T = patch a b T := by
      funext j
      by_cases hj : j ∈ T
      · have hji : j ≠ i := fun h => hiT (h ▸ hj)
        simp [hj, Function.update_of_ne hji]
      · simp [hj]
    rw [he]
    apply hall
    intro j hj
    have hji : j ≠ i := fun h => hiT (h ▸ hj)
    have := hTsub hj
    simp only [mem_diff, Function.update_of_ne hji] at this
    simpa using this
  · rintro ⟨b, ⟨hnb, hmin⟩, hi⟩
    have ha : f a := by
      simpa [patch_empty] using hmin ∅ (Finset.empty_ssubset.2 ⟨i, hi⟩)
    refine ⟨ha, Function.update b i (a i), b i, by simp, by simpa using hnb, fun S hS => ?_⟩
    have hiS : i ∉ S := fun h => by simpa using hS h
    have hSb : S ⊆ diff a b := by
      intro j hj
      have hji : j ≠ i := fun h => hiS (h ▸ hj)
      have := hS hj
      simp only [mem_diff, Function.update_of_ne hji] at this
      simpa using this
    have he : patch a (Function.update b i (a i)) S = patch a b S := by
      funext j
      by_cases hj : j ∈ S
      · have hji : j ≠ i := fun h => hiS (h ▸ hj)
        simp [hj, Function.update_of_ne hji]
      · simp [hj]
    rw [he]
    exact hmin S (Finset.ssubset_iff_subset_ne.2 ⟨hSb, fun h => hiS (h ▸ hi)⟩)

/-! ## 2. Exclusion observations -/

section Exclusion

variable [∀ i, Fintype (α i)]

/-- The edit `b` as its set of pairs `⟨j, b j⟩`, `j ∈ diff a b`. -/
def pairs (a b : ∀ i, α i) : Finset (Σ j, α j) := (diff a b).image fun j => ⟨j, b j⟩

/-- `y` avoids every excluded pair of `P` ("coordinate `j` is not `v`"). -/
def Avoids (y : ∀ i, α i) (P : Finset (Σ j, α j)) : Prop := ∀ p ∈ P, y p.1 ≠ p.2

/-- An exclusion observation of `P` that certifies `f` at `a`: every pair excludes a non-actual
value, and every configuration avoiding all of `P` satisfies `f`. -/
def ExclusionCertifies (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (P : Finset (Σ j, α j)) : Prop :=
  (∀ p ∈ P, p.2 ≠ a p.1) ∧ ∀ y, Avoids y P → f y

/-- The defeating edits, as sets of pairs. -/
def defeatingPairs (f : (∀ i, α i) → Prop) (a : ∀ i, α i) : Set (Finset (Σ j, α j)) :=
  {P | ∃ b, ¬ f b ∧ pairs a b = P}

theorem mem_pairs {a b : ∀ i, α i} {p : Σ j, α j} : p ∈ pairs a b ↔ p.1 ∈ diff a b ∧ b p.1 = p.2 := by
  rcases p with ⟨j, v⟩
  simp only [pairs, Finset.mem_image]
  constructor
  · rintro ⟨j', hj', h⟩
    cases h
    exact ⟨hj', rfl⟩
  · rintro ⟨hj, h⟩
    exact ⟨j, hj, by subst h; rfl⟩

theorem diff_eq_image_pairs (a b : ∀ i, α i) : diff a b = (pairs a b).image Sigma.fst := by
  ext j; simp [pairs, Finset.mem_image]

theorem eq_patch_of_pairs_subset {a b c : ∀ i, α i} (h : pairs a c ⊆ pairs a b) :
    diff a c ⊆ diff a b ∧ c = patch a b (diff a c) := by
  have key : ∀ j ∈ diff a c, j ∈ diff a b ∧ b j = c j := fun j hj =>
    mem_pairs.1 (h ((mem_pairs (p := ⟨j, c j⟩)).2 ⟨hj, rfl⟩))
  refine ⟨fun j hj => (key j hj).1, ?_⟩
  funext j
  by_cases hj : j ∈ diff a c
  · simp [hj, (key j hj).2]
  · simp only [patch_apply, hj, ite_false]; simpa using hj

theorem pairs_patch_subset {a b : ∀ i, α i} {S : Finset ι} (hS : S ⊆ diff a b) :
    pairs a (patch a b S) ⊆ pairs a b := by
  intro p hp
  rw [mem_pairs, diff_patch hS] at hp
  rw [mem_pairs]
  exact ⟨hS hp.1, by simpa [hp.1] using hp.2⟩

theorem minimal_defeatingPairs_iff (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (e : Finset (Σ j, α j)) :
    Minimal (· ∈ defeatingPairs f a) e ↔ ∃ b, MinimalDefeatingEdit f a b ∧ pairs a b = e := by
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hmin⟩
    refine ⟨b, ⟨hb, fun S hS => ?_⟩, rfl⟩
    by_contra hf
    have hle := hmin ⟨_, hf, rfl⟩ (pairs_patch_subset hS.subset)
    have := Finset.image_subset_image (f := Sigma.fst) hle
    rw [← diff_eq_image_pairs, ← diff_eq_image_pairs, diff_patch hS.subset] at this
    exact hS.not_subset this
  · rintro ⟨b, ⟨hb, hmin⟩, rfl⟩
    refine ⟨⟨b, hb, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ hcb
    obtain ⟨hsub, hceq⟩ := eq_patch_of_pairs_subset hcb
    by_cases hd : diff a c = diff a b
    · rw [hceq, hd, patch_diff]
    · exact absurd (hceq ▸ hmin _ (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hd⟩)) hc

/-- For an admissible observation, certifying is meeting every defeating edit. -/
theorem certifies_iff_isTransversal {f : (∀ i, α i) → Prop} {a : ∀ i, α i}
    {P : Finset (Σ j, α j)} (hP : ∀ p ∈ P, p.2 ≠ a p.1) :
    (∀ y, Avoids y P → f y) ↔ Hypergraph.IsTransversal (defeatingPairs f a) P := by
  constructor
  · rintro h _ ⟨b, hb, rfl⟩
    by_contra hne
    apply hb (h b fun p hp hbp => hne ⟨p, Finset.mem_inter.2 ⟨mem_pairs.2 ⟨?_, hbp⟩, hp⟩⟩)
    rw [mem_diff, hbp]; exact hP p hp
  · intro h y hy
    by_contra hf
    obtain ⟨p, hp⟩ := h _ ⟨y, hf, rfl⟩
    rw [Finset.mem_inter, mem_pairs] at hp
    exact hy p hp.2 hp.1.2

theorem admissible_of_minimal_isTransversal {f : (∀ i, α i) → Prop} {a : ∀ i, α i}
    {P : Finset (Σ j, α j)} (hP : Minimal (Hypergraph.IsTransversal (defeatingPairs f a)) P) :
    ∀ p ∈ P, p.2 ≠ a p.1 := by
  intro p hp
  obtain ⟨e, he, hpe⟩ := (Hypergraph.exists_minimal_edge_mem_iff _ p).2 ⟨P, hP, hp⟩
  obtain ⟨b, -, hb, rfl⟩ := he.1
  rw [mem_pairs] at hpe
  rw [← hpe.2]; exact mem_diff.1 hpe.1

theorem minimal_exclusionCertifies_iff (f : (∀ i, α i) → Prop) (a : ∀ i, α i)
    (P : Finset (Σ j, α j)) :
    Minimal (ExclusionCertifies f a) P ↔
      Minimal (Hypergraph.IsTransversal (defeatingPairs f a)) P := by
  constructor
  · rintro ⟨⟨hadm, hcert⟩, hmin⟩
    refine ⟨(certifies_iff_isTransversal hadm).1 hcert, fun Q hQ hQP => ?_⟩
    have hQadm : ∀ p ∈ Q, p.2 ≠ a p.1 := fun p hp => hadm p (hQP hp)
    exact hmin ⟨hQadm, (certifies_iff_isTransversal hQadm).2 hQ⟩ hQP
  · intro hP
    have hadm := admissible_of_minimal_isTransversal hP
    refine ⟨⟨hadm, (certifies_iff_isTransversal hadm).2 hP.1⟩, fun Q hQ hQP => ?_⟩
    exact hP.2 ((certifies_iff_isTransversal hQ.1).1 hQ.2) hQP

/-- **Theorem 2 (pair level).** The pair `⟨i, v⟩` is part of some minimal defeating edit iff it is
excluded by some inclusion-minimal certifying exclusion observation. -/
theorem pair_mem_minimalDefeatingEdit_iff (f : (∀ i, α i) → Prop) (a : ∀ i, α i)
    (p : Σ j, α j) :
    (∃ b, MinimalDefeatingEdit f a b ∧ p ∈ pairs a b) ↔
      ∃ P, Minimal (ExclusionCertifies f a) P ∧ p ∈ P := by
  simp_rw [minimal_exclusionCertifies_iff]
  rw [← Hypergraph.exists_minimal_edge_mem_iff]
  simp_rw [minimal_defeatingPairs_iff]
  constructor
  · rintro ⟨b, hb, hp⟩; exact ⟨_, ⟨b, hb, rfl⟩, hp⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, hp⟩; exact ⟨b, hb, hp⟩

/-- **Theorem 2 (coordinate level).** `i` is changed by some minimal defeating edit iff some
inclusion-minimal certifying exclusion observation excludes a value of `i`. -/
theorem mem_minimalDefeatingEdit_iff_mem_minimal_exclusionCertificate
    (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) :
    (∃ b, MinimalDefeatingEdit f a b ∧ i ∈ diff a b) ↔
      ∃ P, Minimal (ExclusionCertifies f a) P ∧ ∃ v, (⟨i, v⟩ : Σ j, α j) ∈ P := by
  constructor
  · rintro ⟨b, hb, hi⟩
    obtain ⟨P, hP, hp⟩ := (pair_mem_minimalDefeatingEdit_iff f a ⟨i, b i⟩).1
      ⟨b, hb, mem_pairs.2 ⟨hi, rfl⟩⟩
    exact ⟨P, hP, b i, hp⟩
  · rintro ⟨P, hP, v, hv⟩
    obtain ⟨b, hb, hp⟩ := (pair_mem_minimalDefeatingEdit_iff f a ⟨i, v⟩).2 ⟨P, hP, hv⟩
    exact ⟨b, hb, (mem_pairs.1 hp).1⟩

/-- Theorems 1 and 2 together. -/
theorem updatedCause_iff_mem_minimal_exclusionCertificate
    (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) :
    UpdatedCause f a i ↔
      ∃ P, Minimal (ExclusionCertifies f a) P ∧ ∃ v, (⟨i, v⟩ : Σ j, α j) ∈ P := by
  rw [updatedCause_iff_mem_minimalDefeatingEdit,
    mem_minimalDefeatingEdit_iff_mem_minimal_exclusionCertificate]

end Exclusion

/-! ## 3. Exact-value certificates -/

/-- `S` certifies `f` at `a` by exact values: every `y` agreeing with `a` on `S` satisfies `f`. -/
def ExactCertifies (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (S : Finset ι) : Prop :=
  ∀ y, (∀ j ∈ S, y j = a j) → f y

/-- **Theorem 3.** Given `f a`: `i` is a modified singleton cause iff `i` belongs to every
inclusion-minimal exact-value certificate.  Arbitrary value types. -/
theorem modifiedCause_iff_mem_all_minimal_exactCertificate {f : (∀ i, α i) → Prop}
    {a : ∀ i, α i} (ha : f a) (i : ι) :
    ModifiedCause f a i ↔ ∀ S, Minimal (ExactCertifies f a) S → i ∈ S := by
  constructor
  · rintro ⟨-, x', hx'⟩ S hS
    by_contra hiS
    apply hx'
    apply hS.1
    intro j hj
    have hji : j ≠ i := fun h => hiS (h ▸ hj)
    simp [Function.update_of_ne hji]
  · intro h
    refine ⟨ha, ?_⟩
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hcert : ExactCertifies f a (Finset.univ.erase i) := by
      intro y hy
      have : y = Function.update a i (y i) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji, hy j (by simp [hji])]
      rw [this]; exact hall _
    obtain ⟨S, hSle, hS⟩ := exists_minimal_le_of_wellFoundedLT _ _ hcert
    have := hSle (h S hS)
    simp at this

/-- Exact certificates are the transversals of the difference sets of the defeating edits. -/
theorem exactCertifies_iff_isTransversal (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (S : Finset ι) :
    ExactCertifies f a S ↔
      Hypergraph.IsTransversal {D | ∃ b, ¬ f b ∧ diff a b = D} S := by
  constructor
  · rintro h _ ⟨b, hb, rfl⟩
    by_contra hne
    apply hb (h b fun j hj => ?_)
    by_contra hbj
    exact hne ⟨j, Finset.mem_inter.2 ⟨mem_diff.2 hbj, hj⟩⟩
  · intro h y hy
    by_contra hf
    obtain ⟨j, hj⟩ := h _ ⟨y, hf, rfl⟩
    rw [Finset.mem_inter, mem_diff] at hj
    exact hj.1 (hy j hj.2)

/-- An inclusion-minimal difference set of a defeating edit is the difference set of a minimal
defeating edit (any value types). -/
theorem minimalDefeatingEdit_of_minimal_diff {f : (∀ i, α i) → Prop} {a : ∀ i, α i}
    {D : Finset ι} (hD : Minimal (· ∈ {D | ∃ b, ¬ f b ∧ diff a b = D}) D) :
    ∃ b, MinimalDefeatingEdit f a b ∧ diff a b = D := by
  obtain ⟨⟨b, hb, rfl⟩, hmin⟩ := hD
  refine ⟨b, ⟨hb, fun S hS => ?_⟩, rfl⟩
  by_contra hf
  exact hS.not_subset (hmin ⟨_, hf, diff_patch hS.subset⟩ hS.subset)

/-- **Exact certificates, one direction for all value types**: a coordinate in some
inclusion-minimal exact-value certificate is an updated singleton cause. -/
theorem mem_minimal_exactCertificate_imp_updatedCause {f : (∀ i, α i) → Prop}
    {a : ∀ i, α i} {i : ι} (h : ∃ S, Minimal (ExactCertifies f a) S ∧ i ∈ S) :
    UpdatedCause f a i := by
  have e : ExactCertifies f a = Hypergraph.IsTransversal {D | ∃ b, ¬ f b ∧ diff a b = D} :=
    funext fun S => propext (exactCertifies_iff_isTransversal f a S)
  rw [e, ← Hypergraph.exists_minimal_edge_mem_iff] at h
  obtain ⟨D, hD, hi⟩ := h
  obtain ⟨b, hb, rfl⟩ := minimalDefeatingEdit_of_minimal_diff hD
  exact (updatedCause_iff_mem_minimalDefeatingEdit f a i).2 ⟨b, hb, hi⟩

/-- Every coordinate has at most one non-actual value (e.g. `Bool`). -/
def TwoValued (a : ∀ i, α i) : Prop := ∀ j (u v : α j), u ≠ a j → v ≠ a j → u = v

theorem minimal_diff_of_minimalDefeatingEdit {f : (∀ i, α i) → Prop} {a : ∀ i, α i}
    (h2 : TwoValued a) {b : ∀ i, α i} (hb : MinimalDefeatingEdit f a b) :
    Minimal (· ∈ {D | ∃ b, ¬ f b ∧ diff a b = D}) (diff a b) := by
  refine ⟨⟨b, hb.1, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ hcb
  have hceq : c = patch a b (diff a c) := by
    funext j
    by_cases hj : j ∈ diff a c
    · simp only [patch_apply, hj, ite_true]
      exact h2 j _ _ (mem_diff.1 hj) (mem_diff.1 (hcb hj))
    · simp only [patch_apply, hj, ite_false]; simpa using hj
  by_contra hne
  exact hc (hceq ▸ hb.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨hcb, fun h => hne (h ▸ le_rfl)⟩))

/-- **Boolean-type correspondence**: with at most one non-actual value per coordinate, `i` is an
updated singleton cause iff `i` lies in some inclusion-minimal exact-value certificate. -/
theorem updatedCause_iff_mem_minimal_exactCertificate_of_twoValued {f : (∀ i, α i) → Prop}
    {a : ∀ i, α i} (h2 : TwoValued a) (i : ι) :
    UpdatedCause f a i ↔ ∃ S, Minimal (ExactCertifies f a) S ∧ i ∈ S := by
  refine ⟨fun h => ?_, mem_minimal_exactCertificate_imp_updatedCause⟩
  obtain ⟨b, hb, hi⟩ := (updatedCause_iff_mem_minimalDefeatingEdit f a i).1 h
  have e : ExactCertifies f a = Hypergraph.IsTransversal {D | ∃ b, ¬ f b ∧ diff a b = D} :=
    funext fun S => propext (exactCertifies_iff_isTransversal f a S)
  rw [e, ← Hypergraph.exists_minimal_edge_mem_iff]
  exact ⟨_, minimal_diff_of_minimalDefeatingEdit h2 hb, hi⟩

/-- The Boolean specialisation. -/
theorem updatedCause_iff_mem_minimal_exactCertificate_bool {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : (κ → Bool) → Prop) (a : κ → Bool) (i : κ) :
    UpdatedCause (α := fun _ => Bool) f a i ↔
      ∃ S, Minimal (ExactCertifies (α := fun _ => Bool) f a) S ∧ i ∈ S :=
  updatedCause_iff_mem_minimal_exactCertificate_of_twoValued
    (fun j u v hu hv => by
      generalize a j = w at hu hv
      cases u <;> cases v <;> cases w <;> simp_all) i

/-! ## 4. A separating example with a three-valued root -/

namespace Separating

inductive Coord | X | Y
  deriving DecidableEq

instance : Fintype Coord := ⟨{.X, .Y}, fun c => by cases c <;> simp⟩

/-- `X : Bool`, `Y : Fin 3`. -/
def Val : Coord → Type
  | .X => Bool
  | .Y => Fin 3

instance instDecEqVal : ∀ c, DecidableEq (Val c)
  | .X => inferInstanceAs (DecidableEq Bool)
  | .Y => inferInstanceAs (DecidableEq (Fin 3))

/-- The value of `X`. -/
def xval (z : ∀ c, Val c) : Bool := z .X

/-- The value of `Y`. -/
def yval (z : ∀ c, Val c) : Fin 3 := z .Y

/-- The configuration `(X, Y) = (x, y)`. -/
def mk (x : Bool) (y : Fin 3) : ∀ c, Val c
  | .X => x
  | .Y => y

@[simp] theorem xval_mk (x : Bool) (y : Fin 3) : xval (mk x y) = x := rfl
@[simp] theorem yval_mk (x : Bool) (y : Fin 3) : yval (mk x y) = y := rfl

theorem xval_patch (a b : ∀ c, Val c) (S : Finset Coord) :
    xval (patch a b S) = if Coord.X ∈ S then xval b else xval a := rfl

theorem yval_patch (a b : ∀ c, Val c) (S : Finset Coord) :
    yval (patch a b S) = if Coord.Y ∈ S then yval b else yval a := rfl

/-- `f (X, Y) = (Y = 0 ∨ (Y = 1 ∧ X = true))`. -/
def f (z : ∀ c, Val c) : Prop := yval z = 0 ∨ (yval z = 1 ∧ xval z = true)

/-- The actual configuration `(X, Y) = (true, 0)`. -/
def act : ∀ c, Val c := mk true 0

theorem f_act : f act := Or.inl rfl

theorem f_mk (x : Bool) (y : Fin 3) : f (mk x y) ↔ (y = 0 ∨ (y = 1 ∧ x = true)) := by
  simp only [f, xval_mk, yval_mk]

/-- `X = true` is an updated singleton cause (contingency `Y := 1`, flip `X := false`). -/
theorem updatedCause_X : UpdatedCause f act .X := by
  refine ⟨f_act, mk true 1, false, rfl, ?_, fun S _ => ?_⟩
  · have : Function.update (mk true 1) Coord.X (false : Val .X) = mk false 1 := by
      funext c; cases c
      · exact Function.update_self _ _ _
      · exact Function.update_of_ne (by decide) _ _
    rw [this, f_mk]; decide
  · unfold f
    rw [xval_patch, yval_patch]
    by_cases hX : Coord.X ∈ S <;> by_cases hY : Coord.Y ∈ S <;>
      simp [hX, hY, act]

/-- The minimal defeating edit witnessing it: `(X, Y) := (false, 1)`, which changes `X`. -/
theorem minimalDefeatingEdit_false_one : MinimalDefeatingEdit f act (mk false 1) ∧
    Coord.X ∈ diff act (mk false 1) := by
  have hXd : Coord.X ∈ diff act (mk false 1) := mem_diff.2 Bool.false_ne_true
  refine ⟨⟨by rw [f_mk]; decide, fun S hS => ?_⟩, hXd⟩
  unfold f
  rw [xval_patch, yval_patch]
  by_cases hX : Coord.X ∈ S <;> by_cases hY : Coord.Y ∈ S
  · exfalso
    apply hS.not_subset
    intro j _
    cases j
    · exact hX
    · exact hY
  all_goals simp [hX, hY, act]

/-- Every exact-value certificate contains `Y`. -/
theorem Y_mem_of_exactCertifies {S : Finset Coord} (hS : ExactCertifies f act S) : Coord.Y ∈ S := by
  by_contra hY
  have := hS (mk true 2) fun j hj => by
    cases j
    · rfl
    · exact absurd hj hY
  rw [f_mk] at this
  revert this; decide

theorem exactCertifies_Y : ExactCertifies f act {.Y} := by
  intro y hy
  exact Or.inl (hy .Y (Finset.mem_singleton_self _))

/-- **`{Y}` is the only inclusion-minimal exact-value certificate.** -/
theorem minimal_exactCertificate_iff (S : Finset Coord) :
    Minimal (ExactCertifies f act) S ↔ S = {.Y} := by
  constructor
  · intro hS
    have hY := Y_mem_of_exactCertifies hS.1
    have : S ≤ {.Y} := hS.2 exactCertifies_Y (by simpa using hY)
    exact le_antisymm this (by simpa using hY)
  · rintro rfl
    refine ⟨exactCertifies_Y, fun T hT _ => ?_⟩
    simpa using Y_mem_of_exactCertifies hT

/-- **`X` lies in no inclusion-minimal exact-value certificate**, although it is an updated
singleton cause: the exact-value form of the Boolean correspondence fails for a three-valued root. -/
theorem not_mem_minimal_exactCertificate_X :
    ¬ ∃ S, Minimal (ExactCertifies f act) S ∧ Coord.X ∈ S := by
  rintro ⟨S, hS, hX⟩
  rw [minimal_exactCertificate_iff] at hS
  subst hS
  simp at hX

/-- `X` is not a modified (actual but-for) cause. -/
theorem not_modifiedCause_X : ¬ ModifiedCause f act .X := by
  rintro ⟨-, x', hx'⟩
  apply hx'
  refine Or.inl ?_
  unfold yval
  rw [Function.update_of_ne (by decide)]
  rfl

/-- `X` is changed by a minimal defeating edit; by theorem 1 this is another proof of
`updatedCause_X`. -/
theorem updatedCause_X' : UpdatedCause f act .X :=
  (updatedCause_iff_mem_minimalDefeatingEdit f act .X).2
    ⟨_, minimalDefeatingEdit_false_one.1, minimalDefeatingEdit_false_one.2⟩

/-- The separation in one statement. -/
theorem separation :
    UpdatedCause f act .X ∧ ¬ ∃ S, Minimal (ExactCertifies f act) S ∧ Coord.X ∈ S :=
  ⟨updatedCause_X, not_mem_minimal_exactCertificate_X⟩

end Separating

end EditCausation
