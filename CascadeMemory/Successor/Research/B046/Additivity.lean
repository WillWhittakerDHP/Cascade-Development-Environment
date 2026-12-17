import Mathlib
import Cascade.Support

/-!
# Additivity of warrants over classes of grounds, and fault units (commission B046)

Part 1. Faces of a monotone warrant on two classes of grounds `R` and `P`
(a present set of grounds is represented as a pair `(r, p) : Finset R × Finset P`).

Part 2. Fault resistance (a bound `k` on faulty producing units) is withdrawal
resistance after projecting grounds to their units.

Part 3. Withdrawing a ground versus establishing that a unit is faulty.
-/

set_option linter.unusedSectionVars false

namespace CascadeResearch.Additivity

open Finset

/-! ## Part 1: faces -/

section Faces

variable {R P : Type*} [Fintype R] [Fintype P]

/-- A warrant on two classes is monotone when adding grounds of either class keeps it. -/
def Mono2 (f : Finset R → Finset P → Prop) : Prop :=
  ∀ ⦃r r' : Finset R⦄ ⦃p p' : Finset P⦄, r ⊆ r' → p ⊆ p' → f r p → f r' p'

/-- The `R`-face: dependence on reports with every photograph present. -/
def rface (f : Finset R → Finset P → Prop) (r : Finset R) : Prop := f r univ

/-- The `P`-face: dependence on photographs with every report present. -/
def pface (f : Finset R → Finset P → Prop) (p : Finset P) : Prop := f univ p

/-- `f'` has the same faces as `f`. -/
def SameFaces (f f' : Finset R → Finset P → Prop) : Prop :=
  (∀ r, f' r univ ↔ f r univ) ∧ (∀ p, f' univ p ↔ f univ p)

/-- The product of the faces, `F(r,p) = g(r) ∧ h(p)`. -/
def prodOf (f : Finset R → Finset P → Prop) (r : Finset R) (p : Finset P) : Prop :=
  rface f r ∧ pface f p

/-- The least monotone warrant with the faces of `f`:
`L(r,p) = (p = all ∧ g r) ∨ (r = all ∧ h p)`. -/
def edgeOf (f : Finset R → Finset P → Prop) (r : Finset R) (p : Finset P) : Prop :=
  (p = univ ∧ rface f r) ∨ (r = univ ∧ pface f p)

/-- `f` is determined by its faces among monotone warrants: every monotone warrant
with the same faces agrees with `f` everywhere. -/
def DeterminedByFaces (f : Finset R → Finset P → Prop) : Prop :=
  ∀ f' : Finset R → Finset P → Prop, Mono2 f' → SameFaces f f' → ∀ r p, (f' r p ↔ f r p)

variable {f : Finset R → Finset P → Prop}

/-- (1a) A monotone warrant implies both of its faces. -/
theorem faces_of_mono (hf : Mono2 f) {r : Finset R} {p : Finset P} (h : f r p) :
    rface f r ∧ pface f p :=
  ⟨hf subset_rfl (subset_univ _) h, hf (subset_univ _) subset_rfl h⟩

/-- (1b) The product of the faces is monotone. -/
theorem prodOf_mono (hf : Mono2 f) : Mono2 (prodOf f) :=
  fun _ _ _ _ hr hp h => ⟨hf hr subset_rfl h.1, hf subset_rfl hp h.2⟩

/-- (1b) The product of the faces has the same faces as `f` (no hypothesis on `f univ univ`). -/
theorem prodOf_sameFaces (hf : Mono2 f) : SameFaces f (prodOf f) :=
  ⟨fun _ => ⟨fun h => h.1, fun h => ⟨h, hf (subset_univ _) subset_rfl h⟩⟩,
   fun _ => ⟨fun h => h.2, fun h => ⟨hf subset_rfl (subset_univ _) h, h⟩⟩⟩

/-- (1b) If the warrant fails with everything present it fails everywhere, and so does
the product of its faces. -/
theorem all_false_of_top_false (hf : Mono2 f) (h0 : ¬ f univ univ) (r : Finset R)
    (p : Finset P) : ¬ f r p ∧ ¬ prodOf f r p :=
  ⟨fun h => h0 (hf (subset_univ _) (subset_univ _) h),
   fun h => h0 (hf (subset_univ _) subset_rfl h.1)⟩

/-- The least warrant with the faces of `f` is monotone. -/
theorem edgeOf_mono (hf : Mono2 f) : Mono2 (edgeOf f) := by
  intro r r' p p' hr hp h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨eq_univ_of_forall fun x => hp (mem_univ x), hf hr subset_rfl h⟩
  · exact Or.inr ⟨eq_univ_of_forall fun x => hr (mem_univ x), hf subset_rfl hp h⟩

/-- The least warrant with the faces of `f` has the faces of `f`. -/
theorem edgeOf_sameFaces : SameFaces f (edgeOf f) := by
  refine ⟨fun r => ⟨?_, fun h => Or.inl ⟨rfl, h⟩⟩, fun p => ⟨?_, fun h => Or.inr ⟨rfl, h⟩⟩⟩
  · rintro (⟨_, h⟩ | ⟨rfl, h⟩) <;> exact h
  · rintro (⟨rfl, h⟩ | ⟨_, h⟩) <;> exact h

/-- The monotone warrants with the faces of `f` are exactly those lying between
`edgeOf f` and `prodOf f`. -/
theorem sameFaces_iff_between {f' : Finset R → Finset P → Prop} (hf' : Mono2 f') :
    SameFaces f f' ↔
      (∀ r p, edgeOf f r p → f' r p) ∧ (∀ r p, f' r p → prodOf f r p) := by
  constructor
  · rintro ⟨hr, hp⟩
    refine ⟨?_, fun r p h => ?_⟩
    · rintro r p (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact (hr r).2 h
      · exact (hp p).2 h
    · exact ⟨(hr r).1 (hf' subset_rfl (subset_univ _) h),
        (hp p).1 (hf' (subset_univ _) subset_rfl h)⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨fun r => ⟨fun h => (hhi _ _ h).1, fun h => hlo _ _ (Or.inl ⟨rfl, h⟩)⟩,
      fun p => ⟨fun h => (hhi _ _ h).2, fun h => hlo _ _ (Or.inr ⟨rfl, h⟩)⟩⟩

/-- (1c, forward direction) A warrant determined by its faces is the product of its faces. -/
theorem determined_imp_prod (hf : Mono2 f) (hd : DeterminedByFaces f) (r : Finset R)
    (p : Finset P) : f r p ↔ prodOf f r p :=
  (hd _ (prodOf_mono hf) (prodOf_sameFaces hf) r p).symm

/-- (1c, corrected) A monotone warrant is determined by its faces iff the product of its
faces equals the least warrant with those faces. -/
theorem determined_iff_prod_le_edge (hf : Mono2 f) :
    DeterminedByFaces f ↔ ∀ r p, prodOf f r p → edgeOf f r p := by
  constructor
  · intro hd r p h
    have h1 := (hd _ (prodOf_mono hf) (prodOf_sameFaces hf) r p).1 h
    exact (hd _ (edgeOf_mono hf) edgeOf_sameFaces r p).2 h1
  · intro hpe f' hf' hs r p
    obtain ⟨lo', hi'⟩ := (sameFaces_iff_between hf').1 hs
    have hself : SameFaces f f := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    obtain ⟨lo, hi⟩ := (sameFaces_iff_between hf).1 hself
    exact ⟨fun h => lo _ _ (hpe _ _ (hi' _ _ h)), fun h => lo' _ _ (hpe _ _ (hi _ _ h))⟩

/-- (1c, corrected) A monotone warrant is determined by its faces iff one of its faces is
rigid: the warrant needs every report (with all photographs present), or needs every
photograph (with all reports present). -/
theorem determined_iff_rigid (hf : Mono2 f) :
    DeterminedByFaces f ↔
      (∀ r, rface f r → r = univ) ∨ (∀ p, pface f p → p = univ) := by
  rw [determined_iff_prod_le_edge hf]
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    obtain ⟨r, hr⟩ := not_forall.1 hc.1
    obtain ⟨p, hp⟩ := not_forall.1 hc.2
    rw [Classical.not_imp] at hr hp
    obtain ⟨hr, hr'⟩ := hr
    obtain ⟨hp, hp'⟩ := hp
    rcases h r p ⟨hr, hp⟩ with ⟨e, _⟩ | ⟨e, _⟩
    · exact hp' e
    · exact hr' e
  · rintro (h | h) r p ⟨hr, hp⟩
    · exact Or.inr ⟨h r hr, hp⟩
    · exact Or.inl ⟨h p hp, hr⟩

end Faces

/-! ### (1d) Witnesses -/

section Witness

/-- Reports. -/
inductive Report | A | B
  deriving DecidableEq

/-- Photographs. -/
inductive Photo | p | q
  deriving DecidableEq

instance : Fintype Report := ⟨{Report.A, Report.B}, by intro x; cases x <;> simp⟩

instance : Fintype Photo := ⟨{Photo.p, Photo.q}, by intro x; cases x <;> simp⟩

open Report Photo

/-- `f1 = (A ∧ p) ∨ (B ∧ q)`. -/
def f1 (r : Finset Report) (s : Finset Photo) : Prop := (A ∈ r ∧ p ∈ s) ∨ (B ∈ r ∧ q ∈ s)

/-- `f2 = (A ∧ p) ∨ (A ∧ q) ∨ (B ∧ q)`. -/
def f2 (r : Finset Report) (s : Finset Photo) : Prop :=
  (A ∈ r ∧ p ∈ s) ∨ (A ∈ r ∧ q ∈ s) ∨ (B ∈ r ∧ q ∈ s)

theorem f1_mono : Mono2 f1 := by
  intro r r' s s' hr hs h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hr h1, hs h2⟩
  · exact Or.inr ⟨hr h1, hs h2⟩

theorem f2_mono : Mono2 f2 := by
  intro r r' s s' hr hs h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hr h1, hs h2⟩
  · exact Or.inr (Or.inl ⟨hr h1, hs h2⟩)
  · exact Or.inr (Or.inr ⟨hr h1, hs h2⟩)

/-- (1d) `f1` and `f2` have the same faces. -/
theorem f1_f2_sameFaces : SameFaces f1 f2 := by
  unfold SameFaces f1 f2
  decide

/-- (1d) They differ at `{A} ∪ {q}`. -/
theorem f1_f2_differ : ¬ f1 {A} {q} ∧ f2 {A} {q} := by
  unfold f1 f2
  decide

/-- (1d) After withdrawing photograph `p`, report `B` is indispensable for `f1`
but not for `f2`. -/
theorem f1_B_indispensable_f2_not :
    (f1 {A, B} {q} ∧ ¬ f1 {A} {q}) ∧ (f2 {A, B} {q} ∧ f2 {A} {q}) := by
  unfold f1 f2
  decide

/-- (1c) `f1` is not determined by its faces (`f2` shares them). -/
theorem f1_not_determined : ¬ DeterminedByFaces f1 := fun hd =>
  f1_f2_differ.1 ((hd f2 f2_mono f1_f2_sameFaces {A} {q}).1 f1_f2_differ.2)

/-- (1c) The converse of `determined_imp_prod` fails: the product of `f1`'s faces,
`(A ∨ B) ∧ (p ∨ q)`, is monotone and equals the product of its own faces, yet it is not
determined by its faces (`f1` has the same faces and differs from it). -/
theorem prod_form_not_determined :
    Mono2 (prodOf f1) ∧ (∀ r s, prodOf f1 r s ↔ prodOf (prodOf f1) r s) ∧
      ¬ DeterminedByFaces (prodOf f1) := by
  have hm := prodOf_mono f1_mono
  have hs := prodOf_sameFaces f1_mono
  refine ⟨hm, fun r s => ?_, fun hd => ?_⟩
  · show f1 r univ ∧ f1 univ s ↔ prodOf f1 r univ ∧ prodOf f1 univ s
    exact and_congr (hs.1 r).symm (hs.2 s).symm
  · -- `f1` has the faces of `prodOf f1`
    have hs' : SameFaces (prodOf f1) f1 :=
      ⟨fun r => (hs.1 r).symm, fun s => (hs.2 s).symm⟩
    have key := (hd f1 f1_mono hs' {A} {q}).2
    apply f1_f2_differ.1
    apply key
    exact ⟨by show f1 {A} univ; unfold f1; decide, by show f1 univ {q}; unfold f1; decide⟩

end Witness

/-! ## Part 2: fault units -/

section Faults

variable {G M U : Type*} [DecidableEq U]
variable (c : G → Set M) (u : G → U) (C : Set M)

/-- The entailment warrant: the contents of the grounds in `T` jointly entail `C`. -/
def Entails (T : Finset G) : Prop := ∀ m, (∀ g ∈ T, m ∈ c g) → m ∈ C

theorem entails_mono {T T' : Finset G} (h : T ⊆ T') : Entails c C T → Entails c C T' :=
  fun hE m hm => hE m fun g hg => hm g (h hg)

/-- An admitted state: at most `k` faulty units, and every present ground whose unit is
sound is true at `m`. -/
def Admitted (k : ℕ) (T : Finset G) (m : M) (F : Finset U) : Prop :=
  F.card ≤ k ∧ ∀ g ∈ T, u g ∉ F → m ∈ c g

/-- `C` is established by the present grounds `T` under fault bound `k`: `C` holds in every
admitted state `(m, F)` satisfying `cond`.  By default `cond` is no condition, and this is
establishment outright.  Established given that unit `v` is faulty is the case
`fun _ F => v ∈ F` (only states with `v ∈ F` are admitted); established given that `v` is sound
is the case `fun _ F => v ∉ F`. -/
def Established (k : ℕ) (T : Finset G) (cond : M → Finset U → Prop := fun _ _ => True) : Prop :=
  ∀ m F, cond m F → Admitted c u k T m F → m ∈ C

/-- (2a) Established iff the entailment warrant survives the withdrawal of the grounds of
every set of at most `k` units. -/
theorem established_iff_survives (k : ℕ) (T : Finset G) :
    Established c u C k T ↔
      ∀ F : Finset U, F.card ≤ k → Entails c C (T.filter (fun g => u g ∉ F)) := by
  constructor
  · intro h F hF m hm
    exact h m F trivial ⟨hF, fun g hg hu => hm g (mem_filter.2 ⟨hg, hu⟩)⟩
  · rintro h m F - ⟨hF, hm⟩
    exact h F hF m fun g hg => hm g (mem_filter.1 hg).1 (mem_filter.1 hg).2

/-- Fault resistance always implies resistance to withdrawing any `≤ k` grounds. -/
theorem established_imp_withdrawals [DecidableEq G] {k : ℕ} {T : Finset G}
    (h : Established c u C k T) (W : Finset G) (hW : W.card ≤ k) : Entails c C (T \ W) := by
  have := (established_iff_survives c u C k T).1 h (W.image u) ((card_image_le).trans hW)
  refine entails_mono c C (fun g hg => ?_) this
  rw [mem_filter] at hg
  rw [mem_sdiff]
  exact ⟨hg.1, fun hgW => hg.2 (mem_image_of_mem u hgW)⟩

/-- (2b) When each ground is its own producer (`u` injective), established iff the
entailment warrant survives every withdrawal of at most `k` grounds. -/
theorem established_iff_withdrawals [DecidableEq G] (hu : Function.Injective u) (k : ℕ)
    (T : Finset G) :
    Established c u C k T ↔ ∀ W : Finset G, W.card ≤ k → Entails c C (T \ W) := by
  refine ⟨fun h => established_imp_withdrawals c u C h, fun h => ?_⟩
  rw [established_iff_survives]
  intro F hF
  have hW : (T.filter (fun g => u g ∈ F)).card ≤ k :=
    (card_le_card_of_injOn u (fun g hg => (mem_filter.1 hg).2) hu.injOn).trans hF
  refine entails_mono c C (fun g hg => ?_) (h _ hW)
  rw [mem_sdiff, mem_filter] at hg
  rw [mem_filter]
  exact ⟨hg.1, fun hF' => hg.2 ⟨hg.1, hF'⟩⟩

/-! ## Part 3: withdrawing a ground, establishing a fault -/

/-- (3a) Withdrawing grounds can only lose establishment. -/
theorem established_of_subset {k : ℕ} {T T' : Finset G} (hT : T ⊆ T')
    (h : Established c u C k T) : Established c u C k T' :=
  fun m F _ ⟨hF, hm⟩ => h m F trivial ⟨hF, fun g hg hu => hm g (hT hg) hu⟩

/-- Learning a fault never loses establishment. -/
theorem establishedGiven_of_established {v : U} {k : ℕ} {T : Finset G}
    (h : Established c u C k T) : Established c u C k T (fun _ F => v ∈ F) :=
  fun m F _ hA => h m F trivial hA

/-- With bound `0`, a fault cannot be admitted, so everything is established given it. -/
theorem establishedGiven_zero (v : U) (T : Finset G) :
    Established c u C 0 T (fun _ F => v ∈ F) := by
  rintro m F hv ⟨hF, -⟩
  exact absurd (card_pos.2 ⟨v, hv⟩) (by omega)

/-- (3b) Establishing that unit `v` is faulty = withdrawing all of `v`'s grounds and spending
one unit of the fault bound. -/
theorem establishedGiven_succ_iff (v : U) (k : ℕ) (T : Finset G) :
    Established c u C (k + 1) T (fun _ F => v ∈ F) ↔
      Established c u C k (T.filter (fun g => u g ≠ v)) := by
  constructor
  · rintro h m F - ⟨hF, hm⟩
    refine h m (insert v F) (mem_insert_self _ _)
      ⟨(card_insert_le _ _).trans (by omega), fun g hg hu => ?_⟩
    refine hm g (mem_filter.2 ⟨hg, fun e => hu (e ▸ mem_insert_self _ _)⟩) ?_
    exact fun h' => hu (mem_insert_of_mem h')
  · rintro h m F hv ⟨hF, hm⟩
    refine h m (F.erase v) trivial ⟨?_, fun g hg hu => ?_⟩
    · rw [card_erase_of_mem hv]; omega
    · rw [mem_filter] at hg
      exact hm g hg.1 fun h' => hu (mem_erase.2 ⟨hg.2, h'⟩)

/-- (3b) in the form `k ≥ 1`, `k - 1`. -/
theorem establishedGiven_iff (v : U) {k : ℕ} (hk : 1 ≤ k) (T : Finset G) :
    Established c u C k T (fun _ F => v ∈ F) ↔
      Established c u C (k - 1) (T.filter (fun g => u g ≠ v)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simpa using establishedGiven_succ_iff c u C v j T

end Faults

/-- Bridge to the release: the entailment warrant is `Cascade.Support.Excludes` with base
`univ`, premises the contents, `q = id`, and excluded answers `Cᶜ`. -/
theorem entails_iff_excludes {G M : Type} (c : G → Set M) (C : Set M) (T : Finset G) :
    Entails c C T ↔
      Cascade.Support.Excludes Set.univ (fun g m => m ∈ c g) id Cᶜ (↑T : Set G) := by
  simp [Entails, Cascade.Support.Excludes, Cascade.Support.fam]

/-! ### (2c), (3c) Witnesses -/

section FaultWitness

/-- Three grounds; a world says which are true; the conclusion is "at least two true". -/
abbrev World3 := Fin 3 → Bool

def c3 (g : Fin 3) : Set World3 := {m | m g = true}

def C3 : Set World3 := {m | (m 0 && m 1) || (m 0 && m 2) || (m 1 && m 2)}

/-- The triple's entailment warrant holds exactly on the sets with at least two grounds. -/
theorem c3_entails_iff (T : Finset (Fin 3)) : Entails c3 C3 T ↔ 2 ≤ T.card := by
  revert T
  unfold Entails c3 C3
  decide

/-- (2c) Each ground its own producer, `k = 1`: established. -/
theorem triple_injective_established : Established c3 id C3 1 univ := by
  rw [established_iff_withdrawals c3 id C3 Function.injective_id]
  intro W hW
  rw [c3_entails_iff]
  revert W
  decide

/-- The shared-producer assignment: `a` and `b` share unit `0`, `c` has unit `1`. -/
def u3 : Fin 3 → Fin 2 := ![0, 0, 1]

/-- (2c) `a` and `b` share a producer, `k = 1`: not established. -/
theorem triple_shared_not_established : ¬ Established c3 u3 C3 1 univ := by
  rw [established_iff_survives]
  intro h
  have := h {0} (by decide)
  rw [c3_entails_iff] at this
  revert this
  decide

/-- Copies: two grounds, each alone entailing the conclusion. -/
def cc (_ : Fin 2) : Set Bool := {true}

def Cc : Set Bool := {true}

theorem cc_entails_iff (T : Finset (Fin 2)) : Entails cc Cc T ↔ T.Nonempty := by
  constructor
  · intro h
    by_contra hT
    rw [not_nonempty_iff_eq_empty] at hT
    subst hT
    have := h false (by simp)
    simp [Cc] at this
  · rintro ⟨g, hg⟩ m hm
    simpa [cc, Cc] using hm g hg

/-- (2c, 3c) Copies with distinct producers, `k = 1`: established. -/
theorem copies_distinct_established : Established cc id Cc 1 univ := by
  rw [established_iff_withdrawals cc id Cc Function.injective_id]
  intro W hW
  rw [cc_entails_iff]
  revert W
  decide

/-- (2c) Copies with one producer, `k = 1`: not established. -/
theorem copies_same_not_established : ¬ Established cc (fun _ => ()) Cc 1 univ := by
  intro h
  have := h false {()} trivial ⟨by decide, fun g _ hu => absurd (mem_singleton_self _) hu⟩
  simp [Cc] at this

/-- (3c) Withdrawing `r0` reopens the question. -/
theorem copies_withdraw_reopens : ¬ Established cc id Cc 1 {1} := by
  intro h
  have := h false {1} trivial ⟨by decide, fun g hg hu => by
    rw [mem_singleton] at hg; subst hg; exact absurd (mem_singleton_self _) hu⟩
  simp [Cc] at this

/-- (3c) Establishing that `r0`'s producer is faulty leaves the conclusion established:
the other producer is thereby sound. -/
theorem copies_fault_keeps : Established cc id Cc 1 univ (fun _ F => 0 ∈ F) := by
  rw [establishedGiven_succ_iff, established_iff_survives]
  intro F hF
  rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF), cc_entails_iff]
  decide

/-- (3c) Summary: withdrawing `r0` and establishing its producer faulty come apart. -/
theorem withdrawal_vs_fault :
    Established cc id Cc 1 univ ∧ ¬ Established cc id Cc 1 {1} ∧
      Established cc id Cc 1 univ (fun _ F => 0 ∈ F) :=
  ⟨copies_distinct_established, copies_withdraw_reopens, copies_fault_keeps⟩

end FaultWitness

/-! ## Part 4: kinds of additivity of a ground -/

section KindsOfAdditivity

variable {G M U : Type*} [DecidableEq U] [DecidableEq G]
variable (c : G → Set M) (u : G → U) (C : Set M)

/-- `b` is needed now: the present grounds entail `C`, and without `b` they do not. -/
def PresentAdditive (b : G) (T : Finset G) : Prop :=
  Entails c C T ∧ ¬ Entails c C (T.erase b)

/-- `b` raises fault resistance at some level. -/
def FaultAdditive (b : G) (T : Finset G) : Prop :=
  ∃ k, Established c u C k T ∧ ¬ Established c u C k (T.erase b)

/-- `b` becomes indispensable after some withdrawal not touching `b`. -/
def Reserve (b : G) (T : Finset G) : Prop :=
  ∃ W ⊆ T, b ∉ W ∧ Entails c C (T \ W) ∧ ¬ Entails c C ((T \ W).erase b)

/-- With fault bound `0`, establishment is entailment. -/
theorem established_zero_iff (T : Finset G) :
    Established c u C 0 T ↔ Entails c C T := by
  rw [established_iff_survives]
  constructor
  · intro h
    simpa using h ∅ (by simp)
  · intro h F hF
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF)]
    simpa using h

/-- Reserve, restated: `b` is indispensable in some entailing subset of `T`. -/
theorem reserve_iff {b : G} {T : Finset G} :
    Reserve c C b T ↔
      ∃ S ⊆ T, b ∈ S ∧ Entails c C S ∧ ¬ Entails c C (S.erase b) := by
  constructor
  · rintro ⟨W, -, -, hE, hn⟩
    refine ⟨T \ W, sdiff_subset, ?_, hE, hn⟩
    by_contra hb
    rw [Finset.erase_eq_self.2 hb] at hn
    exact hn hE
  · rintro ⟨S, hS, hb, hE, hn⟩
    refine ⟨T \ S, sdiff_subset, fun h => (mem_sdiff.1 h).2 hb, ?_, ?_⟩ <;>
      rwa [Finset.sdiff_sdiff_eq_self hS]

/-- (4a) Needed now implies raising fault resistance (at bound `0`). -/
theorem PresentAdditive.faultAdditive {b : G} {T : Finset G}
    (h : PresentAdditive c C b T) : FaultAdditive c u C b T :=
  ⟨0, (established_zero_iff c u C T).2 h.1,
    fun h' => h.2 ((established_zero_iff c u C _).1 h')⟩

/-- (4b) Raising fault resistance implies being a reserve (for any unit assignment). -/
theorem FaultAdditive.reserve {b : G} {T : Finset G} (h : FaultAdditive c u C b T) :
    Reserve c C b T := by
  obtain ⟨k, hT, hTb⟩ := h
  rw [established_iff_survives] at hT hTb
  obtain ⟨F, hF⟩ := not_forall.1 hTb
  rw [Classical.not_imp] at hF
  obtain ⟨hFk, hne⟩ := hF
  have hE := hT F hFk
  have hub : u b ∉ F := by
    intro hb
    apply hne
    have : (T.erase b).filter (fun g => u g ∉ F) = T.filter (fun g => u g ∉ F) := by
      ext g
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hg⟩, hu⟩
        exact ⟨hg, hu⟩
      · rintro ⟨hg, hu⟩
        refine ⟨⟨fun e => hu ?_, hg⟩, hu⟩
        rw [e]
        exact hb
    rw [this]
    exact hE
  refine ⟨T.filter (fun g => u g ∈ F), filter_subset _ _,
    fun hb => hub (mem_filter.1 hb).2, ?_, ?_⟩
  · have : T \ T.filter (fun g => u g ∈ F) = T.filter (fun g => u g ∉ F) := by
      ext g
      simp only [mem_sdiff, mem_filter]
      tauto
    rw [this]
    exact hE
  · have : (T \ T.filter (fun g => u g ∈ F)).erase b =
        (T.erase b).filter (fun g => u g ∉ F) := by
      ext g
      simp only [mem_sdiff, mem_filter, mem_erase]
      tauto
    rw [this]
    exact hne

/-- (4d) Copy lemma: a ground `b` from the same unit as a present ground `a ≠ b`, saying
no more than `a` (`c a ⊆ c b`), never changes establishment at any fault bound. -/
theorem established_erase_copy {a b : G} {T : Finset G} (k : ℕ) (hu : u b = u a)
    (ha : a ∈ T) (hab : a ≠ b) (hc : c a ⊆ c b) :
    Established c u C k T ↔ Established c u C k (T.erase b) := by
  refine ⟨fun h => ?_, established_of_subset c u C (erase_subset _ _)⟩
  rintro m F - ⟨hF, hm⟩
  refine h m F trivial ⟨hF, fun g hg hg' => ?_⟩
  by_cases hgb : g = b
  · subst hgb
    exact hc (hm a (mem_erase.2 ⟨hab, ha⟩) (by rw [← hu]; exact hg'))
  · exact hm g (mem_erase.2 ⟨hgb, hg⟩) hg'

/-- (4d) Hence such a `b` is never fault-additive. -/
theorem not_faultAdditive_of_copy {a b : G} {T : Finset G} (hu : u b = u a)
    (ha : a ∈ T) (hab : a ≠ b) (hc : c a ⊆ c b) : ¬ FaultAdditive c u C b T :=
  fun ⟨k, h1, h2⟩ => h2 ((established_erase_copy c u C k hu ha hab hc).1 h1)

end KindsOfAdditivity

/-! ### (4c), (4e) Witnesses -/

section KindsWitness

/-- (4c) In the 2-of-3 model with each ground its own producer, every ground is
fault-additive and none is present-additive. -/
theorem triple_faultAdditive_not_present (g : Fin 3) :
    FaultAdditive c3 id C3 g univ ∧ ¬ PresentAdditive c3 C3 g univ := by
  have key : ∀ g : Fin 3,
      ¬ ∀ W : Finset (Fin 3), W.card ≤ 1 → 2 ≤ ((univ.erase g) \ W).card := by
    decide
  have key2 : ∀ g : Fin 3, 2 ≤ (univ.erase g).card := by decide
  refine ⟨⟨1, triple_injective_established, fun h => key g ?_⟩, fun h => ?_⟩
  · rw [established_iff_withdrawals c3 id C3 Function.injective_id] at h
    intro W hW
    exact (c3_entails_iff _).1 (h W hW)
  · exact h.2 ((c3_entails_iff _).2 (key2 g))

/-- Shared support: `a` (ground 0) is a photograph on which the alternative reports
`b` (1) and `c` (2) both rest; the conclusion holds iff `a` and one of `b`, `c` hold. -/
def CS : Set World3 := {m | m 0 && (m 1 || m 2)}

theorem cS_entails_iff (T : Finset (Fin 3)) :
    Entails c3 CS T ↔ 0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T) := by
  revert T
  unfold Entails c3 CS
  decide

theorem shared_not_established_succ (k : ℕ) (T : Finset (Fin 3)) :
    ¬ Established c3 id CS (k + 1) T := by
  rw [established_iff_survives]
  intro h
  have := h {0} (by simp)
  rw [cS_entails_iff] at this
  simp at this

/-- (4c) Shared support: `b` is a reserve but not fault-additive; at every bound,
establishment with and without `b` agree. -/
theorem shared_support_reserve_not_fault :
    Reserve c3 CS 1 univ ∧
      (∀ k, Established c3 id CS k univ ↔ Established c3 id CS k (univ.erase 1)) ∧
      ¬ FaultAdditive c3 id CS 1 univ := by
  have hk : ∀ k, Established c3 id CS k univ ↔ Established c3 id CS k (univ.erase 1) := by
    intro k
    cases k with
    | zero =>
      rw [established_zero_iff, established_zero_iff, cS_entails_iff, cS_entails_iff]
      decide
    | succ k =>
      exact iff_of_false (shared_not_established_succ k _) (shared_not_established_succ k _)
  refine ⟨?_, hk, fun ⟨k, h1, h2⟩ => h2 ((hk k).1 h1)⟩
  rw [reserve_iff]
  refine ⟨{0, 1}, subset_univ _, by decide, ?_, ?_⟩
  · rw [cS_entails_iff]; decide
  · rw [cS_entails_iff]; decide

/-- (4c) Copy under one producer: `r1` is a reserve but not fault-additive. -/
theorem copy_one_producer_reserve_not_fault :
    Reserve cc Cc 1 univ ∧ ¬ FaultAdditive cc (fun _ => ()) Cc 1 univ := by
  refine ⟨?_, not_faultAdditive_of_copy cc (fun _ => ()) Cc (a := 0) rfl (mem_univ _)
    (by decide) (fun _ h => h)⟩
  rw [reserve_iff]
  refine ⟨{1}, subset_univ _, mem_singleton_self _, ?_, ?_⟩
  · rw [cc_entails_iff]; decide
  · rw [cc_entails_iff]; decide

/-- Shared identification: `x` (0) "the photographed pipe is cracked", `y` (1) "the
photographed pipe is in service", `i` (2) "both photographs are of the same pipe";
the conclusion "some in-service pipe is cracked" needs all three. -/
def CI : Set World3 := {m | m 0 && m 1 && m 2}

/-- `x` and `i` share a producing unit. -/
def uI : Fin 3 → Fin 2 := ![0, 1, 0]

theorem cI_entails_iff (T : Finset (Fin 3)) :
    Entails c3 CI T ↔ 0 ∈ T ∧ 1 ∈ T ∧ 2 ∈ T := by
  revert T
  unfold Entails c3 CI
  decide

/-- (4e) Sharing a producer does not preclude additivity: `i` shares its unit with `x`,
yet is present-additive and fault-additive; the copy lemma does not apply because
`i`'s content is not implied by `x`'s. -/
theorem shared_identification_additive :
    uI 2 = uI 0 ∧ PresentAdditive c3 CI 2 univ ∧ FaultAdditive c3 uI CI 2 univ ∧
      ¬ c3 0 ⊆ c3 2 := by
  have hp : PresentAdditive c3 CI 2 univ := by
    refine ⟨?_, ?_⟩ <;> rw [cI_entails_iff] <;> decide
  refine ⟨rfl, hp, hp.faultAdditive c3 uI CI, fun h => ?_⟩
  have := @h (fun j => decide (j ≠ 2)) (by simp [c3])
  simp [c3] at this

end KindsWitness

/-! ## Part 5: inconsistency as evidence of fault, soundness, unit transversals -/

section UnitEvidence

variable {G M U : Type*} [DecidableEq U]
variable (c : G → Set M) (u : G → U) (C : Set M)

/-- The present grounds of unit `v` are jointly inconsistent. -/
def UnitInconsistent (v : U) (T : Finset G) : Prop :=
  ∀ m, ¬ ∀ g ∈ T, u g = v → m ∈ c g

/-- The present grounds of units `v` and `w` are jointly inconsistent. -/
def PairInconsistent (v w : U) (T : Finset G) : Prop :=
  ∀ m, ¬ ∀ g ∈ T, (u g = v ∨ u g = w) → m ∈ c g

/-- (5a) A unit whose present grounds are inconsistent is faulty in every admitted state. -/
theorem mem_of_unitInconsistent {v : U} {k : ℕ} {T : Finset G} {m : M} {F : Finset U}
    (hv : UnitInconsistent c u v T) (hA : Admitted c u k T m F) : v ∈ F := by
  by_contra hvF
  exact hv m fun g hg hgv => hA.2 g hg (by rw [hgv]; exact hvF)

/-- (5a) Hence establishment equals establishment given `v` faulty. -/
theorem established_iff_given_of_unitInconsistent {v : U} {k : ℕ} {T : Finset G}
    (hv : UnitInconsistent c u v T) :
    Established c u C k T ↔ Established c u C k T (fun _ F => v ∈ F) :=
  ⟨establishedGiven_of_established c u C,
    fun h m F _ hA => h m F (mem_of_unitInconsistent c u hv hA) hA⟩

/-- (5a) For `k ≥ 1`: an internally inconsistent unit is withdrawn and costs one unit of
the bound. -/
theorem established_iff_withdraw_of_unitInconsistent {v : U} {k : ℕ} {T : Finset G}
    (hv : UnitInconsistent c u v T) (hk : 1 ≤ k) :
    Established c u C k T ↔ Established c u C (k - 1) (T.filter (fun g => u g ≠ v)) :=
  (established_iff_given_of_unitInconsistent c u C hv).trans
    (establishedGiven_iff c u C v hk T)

/-- (5a) With bound `0`, an internally inconsistent unit leaves no admitted state. -/
theorem not_admitted_zero_of_unitInconsistent {v : U} {T : Finset G}
    (hv : UnitInconsistent c u v T) (m : M) (F : Finset U) : ¬ Admitted c u 0 T m F := by
  intro hA
  have h1 := card_pos.2 ⟨v, mem_of_unitInconsistent c u hv hA⟩
  have h2 := hA.1
  omega

/-- (5a) ... so at bound `0` every conclusion is (vacuously) established. -/
theorem established_zero_of_unitInconsistent {v : U} {T : Finset G}
    (hv : UnitInconsistent c u v T) : Established c u C 0 T :=
  fun m F _ hA => absurd hA (not_admitted_zero_of_unitInconsistent c u hv m F)

/-- (5b) Joint inconsistency of two units: every admitted state counts one of them faulty. -/
theorem mem_or_mem_of_pairInconsistent {v w : U} {k : ℕ} {T : Finset G} {m : M}
    {F : Finset U} (h : PairInconsistent c u v w T) (hA : Admitted c u k T m F) :
    v ∈ F ∨ w ∈ F := by
  by_contra hc
  rw [not_or] at hc
  refine h m fun g hg hgvw => hA.2 g hg ?_
  rcases hgvw with e | e
  · rw [e]; exact hc.1
  · rw [e]; exact hc.2

/-- (5b) Joint inconsistency licenses reasoning by cases: established iff established
given `v` faulty and established given `w` faulty. -/
theorem established_iff_both_given {v w : U} {k : ℕ} {T : Finset G}
    (h : PairInconsistent c u v w T) :
    Established c u C k T ↔
      Established c u C k T (fun _ F => v ∈ F) ∧ Established c u C k T (fun _ F => w ∈ F) :=
  ⟨fun h' => ⟨establishedGiven_of_established c u C h', establishedGiven_of_established c u C h'⟩,
    fun ⟨h1, h2⟩ m F _ hA => (mem_or_mem_of_pairInconsistent c u h hA).elim
      (fun hv => h1 m F hv hA) (fun hw => h2 m F hw hA)⟩

/-- (5b) "At least one of two is faulty": established at bound `k + 1` iff established at
bound `k` after withdrawing `v`'s grounds AND after withdrawing `w`'s grounds. -/
theorem established_succ_iff_of_pairInconsistent {v w : U} {k : ℕ} {T : Finset G}
    (h : PairInconsistent c u v w T) :
    Established c u C (k + 1) T ↔
      Established c u C k (T.filter (fun g => u g ≠ v)) ∧
        Established c u C k (T.filter (fun g => u g ≠ w)) := by
  rw [established_iff_both_given c u C h, establishedGiven_succ_iff, establishedGiven_succ_iff]

/-- (5c) Establishing `v` sound: survival of every withdrawal of at most `k` units other
than `v`. -/
theorem establishedSound_iff (v : U) (k : ℕ) (T : Finset G) :
    Established c u C k T (fun _ F => v ∉ F) ↔
      ∀ F : Finset U, F.card ≤ k → v ∉ F → Entails c C (T.filter (fun g => u g ∉ F)) := by
  constructor
  · intro h F hF hv m hm
    exact h m F hv ⟨hF, fun g hg hu => hm g (mem_filter.2 ⟨hg, hu⟩)⟩
  · rintro h m F hv ⟨hF, hm⟩
    exact h F hF hv m fun g hg => hm g (mem_filter.1 hg).1 (mem_filter.1 hg).2

/-- (5c) Same, as: `v`'s grounds are hard constraints, the bound `k` acts on the rest. -/
theorem establishedSound_iff_erase (v : U) (k : ℕ) (T : Finset G) :
    Established c u C k T (fun _ F => v ∉ F) ↔
      ∀ F : Finset U, F.card ≤ k → Entails c C (T.filter (fun g => u g ∉ F.erase v)) := by
  rw [establishedSound_iff]
  constructor
  · intro h F hF
    exact h (F.erase v) ((card_erase_le).trans hF) (fun h' => (mem_erase.1 h').1 rfl)
  · intro h F hF hv
    have := h F hF
    rwa [Finset.erase_eq_self.2 hv] at this

/-- (5c) Established iff established in both cases: `v` sound and `v` faulty. -/
theorem established_iff_sound_and_given (v : U) (k : ℕ) (T : Finset G) :
    Established c u C k T ↔
      Established c u C k T (fun _ F => v ∉ F) ∧ Established c u C k T (fun _ F => v ∈ F) := by
  constructor
  · intro h
    exact ⟨fun m F _ hA => h m F trivial hA, fun m F _ hA => h m F trivial hA⟩
  · rintro ⟨h1, h2⟩ m F - hA
    by_cases hv : v ∈ F
    · exact h2 m F hv hA
    · exact h1 m F hv hA

/-- (5c) Combined with (3b). -/
theorem established_succ_iff_sound_and_withdraw (v : U) (k : ℕ) (T : Finset G) :
    Established c u C (k + 1) T ↔
      Established c u C (k + 1) T (fun _ F => v ∉ F) ∧
        Established c u C k (T.filter (fun g => u g ≠ v)) := by
  rw [established_iff_sound_and_given c u C v, establishedGiven_succ_iff]

/-- (5d) Unit-transversal form: established iff every set of units meeting (through `u`)
every entailing subset of `T` has more than `k` units. -/
theorem established_iff_transversal (k : ℕ) (T : Finset G) :
    Established c u C k T ↔
      ∀ F : Finset U, (∀ S ⊆ T, Entails c C S → ∃ g ∈ S, u g ∈ F) → k < F.card := by
  rw [established_iff_survives]
  constructor
  · intro h F hF
    by_contra hk
    obtain ⟨g, hg, hgF⟩ := hF _ (filter_subset _ _) (h F (not_lt.1 hk))
    exact (mem_filter.1 hg).2 hgF
  · intro h F hFk
    by_contra hE
    have hlt : k < F.card := h F fun S hS hSE => by
      by_contra hno
      apply hE
      exact entails_mono c C
        (fun g hg => mem_filter.2 ⟨hS hg, fun hgF => hno ⟨g, hg, hgF⟩⟩) hSE
    omega

end UnitEvidence

/-! ### (5b), (5c) Witnesses -/

section UnitEvidenceWitness

/-- Worlds `(P, Q)`. Ground 0 says `P`, ground 1 says `¬P`, ground 2 says `Q`; each its own
unit. -/
def cX (g : Fin 3) : Set (Bool × Bool) :=
  {m | if g = 0 then m.1 = true else if g = 1 then m.1 = false else m.2 = true}

/-- Conclusion `Q`. -/
def CX : Set (Bool × Bool) := {m | m.2 = true}

theorem cX_entails_iff (T : Finset (Fin 3)) :
    Entails cX CX T ↔ 2 ∈ T ∨ (0 ∈ T ∧ 1 ∈ T) := by
  revert T
  unfold Entails cX CX
  decide

theorem cX_pairInconsistent : PairInconsistent cX id 0 1 univ := by
  intro m h
  have h0 := h 0 (mem_univ _) (Or.inl rfl)
  have h1 := h 1 (mem_univ _) (Or.inr rfl)
  simp [cX] at h0 h1
  simp [h0] at h1

/-- (5b) The conflict between units 0 and 1 spends one unit of the bound, so with `k = 1`
unit 2 is sound and `Q` is established; but neither conflicting unit may be withdrawn
on its own: withdrawing either one's grounds at the same bound loses `Q`. -/
theorem conflict_witness :
    Established cX id CX 1 univ ∧
      ¬ Established cX id CX 1 (univ.filter (fun g => id g ≠ 0)) ∧
      ¬ Established cX id CX 1 (univ.filter (fun g => id g ≠ 1)) := by
  refine ⟨(established_succ_iff_of_pairInconsistent cX id CX (k := 0) cX_pairInconsistent).2
    ⟨(established_zero_iff cX id CX _).2 ?_, (established_zero_iff cX id CX _).2 ?_⟩, ?_, ?_⟩
  · rw [cX_entails_iff]; decide
  · rw [cX_entails_iff]; decide
  · rw [established_iff_survives]
    intro h
    have := h {2} (by decide)
    rw [cX_entails_iff] at this
    revert this
    decide
  · rw [established_iff_survives]
    intro h
    have := h {2} (by decide)
    rw [cX_entails_iff] at this
    revert this
    decide

/-- (5c) One report, `k = 1`: not established, but established once its producer is
established sound. -/
theorem one_report_sound :
    ¬ Established cc id Cc 1 {1} ∧ Established cc id Cc 1 {1} (fun _ F => 1 ∉ F) := by
  refine ⟨copies_withdraw_reopens, ?_⟩
  rintro m F hv ⟨-, hm⟩
  have := hm 1 (mem_singleton_self _) hv
  simpa [cc, Cc] using this

end UnitEvidenceWitness

end CascadeResearch.Additivity
