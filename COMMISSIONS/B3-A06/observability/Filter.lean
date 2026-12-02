import Cascade.Sufficiency
import Mathlib.Tactic

/-!
# Recursive updating of possible states and of selected answers (B3-A06, on locked N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

**Source.**  Bertsekas & Rhodes (1971), IEEE TAC 16, 117–128 (author-hosted copy): the set of
states compatible with the observations and with bounded uncertainty, `X(t|t)`, computed
recursively (filtering `T = 0`, prediction `T > 0`).  Under *energy* (summed) constraints the set
is an ellipsoid whose recursion carries a data-dependent scalar `δ²(t)` (Prop. 1); under
*instantaneous* (per-step) constraints the exact set is convex but in general not an ellipsoid, and
the paper derives an *outer* bounding ellipsoid (Lemmas 1–2, Prop. 4).

**What is compared.**  A step relation `R` (dynamics with bounded disturbance) and an observation
relation `Obs` (reading with bounded error) on an arbitrary carrier.  N-r2 supplies restriction by
evidence (`Cascade.Family.restrict`), the field of a question, and the exact image-update criterion
`Cascade.Sufficiency.image_update_iff`.

* `consistent_eq_filt`: the states compatible with an initial family and a record of readings are
  computed exactly by alternating *successor* and *restriction*.  The family of possible states is
  a sufficient retained record when the uncertainty is per-step (Markov).
* `post_image_update_iff`: the image of the successor family under a view is a function of the
  retained image, for every family, iff the view is *lumpable* for the step.  This is the
  successor-step companion of `image_update_iff`.
* `view_filter_of`: lumpability plus N-r2's fibre-uniform recognition give an exact one-step
  filter of the view, and then of any question factoring through it (`updated_field_view`,
  reused).
* `energy_record_insufficient`: with a summed disturbance budget the possible-state set is not a
  sufficient record; the residual budget must be retained.  The supply is the uncertainty model.
* `outer_sound`, `outer_inconclusive`, `outer_hides_inconsistency`: an outer approximation keeps a
  universal tolerance verdict but can lose a settled verdict and can conceal an empty family.
* `estimate_outside_family`: a mean of possible states need not be a possible state.
-/

namespace B3A06.Filter

open Cascade.Answer Cascade.Family Cascade.Sufficiency

variable {M O V A : Type}

/-! ## 1. Possible states under a record -/

/-- The successor family under a step relation. -/
def post (R : M → M → Prop) (Γ : Set M) : Set M := {m' | ∃ m ∈ Γ, R m m'}

theorem post_mono (R : M → M → Prop) {Γ Γ' : Set M} (h : Γ ⊆ Γ') : post R Γ ⊆ post R Γ' :=
  fun _ ⟨m, hm, hr⟩ => ⟨m, h hm, hr⟩

/-- States at time `k` reached by some trajectory that starts in `Γ₀`, takes admitted steps and
whose readings are compatible with `y 0, …, y k`. -/
def consistent (R : M → M → Prop) (Obs : M → O → Prop) (Γ₀ : Set M) (y : ℕ → O) (k : ℕ) :
    Set M :=
  {m | ∃ x : ℕ → M, x 0 ∈ Γ₀ ∧ (∀ i < k, R (x i) (x (i + 1))) ∧ (∀ i ≤ k, Obs (x i) (y i)) ∧
    x k = m}

/-- The recursive filter: restrict, then alternate successor and restriction. -/
def filt (R : M → M → Prop) (Obs : M → O → Prop) (Γ₀ : Set M) (y : ℕ → O) : ℕ → Set M
  | 0 => restrict Γ₀ (fun m => Obs m (y 0))
  | k + 1 => restrict (post R (filt R Obs Γ₀ y k)) (fun m => Obs m (y (k + 1)))

/-- **Exact set recursion.**  With per-step uncertainty, the compatible states are computed by
the filter: the current family of possible states is a sufficient record for every later
reading. -/
theorem consistent_eq_filt (R : M → M → Prop) (Obs : M → O → Prop) (Γ₀ : Set M) (y : ℕ → O) :
    ∀ k, consistent R Obs Γ₀ y k = filt R Obs Γ₀ y k := by
  intro k
  induction k with
  | zero =>
    ext m; constructor
    · rintro ⟨x, h0, -, hobs, rfl⟩; exact ⟨h0, hobs 0 le_rfl⟩
    · rintro ⟨hm, ho⟩
      exact ⟨fun _ => m, hm, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i hi => by rw [Nat.le_zero.1 hi]; exact ho, rfl⟩
  | succ k ih =>
    ext m; constructor
    · rintro ⟨x, h0, hR, hobs, rfl⟩
      refine ⟨⟨x k, ?_, hR k (Nat.lt_succ_self k)⟩, hobs (k + 1) le_rfl⟩
      rw [← ih]
      exact ⟨x, h0, fun i hi => hR i (Nat.lt_succ_of_lt hi),
        fun i hi => hobs i (Nat.le_succ_of_le hi), rfl⟩
    · rintro ⟨⟨m₀, hm₀, hr⟩, ho⟩
      rw [← ih] at hm₀
      obtain ⟨x, h0, hR, hobs, rfl⟩ := hm₀
      refine ⟨fun i => if i = k + 1 then m else x i, ?_, ?_, ?_, by simp⟩
      · simpa using h0
      · intro i hi
        by_cases hik : i = k
        · subst hik; simpa using hr
        · have hi' : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hik
          simp only [show i ≠ k + 1 by omega, show i + 1 ≠ k + 1 by omega, ite_false]
          exact hR i hi'
      · intro i hi
        by_cases hik : i = k + 1
        · subst hik; simpa using ho
        · simp only [hik, ite_false]; exact hobs i (by omega)

/-! ## 2. When a view of the possible states updates by itself -/

/-- **Lumpability is exact prediction of a view.**  The successor family's image under `α` is a
function of the retained image, for every family in `D`, iff situations with the same view have
successor sets with the same view.  (Successor-step companion of `image_update_iff`.) -/
theorem post_image_update_iff (D : Set M) (R : M → M → Prop) (α : M → V) :
    (∃ Φ : Set V → Set V, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' post R Γ) ↔
      ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → α '' post R {m} = α '' post R {m'} := by
  constructor
  · rintro ⟨Φ, hΦ⟩ m hm m' hm' hα
    rw [← hΦ {m} (Set.singleton_subset_iff.2 hm), ← hΦ {m'} (Set.singleton_subset_iff.2 hm'),
      Set.image_singleton, Set.image_singleton, hα]
  · intro h
    refine ⟨fun S => {v' | ∃ m ∈ D, α m ∈ S ∧ v' ∈ α '' post R {m}}, fun Γ hΓ => ?_⟩
    ext v'; constructor
    · rintro ⟨m, hm, ⟨m₀, hm₀, hα⟩, hv⟩
      rw [h m hm m₀ (hΓ hm₀) hα.symm] at hv
      obtain ⟨n, ⟨p, hp, hr⟩, rfl⟩ := hv
      rw [Set.mem_singleton_iff] at hp; subst hp
      exact ⟨n, ⟨p, hm₀, hr⟩, rfl⟩
    · rintro ⟨n, ⟨m, hm, hr⟩, rfl⟩
      exact ⟨m, hΓ hm, ⟨m, hm, rfl⟩, n, ⟨m, rfl, hr⟩, rfl⟩

/-- **Exact one-step filter of a view and of a factoring question.**  If the view is lumpable on
`D`, successors stay in `D'`, every reading is recognized from the view on `D'`
(N-r2's `Recognizes`, i.e. `image_update_iff`), and the question factors through the view on
`D'`, then the updated field is computed from the retained image and the new reading alone. -/
theorem view_filter_of (D D' : Set M) (R : M → M → Prop) (Obs : M → O → Prop) (α : M → V)
    (q : M → A) (q' : V → A)
    (hlump : ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → α '' post R {m} = α '' post R {m'})
    (hpost : post R D ⊆ D') (hrec : ∀ y, Recognizes D' α (fun m => Obs m y))
    (hq : SuffOn D' q α q') :
    ∃ Ψ : Set V → O → Set V, ∀ Γ ⊆ D, ∀ y,
      Ψ (α '' Γ) y = α '' restrict (post R Γ) (fun m => Obs m y) ∧
      Field (restrict (post R Γ) (fun m => Obs m y)) q = q' '' Ψ (α '' Γ) y := by
  obtain ⟨Φ, hΦ⟩ := (post_image_update_iff D R α).2 hlump
  have hU := fun y => (image_update_iff D' α (fun m => Obs m y)).2 (hrec y)
  refine ⟨fun S y => Classical.choose (hU y) (Φ S), fun Γ hΓ y => ?_⟩
  have hsub : post R Γ ⊆ D' := (post_mono R hΓ).trans hpost
  have h1 : Classical.choose (hU y) (Φ (α '' Γ)) =
      α '' restrict (post R Γ) (fun m => Obs m y) := by
    rw [hΦ Γ hΓ]; exact Classical.choose_spec (hU y) _ hsub
  refine ⟨h1, ?_⟩
  rw [updated_field_view hq hsub]
  exact congrArg (q' '' ·) h1.symm

/-! ## 3. A summed disturbance budget: the state set is not a sufficient record

Carrier `ℤ × ℕ`: position and remaining budget.  Each step either stays (free) or moves by one
(costs one unit, if any remains).  The reading is the exact position. -/

/-- One step under a summed budget. -/
def Rb (m m' : ℤ × ℕ) : Prop :=
  (m'.1 = m.1 ∧ m'.2 = m.2) ∨ (1 ≤ m.2 ∧ (m'.1 = m.1 + 1 ∨ m'.1 = m.1 - 1) ∧ m'.2 = m.2 - 1)

/-- Exact reading of the position. -/
def Ob (m : ℤ × ℕ) (y : ℤ) : Prop := m.1 = y

/-- Started at `0` with one unit and read at `0` then `1`: the budget is spent. -/
theorem post_a : restrict (post Rb (restrict {((0 : ℤ), (1 : ℕ))} (fun m => Ob m 0)))
    (fun m => Ob m 1) = {((1 : ℤ), (0 : ℕ))} := by
  ext ⟨x, b⟩
  simp only [restrict, post, Rb, Ob, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨m, ⟨hm, -⟩, hr⟩, hx⟩
    subst hm
    simp only at hr hx
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨(0, 1), ⟨rfl, rfl⟩, Or.inr ⟨le_rfl, Or.inl (by norm_num), rfl⟩⟩, rfl⟩

/-- Started at `1` with one unit and read at `1` twice: the budget is intact. -/
theorem post_b : restrict (post Rb (restrict {((1 : ℤ), (1 : ℕ))} (fun m => Ob m 1)))
    (fun m => Ob m 1) = {((1 : ℤ), (1 : ℕ))} := by
  ext ⟨x, b⟩
  simp only [restrict, post, Rb, Ob, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨m, ⟨hm, -⟩, hr⟩, hx⟩
    subst hm
    simp only at hr hx
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨(1, 1), ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩

/-- **The possible-position record is not sufficient for prediction.**  Two genuine posteriors at
time 1 have the same possible positions `{1}`, but different possible positions one step later;
so no function of the position record predicts (`post_image_update_iff`). -/
theorem energy_record_insufficient :
    Prod.fst '' {((1 : ℤ), (0 : ℕ))} = Prod.fst '' {((1 : ℤ), (1 : ℕ))} ∧
      Prod.fst '' post Rb {((1 : ℤ), (0 : ℕ))} ≠ Prod.fst '' post Rb {((1 : ℤ), (1 : ℕ))} ∧
      ¬ ∃ Φ : Set ℤ → Set ℤ, ∀ Γ : Set (ℤ × ℕ), Φ (Prod.fst '' Γ) = Prod.fst '' post Rb Γ := by
  have hne : Prod.fst '' post Rb {((1 : ℤ), (0 : ℕ))} ≠ Prod.fst '' post Rb {((1 : ℤ), (1 : ℕ))} := by
    intro h
    have h2 : (2 : ℤ) ∈ Prod.fst '' post Rb {((1 : ℤ), (1 : ℕ))} :=
      ⟨(2, 0), ⟨(1, 1), rfl, Or.inr ⟨le_rfl, Or.inl (by norm_num), rfl⟩⟩, rfl⟩
    rw [← h] at h2
    obtain ⟨⟨x, b⟩, ⟨m, hm, hr⟩, hx⟩ := h2
    rw [Set.mem_singleton_iff] at hm; subst hm
    simp only [Rb] at hr hx
    omega
  refine ⟨by simp, hne, fun hΦ => ?_⟩
  have := (post_image_update_iff Set.univ Rb Prod.fst).1
    (let ⟨Φ, h⟩ := hΦ; ⟨Φ, fun Γ _ => h Γ⟩) (1, 0) trivial (1, 1) trivial rfl
  exact hne this

/-- Retaining the residual budget restores an exact record: the identity view is lumpable. -/
theorem augmented_record_exact :
    ∃ Φ : Set (ℤ × ℕ) → Set (ℤ × ℕ), ∀ Γ, Φ (id '' Γ) = id '' post Rb Γ :=
  ⟨fun S => post Rb S, fun Γ => by simp⟩

/-! ## 4. Outer approximations and point estimates -/

/-- **An outer approximation keeps a universal tolerance verdict.** -/
theorem outer_sound {Γ Γp : Set M} (h : Γ ⊆ Γp) (q : M → A) (Acc : Set A)
    (hp : Field Γp q ⊆ Acc) : Field Γ q ⊆ Acc :=
  (Field.mono h q).trans hp

/-- …but it can leave a settled verdict inconclusive: here every possible state is acceptable,
while the outer family also contains an unacceptable one. -/
theorem outer_inconclusive :
    let Γ : Set (Fin 3) := {0}
    let Γp : Set (Fin 3) := {0, 1}
    let q : Fin 3 → Bool := fun m => decide (m = 0)
    Γ ⊆ Γp ∧ Field Γ q ⊆ {true} ∧ ¬ Field Γp q ⊆ {true} := by
  intro Γ Γp q
  refine ⟨by simp [Γ, Γp], ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; simp only [Γ, Set.mem_singleton_iff] at hm; subst hm; rfl
  · intro h
    have := h ⟨1, by simp [Γp], rfl⟩
    simp [q] at this

/-- …and it can conceal inconsistency: the compatible family is empty while its outer bound is
not.  An empty family is not a settled answer. -/
theorem outer_hides_inconsistency :
    ∃ (Γ Γp : Set (Fin 2)), Γ ⊆ Γp ∧ Γ = ∅ ∧ Γp.Nonempty :=
  ⟨∅, {0}, Set.empty_subset _, rfl, ⟨0, rfl⟩⟩

/-- **A point estimate need not be possible.**  The mean of the possible states `{0, 2}` is `1`,
which is not possible; the question "is the state `1`?" is settled negatively on the family. -/
theorem estimate_outside_family :
    let Γ : Set ℚ := {0, 2}
    ((0 : ℚ) + 2) / 2 ∉ Γ ∧ Field Γ (fun x => decide (x = 1)) = {false} := by
  intro Γ
  refine ⟨by norm_num [Γ], ?_⟩
  ext b; constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  · intro hb; rw [Set.mem_singleton_iff] at hb; subst hb
    exact ⟨0, by simp [Γ], by norm_num⟩

end B3A06.Filter
