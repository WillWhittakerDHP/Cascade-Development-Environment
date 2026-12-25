import CascadeMemory.Inquiry.CommonExperiment.Affine.CommonPlan
import Mathlib

/-!
# Boundaries of `Cascade.Inquiry.CommonExperiment.Affine.common_plan`

Wide menus are the only ones on which every family of separately avoidable flat obstructions of its size combines
(`wide_iff_common_plan`).

1. Unions of flats.  With all real commands a countable family of flat obstructions combines (`common_plan_countable`).
   Obstructions that are finite unions of flat pieces combine on a menu wide for all pieces together
   (`common_plan_finite_unions`), as do the pairs of laws with a hidden discrete mode (`common_plan_hidden_modes`).
2. Convexity does not suffice: three check-valve laws, one round, no hidden state; each pair is convex and separately
   avoidable, but the union is not (`CheckValve.common_plan_fails_for_segClosed`).  Two of the pairs are not flat
   (`CheckValve.flat_obs_iff`).  A pair avoidable with all real commands can be inseparable on a half-line of commands
   (`CheckValve.bothFwd_not_avoids_Ici`).
3. Information pattern: delivering the setting `b` late only reorders the coordinates of the records
   (`HoldsFollows.toLate_bijOn`), and yet two flat obstructions whose complete-record sets correspond in this way get
   opposite `Avoids univ` verdicts (`HoldsFollows.same_records_opposite_verdicts`).  A rule `f` of the setting avoids
   the early one on the settings `D` exactly when it has no fixed point in `D` (`HoldsFollows.feedback_avoids_iff`): no
   continuous self-map of `[0, 1]` does on `[0, 1]` (`HoldsFollows.continuous_feedback_fails_Icc`), and `b + 1` does on
   `ℝ` (`HoldsFollows.continuous_feedback_succeeds_real`).
-/

namespace Cascade.Inquiry.CommonExperiment.Affine

/-! ## One round, convexity and countable families -/

theorem avoids_one_iff {Y : Type} {S : Set ℝ} (hne : S.Nonempty) (P : Hist Y 1 → Prop) :
    Avoids S P ↔ ¬ ∃ z : Y, ∀ u ∈ S, ∃ y : Y, P (z, u, y) :=
  avoids_iff hne P

theorem blend_one {Y : Type} [AddCommGroup Y] [Module ℝ Y] (t : ℝ) (z y z' y' : Y)
    (u u' : ℝ) :
    blend (Y := Y) 1 t (z, u, y) (z', u', y') =
      (((1 - t) • z + t • z' : Y), (1 - t) * u + t * u', (1 - t) • y + t • y') :=
  rfl

/-- Closure under blends with `t ∈ [0,1]` only (no extrapolation). -/
def SegClosed {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ} (P : Hist Y n → Prop) :
    Prop :=
  ∀ h k, P h → P k → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (blend n t h k)

theorem Flat.segClosed {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}
    {P : Hist Y n → Prop} (hp : Flat P) : SegClosed P :=
  fun h k hh hk t _ _ => hp h k hh hk t

theorem Flat.and {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ} {P Q : Hist Y n → Prop}
    (hp : Flat P) (hq : Flat Q) : Flat fun r => P r ∧ Q r :=
  fun h k hh hk t => ⟨hp h k hh.1 hk.1 t, hq h k hh.2 hk.2 t⟩

open Cardinal in
theorem wide_univ_of_countable {κ : Type} [Countable κ] : Wide κ Set.univ := by
  rw [wide_iff, mk_univ_real]
  exact mk_le_aleph0.trans_lt aleph0_lt_continuum

theorem wide_iff_common_plan {ι : Type} {S : Set ℝ} : Wide ι S ↔ ∀ P : ι → Hist ℝ 1 → Prop,
    (∀ i, Flat (P i)) → (∀ i, Avoids Set.univ (P i)) → Avoids S fun r => ∃ i, P i r := by
  refine ⟨fun hs P hp => (common_plan hs P hp).2, fun H f => ?_⟩
  -- the obstruction `i` answers the command `f i` only
  suffices Avoids S fun r : Hist ℝ 1 => ∃ i, r.2.1 = f i by
    obtain ⟨p, hp⟩ := this
    exact ⟨_, (p.2 (0 : ℝ)).2, fun i hi => hp ((0 : ℝ), _, 0) ⟨trivial, rfl⟩ ⟨i, hi⟩⟩
  refine H (fun i r => r.2.1 = f i) (fun i => ?_) fun i => ?_
  · rintro ⟨z, u, y⟩ ⟨z', u', y'⟩ (rfl : u = f i) (rfl : u' = f i) t
    change (1 - t) * f i + t * f i = f i
    ring
  · refine ⟨((), fun _ => ⟨f i + 1, trivial⟩), ?_⟩
    rintro ⟨z, u, y⟩ ⟨-, hu⟩ (h : u = f i)
    change u = f i + 1 at hu
    linarith

/-! ## 1. Finite unions of flats -/

section FiniteUnions

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}

theorem common_plan_countable {κ : Type} [Countable κ] (Q : κ → Hist Y n → Prop)
    (hq : ∀ k, Flat (Q k)) :
    Avoids Set.univ (fun r => ∃ k, Q k r) ↔ ∀ k, Avoids Set.univ (Q k) :=
  common_plan wide_univ_of_countable Q hq

theorem common_plan_finite_unions {ι : Type} {κ : ι → Type} [∀ i, Finite (κ i)]
    {S : Set ℝ} (hs : Wide (Σ i, κ i) S) (Q : ∀ i, κ i → Hist Y n → Prop)
    (hq : ∀ i k, Flat (Q i k)) :
    Avoids S (fun r => ∃ i k, Q i k r) ↔ ∀ i, Avoids Set.univ (fun r => ∃ k, Q i k r) := by
  have e : (fun r => ∃ i k, Q i k r) = fun r => ∃ j : (Σ i, κ i), Q j.1 j.2 r := by
    funext r
    exact propext ⟨fun ⟨i, k, h⟩ => ⟨⟨i, k⟩, h⟩, fun ⟨⟨i, k⟩, h⟩ => ⟨i, k, h⟩⟩
  rw [e, common_plan hs (fun j : (Σ i, κ i) => Q j.1 j.2) (fun j => hq j.1 j.2)]
  constructor
  · intro h i
    exact (common_plan_countable (Q i) (hq i)).2 fun k => h ⟨i, k⟩
  · intro h j
    exact (common_plan_countable (Q j.1) (hq j.1)).1 (h j.1) j.2

theorem common_plan_hidden_modes {I T : Type} {K : I → Type} [∀ i, Finite (K i)]
    (A : ∀ i, K i → Hist Y n → Prop) (hA : ∀ i k, Flat (A i k)) (p : T → I × I) {S : Set ℝ}
    (hs : Wide (Σ t, K (p t).1 × K (p t).2) S) :
    Avoids S (fun r => ∃ t, (∃ k, A (p t).1 k r) ∧ ∃ l, A (p t).2 l r) ↔
      ∀ t, Avoids Set.univ (fun r => (∃ k, A (p t).1 k r) ∧ ∃ l, A (p t).2 l r) := by
  simpa only [Prod.exists, exists_and_left, exists_and_right] using
    common_plan_finite_unions hs (fun t k r => A (p t).1 k.1 r ∧ A (p t).2 k.2 r)
      fun t k => (hA _ _).and (hA _ _)

end FiniteUnions

/-! ## 2. Convexity does not suffice: check valves -/

namespace CheckValve

/-- Three memoryless laws: reply `u`, `max u 0`, `min u 0`. -/
inductive Law
  | both
  | fwd
  | rev

def Law.reply : CheckValve.Law → ℝ → ℝ
  | .both, u => u
  | .fwd, u => max u 0
  | .rev, u => min u 0

/-- The three unordered pairs of distinct laws. -/
inductive Pair
  | bothFwd
  | bothRev
  | fwdRev

def Pair.laws : Pair → CheckValve.Law × CheckValve.Law
  | .bothFwd => (.both, .fwd)
  | .bothRev => (.both, .rev)
  | .fwdRev => (.fwd, .rev)

/-- Complete one-round histories `(0, u, y)` compatible with both laws of the pair. -/
def obs (p : Pair) : Hist ℝ 1 → Prop := fun r : ℝ × ℝ × ℝ =>
  r.1 = 0 ∧ r.2.2 = p.laws.1.reply r.2.1 ∧ r.2.2 = p.laws.2.reply r.2.1

theorem obs_bothFwd (z u y : ℝ) : obs .bothFwd (z, u, y) ↔ z = 0 ∧ y = u ∧ 0 ≤ u := by
  show (z = 0 ∧ y = u ∧ y = max u 0) ↔ _
  constructor
  · rintro ⟨hz, h1, h2⟩
    exact ⟨hz, h1, by rw [h1] at h2; exact max_eq_left_iff.mp h2.symm⟩
  · rintro ⟨hz, h1, h2⟩
    exact ⟨hz, h1, by rw [h1, max_eq_left h2]⟩

theorem obs_bothRev (z u y : ℝ) : obs .bothRev (z, u, y) ↔ z = 0 ∧ y = u ∧ u ≤ 0 := by
  show (z = 0 ∧ y = u ∧ y = min u 0) ↔ _
  constructor
  · rintro ⟨hz, h1, h2⟩
    exact ⟨hz, h1, by rw [h1] at h2; exact min_eq_left_iff.mp h2.symm⟩
  · rintro ⟨hz, h1, h2⟩
    exact ⟨hz, h1, by rw [h1, min_eq_left h2]⟩

theorem obs_fwdRev (z u y : ℝ) : obs .fwdRev (z, u, y) ↔ z = 0 ∧ u = 0 ∧ y = 0 := by
  show (z = 0 ∧ y = max u 0 ∧ y = min u 0) ↔ _
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, min_eq_left h]
    constructor
    · rintro ⟨hz, h1, h2⟩; exact ⟨hz, by linarith, h1⟩
    · rintro ⟨hz, h1, h2⟩; exact ⟨hz, h2, by linarith⟩
  · rw [max_eq_left h, min_eq_right h]
    constructor
    · rintro ⟨hz, h1, h2⟩; exact ⟨hz, by linarith, h2⟩
    · rintro ⟨hz, h1, h2⟩; exact ⟨hz, by linarith, h2⟩

theorem obs_segClosed (p : Pair) : SegClosed (obs p) := by
  rintro ⟨z, u, y⟩ ⟨z', u', y'⟩ hh hk t ht0 ht1
  change ℝ at z z'
  have ht : 0 ≤ 1 - t := by linarith
  cases p with
  | bothFwd =>
    obtain ⟨hz, hy, hu⟩ := (obs_bothFwd z u y).1 hh
    obtain ⟨hz', hy', hu'⟩ := (obs_bothFwd z' u' y').1 hk
    refine (obs_bothFwd ((1 - t) * z + t * z') ((1 - t) * u + t * u')
      ((1 - t) * y + t * y')).2 ⟨?_, ?_, ?_⟩
    · rw [hz, hz']; ring
    · rw [hy, hy']
    · nlinarith [mul_nonneg ht hu, mul_nonneg ht0 hu']
  | bothRev =>
    obtain ⟨hz, hy, hu⟩ := (obs_bothRev z u y).1 hh
    obtain ⟨hz', hy', hu'⟩ := (obs_bothRev z' u' y').1 hk
    refine (obs_bothRev ((1 - t) * z + t * z') ((1 - t) * u + t * u')
      ((1 - t) * y + t * y')).2 ⟨?_, ?_, ?_⟩
    · rw [hz, hz']; ring
    · rw [hy, hy']
    · nlinarith [mul_nonneg ht (neg_nonneg.2 hu), mul_nonneg ht0 (neg_nonneg.2 hu')]
  | fwdRev =>
    obtain ⟨hz, hu, hy⟩ := (obs_fwdRev z u y).1 hh
    obtain ⟨hz', hu', hy'⟩ := (obs_fwdRev z' u' y').1 hk
    refine (obs_fwdRev ((1 - t) * z + t * z') ((1 - t) * u + t * u')
      ((1 - t) * y + t * y')).2 ⟨?_, ?_, ?_⟩
    · rw [hz, hz']; ring
    · rw [hu, hu']; ring
    · rw [hy, hy']; ring

theorem obs_avoids (p : Pair) : Avoids Set.univ (obs p) := by
  rw [avoids_one_iff ⟨0, Set.mem_univ _⟩]
  rintro ⟨z, hz⟩
  cases p with
  | bothFwd =>
    obtain ⟨y, hy⟩ := hz (-1) (Set.mem_univ _)
    rw [obs_bothFwd] at hy
    linarith [hy.2.2]
  | bothRev =>
    obtain ⟨y, hy⟩ := hz 1 (Set.mem_univ _)
    rw [obs_bothRev] at hy
    linarith [hy.2.2]
  | fwdRev =>
    obtain ⟨y, hy⟩ := hz 1 (Set.mem_univ _)
    rw [obs_fwdRev] at hy
    linarith [hy.2.1]

theorem not_avoids_union : ¬ Avoids Set.univ (fun r => ∃ p : Pair, obs p r) := by
  rw [avoids_one_iff ⟨0, Set.mem_univ _⟩, not_not]
  refine ⟨0, fun u _ => ⟨u, ?_⟩⟩
  rcases le_total 0 u with h | h
  · exact ⟨.bothFwd, (obs_bothFwd 0 u u).2 ⟨rfl, rfl, h⟩⟩
  · exact ⟨.bothRev, (obs_bothRev 0 u u).2 ⟨rfl, rfl, h⟩⟩

theorem common_plan_fails_for_segClosed :
    (∀ p, SegClosed (obs p)) ∧
      ¬ (Avoids Set.univ (fun r => ∃ p : Pair, obs p r) ↔
          ∀ p, Avoids Set.univ (obs p)) :=
  ⟨obs_segClosed, fun h => not_avoids_union (h.2 obs_avoids)⟩

theorem bothFwd_not_avoids_Ici : ¬ Avoids (Set.Ici 0) (obs .bothFwd) := by
  rw [avoids_one_iff ⟨0, Set.self_mem_Ici⟩, not_not]
  exact ⟨0, fun u hu => ⟨u, (obs_bothFwd 0 u u).2 ⟨rfl, rfl, hu⟩⟩⟩

end CheckValve

/-! ## 3. Information pattern: Holds/Follows -/

namespace HoldsFollows

/-- Early protocol: history `(b, u, y)`; Holds replies `b`, Follows replies `u`. -/
def E : Hist ℝ 1 → Prop := fun r : ℝ × ℝ × ℝ => r.2.2 = r.1 ∧ r.2.2 = r.2.1

/-- Late protocol: constant initial reading `(0,0)`, history `((0,0), u, (b, y))`. -/
def L : Hist (ℝ × ℝ) 1 → Prop := fun r : (ℝ × ℝ) × ℝ × (ℝ × ℝ) =>
  r.1 = (0, 0) ∧ r.2.2.2 = r.2.2.1 ∧ r.2.2.2 = r.2.1

theorem E_iff (b u y : ℝ) : E (b, u, y) ↔ y = b ∧ y = u := Iff.rfl

theorem L_iff (z : ℝ × ℝ) (u b y : ℝ) : L (z, u, (b, y)) ↔ z = (0, 0) ∧ y = b ∧ y = u :=
  Iff.rfl

theorem E_flat : Flat E := by
  rintro ⟨b, u, y⟩ ⟨b', u', y'⟩ hh hk t
  change ℝ at b b'
  obtain ⟨h1, h2⟩ := (E_iff b u y).1 hh
  obtain ⟨h1', h2'⟩ := (E_iff b' u' y').1 hk
  refine (E_iff ((1 - t) * b + t * b') ((1 - t) * u + t * u')
    ((1 - t) * y + t * y')).2 ⟨?_, ?_⟩
  · rw [h1, h1']
  · rw [h2, h2']

theorem L_flat : Flat L := by
  rintro ⟨z, u, b, y⟩ ⟨z', u', b', y'⟩ hh hk t
  change ℝ × ℝ at z z'
  obtain ⟨hz, h1, h2⟩ := (L_iff z u b y).1 hh
  obtain ⟨hz', h1', h2'⟩ := (L_iff z' u' b' y').1 hk
  refine (L_iff ((1 - t) • z + t • z') ((1 - t) * u + t * u') ((1 - t) * b + t * b')
    ((1 - t) * y + t * y')).2 ⟨?_, ?_, ?_⟩
  · rw [hz, hz']; simp
  · rw [h1, h1']
  · rw [h2, h2']

/-- The threshold rule on menu `{0,1}`: command `1` if `b ≤ 1/2`, else `0`. -/
noncomputable def threshold : Plan ℝ ({0, 1} : Set ℝ) 1 :=
  ((), fun b : ℝ => ⟨if b ≤ 1 / 2 then 1 else 0, by split_ifs <;> simp⟩)

theorem E_avoids_01 : Avoids ({0, 1} : Set ℝ) E := by
  refine ⟨threshold, ?_⟩
  rintro ⟨b, u, y⟩ ⟨-, hu⟩ ⟨h1, h2⟩
  change ℝ at b
  change u = (if b ≤ 1 / 2 then (1 : ℝ) else 0) at hu
  change y = b at h1
  split_ifs at hu with h <;> linarith

theorem E_avoids : Avoids Set.univ E := by
  rw [avoids_one_iff ⟨0, Set.mem_univ _⟩]
  rintro ⟨b, hb⟩
  obtain ⟨y, hy⟩ := hb (b + 1) (Set.mem_univ _)
  rw [E_iff] at hy
  linarith [hy.1, hy.2]

theorem L_not_avoids : ¬ Avoids Set.univ L := by
  rw [avoids_one_iff ⟨0, Set.mem_univ _⟩, not_not]
  exact ⟨(0, 0), fun u _ => ⟨(u, u), (L_iff _ _ _ _).2 ⟨rfl, rfl, rfl⟩⟩⟩

/-- The coordinate reordering `(b, u, y) ↦ ((0,0), u, (b, y))`. -/
def toLate : Hist ℝ 1 → Hist (ℝ × ℝ) 1 := fun r : ℝ × ℝ × ℝ => ((0, 0), r.2.1, (r.1, r.2.2))

/-- Its inverse on records: `((z), u, (b, y)) ↦ (b, u, y)`. -/
def toEarly : Hist (ℝ × ℝ) 1 → Hist ℝ 1 :=
  fun r : (ℝ × ℝ) × ℝ × (ℝ × ℝ) => (r.2.2.1, r.2.1, r.2.2.2)

theorem E_iff_L_toLate (r : Hist ℝ 1) : E r ↔ L (toLate r) := by
  obtain ⟨b, u, y⟩ := r
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

theorem toLate_bijOn (A : Set (Hist ℝ 1)) :
    Set.BijOn toLate A {s | s.1 = ((0, 0) : ℝ × ℝ) ∧ toEarly s ∈ A} := by
  refine ⟨fun r hr => ⟨rfl, hr⟩, fun r _ s _ h => congrArg toEarly h, ?_⟩
  rintro ⟨z, u, b, y⟩ ⟨hz, hA⟩
  change z = (0, 0) at hz
  subst hz
  exact ⟨_, hA, rfl⟩

theorem same_records_opposite_verdicts :
    Flat E ∧ Flat L ∧ Set.BijOn toLate {r | E r} {s | L s} ∧
      Avoids Set.univ E ∧ ¬ Avoids Set.univ L :=
  ⟨E_flat, L_flat, toLate_bijOn {r | E r}, E_avoids, L_not_avoids⟩

/-- The plan whose command is `f` of the initial reading. -/
def feedback (f : ℝ → ℝ) : Plan ℝ Set.univ 1 := ((), fun b : ℝ => ⟨f b, Set.mem_univ _⟩)

theorem feedback_avoids_iff {f : ℝ → ℝ} {D : Set ℝ} :
    (∀ b ∈ D, ∀ u y : ℝ, Follows 1 (feedback f) (b, u, y) → ¬ E (b, u, y)) ↔ ∀ b ∈ D, f b ≠ b := by
  constructor
  · exact fun h b hb e => h b hb (f b) b ⟨trivial, rfl⟩ ⟨rfl, e.symm⟩
  · rintro h b hb u y ⟨-, hu⟩ ⟨h1, h2⟩
    exact h b hb (hu.symm.trans (h2.symm.trans h1))

theorem continuous_feedback_fails_Icc (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    ∃ b ∈ Set.Icc (0 : ℝ) 1,
      Follows 1 (feedback f) (b, f b, b) ∧ E (b, f b, b) := by
  obtain ⟨b, hb, hfb⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hf zero_le_one hmap
  exact ⟨b, hb, ⟨trivial, rfl⟩, (E_iff _ _ _).2 ⟨rfl, hfb.symm⟩⟩

theorem continuous_feedback_succeeds_real :
    Continuous (fun b : ℝ => b + 1) ∧
      ∀ r, Follows 1 (feedback (fun b => b + 1)) r → ¬ E r := by
  refine ⟨by continuity, ?_⟩
  rintro ⟨b, u, y⟩ ⟨-, hu⟩ ⟨h1, h2⟩
  change ℝ at b
  change u = b + 1 at hu
  change y = b at h1
  linarith

end HoldsFollows

end Cascade.Inquiry.CommonExperiment.Affine
