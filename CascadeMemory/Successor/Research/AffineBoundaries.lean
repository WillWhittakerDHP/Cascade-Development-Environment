import Research.AffineExperiments
import Mathlib

/-!
# Boundaries of `AffineExperiments.common_plan`

1. Finite unions of flats: an obstruction that is a finite union of flat
   predicates is handled by indexing the flat pieces (a larger menu).
2. Convexity does not suffice: three check-valve laws, one round, no hidden
   state; each pair is convex and separately avoidable, but the union is not.
3. Information pattern: two flat obstructions whose complete-record sets
   correspond under a coordinate reordering (the protocols differ in when the
   setting `b` is delivered) get opposite `Avoids univ` verdicts.
-/

namespace AffineExperiments

/-! ## Generic helpers -/

/-- Unfolding `Avoids` for one round. -/
theorem avoids_one_iff {Y : Type} {S : Set ℝ} (hne : S.Nonempty) (P : Hist Y 1 → Prop) :
    Avoids S P ↔ ¬ ∃ z : Y, ∀ u ∈ S, ∃ y : Y, P (z, u, y) :=
  avoids_iff hne P

/-- One-round blend, coordinatewise. -/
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

/-- Some real avoids countably many (in particular finitely many) given values: a countable
family is wide in `univ`. -/
theorem wide_univ_of_countable {κ : Type} [Countable κ] : Wide κ Set.univ := by
  intro f
  have hc : (Set.range f).Countable := Set.countable_range f
  obtain ⟨u, hu⟩ : (Set.range f)ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact Cardinal.not_countable_real (h ▸ hc)
  exact ⟨u, Set.mem_univ _, fun k hk => hu ⟨k, hk.symm⟩⟩

/-! ## 1. Finite unions of flats -/

section FiniteUnions

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}

/-- (a) A finite, or countable, union of flat predicates is avoidable with all real
commands iff each piece is: one real-command plan avoids all iff each is avoidable. -/
theorem common_plan_countable {κ : Type} [Countable κ] (Q : κ → Hist Y n → Prop)
    (hq : ∀ k, Flat (Q k)) :
    Avoids Set.univ (fun r => ∃ k, Q k r) ↔ ∀ k, Avoids Set.univ (Q k) :=
  common_plan wide_univ_of_countable Q hq

/-- (b) Obstructions `i`, each a finite union of flat pieces `Q i k`: one plan
on a menu `S` wide for all pieces together avoids the whole union iff each
obstruction is separately avoidable with all real commands. -/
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

/-- (b) with the menu: any `card (Σ i, κ i) + 1` distinct reals. -/
theorem common_plan_finite_unions_distinct {ι : Type} [Fintype ι] {κ : ι → Type}
    [∀ i, Fintype (κ i)] (s : Fin (Fintype.card (Σ i, κ i) + 1) → ℝ)
    (inj : Function.Injective s) (Q : ∀ i, κ i → Hist Y n → Prop)
    (hq : ∀ i k, Flat (Q i k)) :
    Avoids (Set.range s) (fun r => ∃ i k, Q i k r) ↔
      ∀ i, Avoids Set.univ (fun r => ∃ k, Q i k r) :=
  common_plan_finite_unions (wide_of_more (by simp) s inj) Q hq

end FiniteUnions

/-! ## 2. Convexity does not suffice: check valves -/

namespace CheckValve

/-- Three memoryless laws: reply `u`, `max u 0`, `min u 0`. -/
inductive Law
  | both
  | fwd
  | rev

def Law.reply : Law → ℝ → ℝ
  | .both, u => u
  | .fwd, u => max u 0
  | .rev, u => min u 0

/-- The three unordered pairs of distinct laws. -/
inductive Pair
  | bothFwd
  | bothRev
  | fwdRev

def Pair.laws : Pair → Law × Law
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

/-- (i) Each pair's predicate is closed under blends with `t ∈ [0,1]`. -/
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

/-- (ii) Each pair is separately avoidable with all real commands. -/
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

/-- (iii) No plan, even with every real command, avoids the union of the
three pairs. -/
theorem not_avoids_union : ¬ Avoids Set.univ (fun r => ∃ p : Pair, obs p r) := by
  rw [avoids_one_iff ⟨0, Set.mem_univ _⟩, not_not]
  refine ⟨0, fun u _ => ⟨u, ?_⟩⟩
  rcases le_total 0 u with h | h
  · exact ⟨.bothFwd, (obs_bothFwd 0 u u).2 ⟨rfl, rfl, h⟩⟩
  · exact ⟨.bothRev, (obs_bothRev 0 u u).2 ⟨rfl, rfl, h⟩⟩

/-- Hence `common_plan`'s conclusion fails for these convex obstructions, even
with menu `univ`. -/
theorem common_plan_fails_for_segClosed :
    (∀ p, SegClosed (obs p)) ∧
      ¬ (Avoids Set.univ (fun r => ∃ p : Pair, obs p r) ↔
          ∀ p, Avoids Set.univ (obs p)) :=
  ⟨obs_segClosed, fun h => not_avoids_union (h.2 obs_avoids)⟩

/-- And so not every pair is flat (by `common_plan` with `Wide Pair univ`). -/
theorem not_all_flat : ¬ ∀ p, Flat (obs p) := by
  intro hf
  have : Finite Pair := by
    refine Finite.of_surjective
      (fun i : Fin 3 => [Pair.bothFwd, .bothRev, .fwdRev].get ⟨i.1, by simp⟩) ?_
    intro p
    cases p
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact not_avoids_union ((common_plan wide_univ_of_countable obs hf).2 obs_avoids)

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

theorem threshold_avoids : ∀ r, Follows 1 threshold r → ¬ E r := by
  rintro ⟨b, u, y⟩ ⟨-, hu⟩ ⟨h1, h2⟩
  change ℝ at b
  change u = (if b ≤ 1 / 2 then (1 : ℝ) else 0) at hu
  change y = b at h1
  split_ifs at hu with h <;> linarith

theorem E_avoids_01 : Avoids ({0, 1} : Set ℝ) E := ⟨threshold, threshold_avoids⟩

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

/-- The reordering is a bijection between the two complete-record sets. -/
def recordEquiv : {r : Hist ℝ 1 // E r} ≃ {r : Hist (ℝ × ℝ) 1 // L r} where
  toFun r := ⟨toLate r.1, (E_iff_L_toLate r.1).1 r.2⟩
  invFun r := ⟨toEarly r.1, by
    obtain ⟨⟨z, u, b, y⟩, h⟩ := r
    exact h.2⟩
  left_inv r := by
    obtain ⟨⟨b, u, y⟩, h⟩ := r
    rfl
  right_inv r := by
    obtain ⟨⟨z, u, b, y⟩, h⟩ := r
    obtain ⟨rfl, -, -⟩ := (L_iff _ _ _ _).1 h
    rfl

/-- Same complete records (up to the reordering), opposite verdicts; both
obstructions flat. -/
theorem same_records_opposite_verdicts :
    Flat E ∧ Flat L ∧ (∀ r : {r : Hist ℝ 1 // E r}, (recordEquiv r).1 = toLate r.1) ∧
      Avoids Set.univ E ∧ ¬ Avoids Set.univ L :=
  ⟨E_flat, L_flat, fun _ => rfl, E_avoids, L_not_avoids⟩

/-- One-dimensional fixed point: a function continuous on `[0,1]` mapping it
into itself fixes some point. -/
theorem fixed_point_Icc (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) : ∃ b ∈ Set.Icc (0 : ℝ) 1, f b = b := by
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  have h0 : 0 ≤ f 0 - 0 := by
    have := (hmap ⟨le_rfl, zero_le_one⟩).1
    linarith
  have h1 : f 1 - 1 ≤ 0 := by
    have := (hmap ⟨zero_le_one, le_rfl⟩).2
    linarith
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' zero_le_one hg ⟨h1, h0⟩
  exact ⟨b, hb, by simp only at hb0; linarith⟩

/-- The plan whose command is `f` of the initial reading. -/
def feedback (f : ℝ → ℝ) : Plan ℝ Set.univ 1 := ((), fun b : ℝ => ⟨f b, Set.mem_univ _⟩)

/-- Early protocol: for a rule `u = f b` with `f` continuous on `[0,1]` and
mapping `[0,1]` into itself, some setting `b ∈ [0,1]` gives a run that follows
the rule and lies in `E`. -/
theorem continuous_feedback_fails_Icc (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    ∃ b ∈ Set.Icc (0 : ℝ) 1,
      Follows 1 (feedback f) (b, f b, b) ∧ E (b, f b, b) := by
  obtain ⟨b, hb, hfb⟩ := fixed_point_Icc f hf hmap
  exact ⟨b, hb, ⟨trivial, rfl⟩, (E_iff _ _ _).2 ⟨rfl, hfb.symm⟩⟩

/-- On `ℝ`, the continuous rule `u = b + 1` avoids `E`. -/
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

end AffineExperiments
