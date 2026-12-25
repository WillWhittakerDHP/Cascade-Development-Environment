import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# A common feedback experiment for a family of affine obstructions

A history begins with a reading, and each round adds a real command and a reading in a real vector space.  A predicate
on complete histories, an obstruction, holds of the records to be avoided.  It is flat if it is closed under affine
combinations of histories (`Flat`).

Suppose that after each past each obstruction, and each of its iterated predecessors, answers a set of commands in a
class `C` or all commands (`Dichotomy`), and that no choice of one `C`-set for each covers `S`.  Then one plan with
commands in `S` avoids the whole family exactly when each obstruction is avoided by some plan with real commands
(`common_plan_of_dichotomy`).  A flat obstruction answers at most one command or all (`Flat.dichotomy`), so a family of
flat obstructions combines if `S` still has a command after each obstruction excludes one value (`Wide`,
`common_plan`), that is, if `S` has more settings than the family has members (`wide_iff`).  Plans are arbitrary
functions of the past, with no condition of continuity, measurability or computability.
-/

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- Histories of `n` rounds: a first reading, then a command and a reading at each round.  The first reading can be
constant if there is no preliminary observation. -/
def Hist (Y : Type) : ℕ → Type
  | 0 => Y
  | n + 1 => Hist Y n × ℝ × Y

def mixReading (Z : Type) [AddCommGroup Z] [Module ℝ Z] (t : ℝ) (x z : Z) : Z :=
  (1 - t) • x + t • z

theorem mixReading_self (x : Y) (t : ℝ) : mixReading Y t x x = x := by
  unfold mixReading
  rw [← add_smul, sub_add_cancel, one_smul]

/-- Coordinatewise affine combination, allowing extrapolation. -/
def blend : (n : ℕ) → ℝ → Hist Y n → Hist Y n → Hist Y n
  | 0, t, x, z => mixReading Y t x z
  | n + 1, t, (h, u, y), (k, v, z) =>
    (blend n t h k, (1 - t) * u + t * v, (1 - t) • y + t • z)

variable {n : ℕ}

def Flat (P : Hist Y n → Prop) : Prop :=
  ∀ h k, P h → P k → ∀ t : ℝ, P (blend n t h k)

theorem blend_self (h : Hist Y n) (t : ℝ) : blend n t h h = h := by
  induction n with
  | zero =>
    exact mixReading_self (Y := Y) h t
  | succ n ih =>
    obtain ⟨h, u, y⟩ := h
    change (blend n t h h, (1 - t) * u + t * u, (1 - t) • y + t • y) = (h, u, y)
    rw [ih, ← add_mul, ← add_smul, sub_add_cancel, one_mul, one_smul]

/-- After `h`, every command in `S` has some reply with which `P` holds. -/
def back (S : Set ℝ) (P : Hist Y (n + 1) → Prop) (h : Hist Y n) : Prop :=
  ∀ u ∈ S, ∃ y : Y, P (h, u, y)

theorem flat_back {S : Set ℝ} {P : Hist Y (n + 1) → Prop}
    (hp : Flat P) : Flat (back S P) := by
  intro h k hh hk t u hu
  obtain ⟨y, hy⟩ := hh u hu
  obtain ⟨z, hz⟩ := hk u hu
  refine ⟨(1 - t) • y + t • z, ?_⟩
  have hz' := hp (h, u, y) (k, u, z) hy hz t
  change P (blend n t h k, (1 - t) * u + t * u, (1 - t) • y + t • z) at hz'
  rwa [← add_mul, sub_add_cancel, one_mul] at hz'

theorem two_commands {S : Set ℝ} {P : Hist Y (n + 1) → Prop}
    (hp : Flat P) (h : Hist Y n) {u v : ℝ} (hne : u ≠ v)
    (hu : ∃ y : Y, P (h, u, y)) (hv : ∃ z : Y, P (h, v, z)) :
    back S P h := by
  obtain ⟨y, hy⟩ := hu
  obtain ⟨z, hz⟩ := hv
  intro w _
  let t := (w - u) / (v - u)
  have he : (1 - t) * u + t * v = w := by
    have hn : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
    dsimp [t]
    field_simp
    ring
  refine ⟨(1 - t) • y + t • z, ?_⟩
  have hw := hp (h, u, y) (h, v, z) hy hz t
  change P (blend n t h h, (1 - t) * u + t * v, (1 - t) • y + t • z) at hw
  rwa [blend_self, he] at hw

variable {ι : Type} {S : Set ℝ}

/-- Whatever single value each obstruction excludes, a command in `S` remains. -/
def Wide (ι : Type) (S : Set ℝ) : Prop :=
  ∀ f : ι → ℝ, ∃ u ∈ S, ∀ i, u ≠ f i

open Cardinal in
theorem wide_iff : Wide ι S ↔ #ι < #S := by
  rw [← not_iff_not, not_lt]
  constructor
  · intro h
    simp only [Wide, not_forall, not_exists, not_and, not_not] at h
    obtain ⟨f, hf⟩ := h
    exact (mk_le_mk_of_subset fun u hu => (hf u hu).imp fun _ => Eq.symm).trans mk_range_le
  · rintro ⟨e⟩ h
    obtain ⟨u, hu, free⟩ := h (Function.extend e Subtype.val 0)
    exact free (e ⟨u, hu⟩) (e.injective.extend_apply Subtype.val 0 ⟨u, hu⟩).symm

theorem wide_iff_subsingleton :
    Wide ι S ↔ ∀ A : ι → Set ℝ, (∀ i, (A i).Subsingleton) → ∃ u ∈ S, ∀ i, u ∉ A i := by
  refine ⟨fun h A hA => ?_, fun h f => by simpa using h (fun i => {f i}) (by simp)⟩
  have one (i : ι) : ∃ a, ∀ u ∈ A i, u = a := by
    obtain he | ⟨a, ha⟩ := (hA i).eq_empty_or_singleton
    · exact ⟨0, by simp [he]⟩
    · exact ⟨a, by simp [ha]⟩
  choose f hf using one
  obtain ⟨u, hu, free⟩ := h f
  exact ⟨u, hu, fun i hi => free i (hf i u hi)⟩

/-- Some initial reading and subsequent replies defeat every causal choice
of commands. At each round the reply follows the command. -/
def trapped (S : Set ℝ) : (n : ℕ) → (Hist Y n → Prop) → Prop
  | 0, P => ∃ y : Y, P y
  | n + 1, P => trapped S n (back S P)

/-- A plan fixes one command as a function of the entire available
history at each round, including on prefixes that will never occur. -/
def Plan (Y : Type) (S : Set ℝ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Plan Y S n × (Hist Y n → ↥S)

def Follows : (n : ℕ) → Plan Y S n → Hist Y n → Prop
  | 0, _, _ => True
  | n + 1, (p, f), (h, u, _) => Follows n p h ∧ u = (f h).val

/-- One causal plan precludes every complete record satisfying P. -/
def Avoids (S : Set ℝ) (P : Hist Y n → Prop) : Prop :=
  ∃ p : Plan Y S n, ∀ r, Follows n p r → ¬ P r

omit [AddCommGroup Y] [Module ℝ Y] in
theorem avoids_iff (hne : S.Nonempty) (P : Hist Y n → Prop) :
    Avoids S P ↔ ¬ trapped S n P := by
  classical
  induction n with
  | zero =>
    constructor
    · rintro ⟨p, hp⟩ ⟨y, hy⟩
      exact hp y True.intro hy
    · exact fun hn => ⟨(), fun y _ hy => hn ⟨y, hy⟩⟩
  | succ n ih =>
    change Avoids S P ↔ ¬ trapped S n (back S P)
    rw [← ih (back S P)]
    constructor
    · rintro ⟨⟨p, f⟩, hp⟩
      refine ⟨p, ?_⟩
      intro h hh hb
      obtain ⟨y, hy⟩ := hb (f h).val (f h).property
      exact hp (h, (f h).val, y) ⟨hh, rfl⟩ hy
    · rintro ⟨p, hp⟩
      have chooseNext (h : Hist Y n) :
          ∃ u : ↥S, Follows n p h → ∀ y : Y, ¬ P (h, u.val, y) := by
        by_cases hh : Follows n p h
        · by_contra hn
          apply hp h hh
          intro u hu
          by_contra hy
          exact hn ⟨⟨u, hu⟩, fun _ y hpy => hy ⟨y, hpy⟩⟩
        · obtain ⟨u, hu⟩ := hne
          exact ⟨⟨u, hu⟩, fun hf => (hh hf).elim⟩
      choose f hf using chooseNext
      refine ⟨(p, f), ?_⟩
      rintro ⟨h, u, y⟩ ⟨hh, he⟩
      change u = (f h).val at he
      subst u
      exact hf h hh y

/-- At every round, the commands answerable by the iterated predecessor (`back`) of the obstruction form
a set satisfying `C`, or are all the reals. -/
def Dichotomy (C : Set ℝ → Prop) : (n : ℕ) → (Hist Y n → Prop) → Prop
  | 0, _ => True
  | n + 1, P => (∀ h, C {u | ∃ y, P (h, u, y)} ∨ back Set.univ P h) ∧ Dichotomy C n (back Set.univ P)

omit [AddCommGroup Y] [Module ℝ Y] in
theorem back_iUnion {C : Set ℝ → Prop} (hS : ∀ A : ι → Set ℝ, (∀ i, C (A i)) → ∃ u ∈ S, ∀ i, u ∉ A i)
    {P : ι → Hist Y (n + 1) → Prop} (h : Hist Y n)
    (hp : ∀ i, C {u | ∃ y, P i (h, u, y)} ∨ back Set.univ (P i) h) :
    back S (fun r => ∃ i, P i r) h ↔ ∃ i, back Set.univ (P i) h := by
  refine ⟨fun H => ?_, fun ⟨i, H⟩ u _ => (H u trivial).imp fun _ h => ⟨i, h⟩⟩
  by_contra hn
  obtain ⟨u, hu, free⟩ := hS _ fun i => (hp i).resolve_right fun H => hn ⟨i, H⟩
  obtain ⟨y, i, hy⟩ := H u hu
  exact free i ⟨y, hy⟩

omit [AddCommGroup Y] [Module ℝ Y] in
theorem common_plan_of_dichotomy {C : Set ℝ → Prop} (hne : S.Nonempty)
    (hS : ∀ A : ι → Set ℝ, (∀ i, C (A i)) → ∃ u ∈ S, ∀ i, u ∉ A i) (P : ι → Hist Y n → Prop)
    (hp : ∀ i, Dichotomy C n (P i)) :
    Avoids S (fun r => ∃ i, P i r) ↔ ∀ i, Avoids Set.univ (P i) := by
  suffices trapped S n (fun r => ∃ i, P i r) ↔ ∃ i, trapped Set.univ n (P i) by
    simp only [avoids_iff hne, avoids_iff (S := Set.univ) ⟨0, trivial⟩, this, not_exists]
  induction n with
  | zero => exact exists_comm
  | succ n ih =>
    have e : back S (fun r => ∃ i, P i r) = fun h => ∃ i, back Set.univ (P i) h :=
      funext fun h => propext (back_iUnion hS h fun i => (hp i).1 h)
    change trapped S n (back S _) ↔ _
    rw [e]
    exact ih _ fun i => (hp i).2

theorem Flat.dichotomy {P : Hist Y n → Prop} (hp : Flat P) : Dichotomy Set.Subsingleton n P := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun h => or_iff_not_imp_right.2 fun hn u hu v hv => ?_, ih (flat_back hp)⟩
    by_contra huv
    exact hn (two_commands hp h huv hu hv)

theorem common_plan (hs : Wide ι S) (P : ι → Hist Y n → Prop)
    (hp : ∀ i, Flat (P i)) :
    Avoids S (fun r => ∃ i, P i r) ↔ ∀ i, Avoids Set.univ (P i) :=
  common_plan_of_dichotomy ((hs 0).imp fun _ h => h.1) (wide_iff_subsingleton.1 hs) P fun i => (hp i).dichotomy

end Cascade.Inquiry.CommonExperiment.Affine
