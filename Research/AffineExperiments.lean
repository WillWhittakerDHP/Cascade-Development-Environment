import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# A common feedback experiment for a finite family of affine obstructions

A history begins with a reading. Each subsequent round adds one real command
and a reading in a real vector space. A predicate on complete histories lists
the transcripts still compatible with one objection to identification, for
example two different arrangements, each with its own unknown initial state.

We use the ambient affine relation, before restricting commands to S. An
experimenter can issue any command in the same sufficiently large S at every round.
There is no continuity, measurability or computational restriction on choices.
-/

namespace AffineExperiments

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- The first reading can be constant if there is no preliminary observation. -/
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

/-- The last command cannot prevent some return reading from keeping P live. -/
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

/-- At a fixed prefix, two distinct commands with possible replies suffice
to supply a reply at every real command. -/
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

/-- Whatever single value each obstruction excludes, an available command
remains. With m obstructions any m+1 distinct settings suffice. -/
def Wide (ι : Type) (S : Set ℝ) : Prop :=
  ∀ f : ι → ℝ, ∃ u ∈ S, ∀ i, u ≠ f i

/-- In particular, the menu can consist of any m+1 distinct real numbers. -/
theorem wide_of_more [Fintype ι] {J : Type} [Fintype J]
    (more : Fintype.card ι < Fintype.card J) (s : J → ℝ)
    (inj : Function.Injective s) : Wide ι (Set.range s) := by
  classical
  intro f
  by_contra hn
  have cover : ∀ j : J, ∃ i, s j = f i := by
    intro j
    by_contra h
    exact hn ⟨s j, ⟨j, rfl⟩, fun i hi => h ⟨i, hi⟩⟩
  choose g hg using cover
  have gi : Function.Injective g := by
    intro a b hab
    exact inj ((hg a).trans ((congrArg f hab).trans (hg b).symm))
  exact Nat.not_le.mpr more (Fintype.card_le_of_injective g gi)

/-- A union that can answer every command from S at this prefix has a
single member that can answer every real command at this prefix. -/
theorem back_union (hs : Wide ι S) (P : ι → Hist Y (n + 1) → Prop)
    (hp : ∀ i, Flat (P i)) (h : Hist Y n) :
    back S (fun r => ∃ i, P i r) h ↔ ∃ i, back Set.univ (P i) h := by
  classical
  constructor
  · intro hall
    by_contra hn
    let bad (i : ι) := {u : ℝ | ∃ y : Y, P i (h, u, y)}
    have one (i : ι) : ∃ a : ℝ, ∀ u ∈ bad i, u = a := by
      by_cases he : (bad i).Nonempty
      · obtain ⟨v, hv⟩ := he
        refine ⟨v, fun u hu => ?_⟩
        by_contra huv
        exact hn ⟨i, two_commands (hp i) h huv hu hv⟩
      · exact ⟨0, fun u hu => (he ⟨u, hu⟩).elim⟩
    choose f hf using one
    obtain ⟨u, hu, free⟩ := hs f
    obtain ⟨y, i, hy⟩ := hall u hu
    exact free i (hf i u ⟨y, hy⟩)
  · rintro ⟨i, hi⟩ u _
    obtain ⟨y, hy⟩ := hi u (Set.mem_univ _)
    exact ⟨y, i, hy⟩

/-- Some initial reading and subsequent replies defeat every causal choice
of commands. At each round the reply follows the command. -/
def trapped (S : Set ℝ) : (n : ℕ) → (Hist Y n → Prop) → Prop
  | 0, P => ∃ y : Y, P y
  | n + 1, P => trapped S n (back S P)

/-- If every feedback experiment restricted to S can end in some obstruction,
one fixed obstruction can defeat every feedback experiment even with all real commands. -/
theorem trapped_union (hs : Wide ι S) (P : ι → Hist Y n → Prop)
    (hp : ∀ i, Flat (P i)) :
    trapped S n (fun r => ∃ i, P i r) ↔ ∃ i, trapped Set.univ n (P i) := by
  induction n with
  | zero =>
    change (∃ y : Y, ∃ i, P i y) ↔ ∃ i, ∃ y : Y, P i y
    exact exists_comm
  | succ n ih =>
    have eq : back S (fun r => ∃ i, P i r) = fun h => ∃ i, back Set.univ (P i) h :=
      funext fun h => propext (back_union hs P hp h)
    change trapped S n (back S (fun r => ∃ i, P i r)) ↔
        ∃ i, trapped Set.univ n (back Set.univ (P i))
    rw [eq]
    exact ih (fun i => back Set.univ (P i)) (fun i => flat_back (hp i))

/-- Avoiding each affine obstruction separately with all real commands is
equivalent to avoiding all of them in a single feedback experiment using S. -/
theorem common_experiment (hs : Wide ι S) (P : ι → Hist Y n → Prop)
    (hp : ∀ i, Flat (P i)) :
    (¬ trapped S n (fun r => ∃ i, P i r)) ↔ ∀ i, ¬ trapped Set.univ n (P i) := by
  rw [trapped_union hs P hp, not_exists]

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

/-- A single plan using the menu S works exactly when each objection
can be met by its own plan with arbitrary real commands. -/
theorem common_plan (hs : Wide ι S) (P : ι → Hist Y n → Prop)
    (hp : ∀ i, Flat (P i)) :
    Avoids S (fun r => ∃ i, P i r) ↔ ∀ i, Avoids Set.univ (P i) := by
  obtain ⟨u, hu, _⟩ := hs (fun _ => 0)
  rw [avoids_iff ⟨u, hu⟩, common_experiment hs P hp]
  exact forall_congr' fun i => (avoids_iff (S := Set.univ) ⟨0, Set.mem_univ _⟩ (P i)).symm

end AffineExperiments
