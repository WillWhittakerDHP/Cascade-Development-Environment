import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Observers with frames of their own

Each observer reports part of a whole up to a motion of its own.  Two reports that together cover the whole fix it, up
to one motion of all of it, exactly when every symmetry of the shared part is a symmetry of the first part times one of
the second (`oneWhole_pair_iff`).  A symmetry of a part is a motion that fixes the values of this `x` on it, and any
assignment counts as a whole.  If neither part has a symmetry and both observers come to see the points `Q` as well, that
is enough exactly when the shared part with `Q` has none (`oneWhole_share_iff`); the symmetries of the shared part are
then at most the ways they can jointly move the values on `Q` (`card_fixer_le`).  For many observers, overlaps without
symmetry that link them all suffice (`oneWhole_of_connected`) and are not necessary
(`Examples.ThreeAround.oneWhole_without_adequate_pair`).  With exact reports only coverage matters
(`oneWhole_iff_of_trivial`).  No report of this kind tells `x` from `g • x` (`sameReports_smul`).
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.OwnFrames

variable {G P ι : Type*} {V : P → Type*} [Group G] [∀ p, MulAction G (V p)]

/-- The motions that leave every value of `x` on `A` where it is. -/
def fixer (G : Type*) [Group G] [∀ p, MulAction G (V p)] (x : ∀ p, V p) (A : Set P) : Subgroup G :=
  ⨅ p ∈ A, MulAction.stabilizer G (x p)

theorem mem_fixer {x : ∀ p, V p} {A : Set P} {g : G} :
    g ∈ fixer G x A ↔ ∀ p ∈ A, g • x p = x p := by
  simp [fixer, Subgroup.mem_iInf]

/-- Each observer sees `y` on its own window as it sees `x`, up to a motion of its own. -/
def SameReports (G : Type*) [Group G] [∀ p, MulAction G (V p)] (U : ι → Set P) (x y : ∀ p, V p) :
    Prop :=
  ∀ i, ∃ g : G, ∀ p ∈ U i, y p = g • x p

/-- The reports on `x` fix one whole, up to a single motion of all of it. -/
def OneWhole (G : Type*) [Group G] [∀ p, MulAction G (V p)] (U : ι → Set P) (x : ∀ p, V p) : Prop :=
  ∀ y, SameReports G U x y → ∃ g : G, ∀ p, y p = g • x p

theorem sameReports_smul (U : ι → Set P) (x : ∀ p, V p) (g : G) :
    SameReports G U x fun p => g • x p :=
  fun _ => ⟨g, fun _ _ => rfl⟩

theorem oneWhole_iff_of_trivial (htriv : ∀ (g : G) p (v : V p), g • v = v) {U : ι → Set P} (x : ∀ p, V p) :
    OneWhole G U x ↔ ∀ p, (∀ i, p ∉ U i) → Subsingleton (V p) := by
  classical
  simp only [OneWhole, SameReports, htriv, exists_const]
  constructor
  · intro h p hp
    refine ⟨fun v w => ?_⟩
    have key (v : V p) : v = x p := by
      simpa using h (Function.update x p v)
        (fun i q hq => Function.update_of_ne (fun e : q = p => hp i (e ▸ hq)) _ _) p
    rw [key v, key w]
  · intro h y hy p
    by_cases hp : ∃ i, p ∈ U i
    · exact hy _ p hp.choose_spec
    · exact (h p (not_exists.1 hp)).elim _ _

theorem oneWhole_iff {U : ι → Set P} (hU : ∀ p, ∃ i, p ∈ U i) (x : ∀ p, V p) :
    OneWhole G U x ↔ ∀ g : ι → G, (∀ i j, (g i)⁻¹ * g j ∈ fixer G x (U i ∩ U j)) →
      ∃ g₀ : G, ∀ i, (g i)⁻¹ * g₀ ∈ fixer G x (U i) := by
  simp only [mem_fixer, mul_smul, inv_smul_eq_iff]
  constructor
  · intro h g hg
    choose c hc using hU
    obtain ⟨g₀, h₀⟩ := h (fun p => g (c p) • x p)
      fun i => ⟨g i, fun p hp => hg _ _ p ⟨hc p, hp⟩ ▸ rfl⟩
    exact ⟨g₀, fun i p hp => (h₀ p).symm.trans (hg _ _ p ⟨hp, hc p⟩)⟩
  · intro h y hy
    choose g hg using hy
    obtain ⟨g₀, h₀⟩ := h g fun i j p hp => (hg j p hp.2).symm.trans (hg i p hp.1)
    refine ⟨g₀, fun p => ?_⟩
    obtain ⟨i, hi⟩ := hU p
    rw [hg i p hi, h₀ i p hi]

theorem oneWhole_pair_iff {A B : Set P} (hAB : A ∪ B = Set.univ) (x : ∀ p, V p) :
    OneWhole G (fun b : Bool => cond b A B) x ↔
      ∀ g ∈ fixer G x (A ∩ B), ∃ a ∈ fixer G x A, ∃ b ∈ fixer G x B, g = a * b := by
  rw [oneWhole_iff (fun p => by
    rcases (hAB ▸ Set.mem_univ p : p ∈ A ∪ B) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩])]
  constructor
  · intro h g hg
    obtain ⟨g₀, h₀⟩ := h (fun b => cond b 1 g) (by
      rintro (_ | _) (_ | _)
      · simp [one_mem]
      · simpa [Set.inter_comm] using inv_mem hg
      · simpa using hg
      · simp [one_mem])
    exact ⟨g₀, by simpa using h₀ true, g₀⁻¹ * g, by simpa using inv_mem (h₀ false), by group⟩
  · intro h g hg
    obtain ⟨a, ha, b, hb, e⟩ := h _ (hg true false)
    refine ⟨g true * a, ?_⟩
    rintro (_ | _)
    · have : (g false)⁻¹ * (g true * a) = b⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul.1 e]; group
      simpa [this] using hb
    · simpa using ha

theorem oneWhole_of_connected {U : ι → Set P} (hU : ∀ p, ∃ i, p ∈ U i) (x : ∀ p, V p)
    (h : ∀ i j, Relation.ReflTransGen (fun i j => fixer G x (U i ∩ U j) = ⊥) i j) :
    OneWhole G U x := by
  rw [oneWhole_iff hU]
  intro g hg
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  refine ⟨g i₀, fun i => ?_⟩
  have : g i₀ = g i := by
    induction h i₀ i with
    | refl => rfl
    | @tail b c _ e ih =>
      have := hg b c
      rw [e, Subgroup.mem_bot, inv_mul_eq_one] at this
      exact ih.trans this
  simp [this, one_mem]

theorem oneWhole_share_iff {A B Q : Set P} (hAB : A ∪ B = Set.univ) (x : ∀ p, V p)
    (hA : fixer G x A = ⊥) (hB : fixer G x B = ⊥) :
    OneWhole G (fun b : Bool => cond b (A ∪ Q) (B ∪ Q)) x ↔ fixer G x (A ∩ B ∪ Q) = ⊥ := by
  have mono {C : Set P} (hC : fixer G x C = ⊥) : fixer G x (C ∪ Q) = ⊥ := by
    rw [eq_bot_iff, ← hC]
    exact fun g hg => mem_fixer.2 fun p hp => mem_fixer.1 hg p (.inl hp)
  rw [oneWhole_pair_iff (by rw [← Set.union_union_distrib_right, hAB, Set.univ_union]),
    ← Set.inter_union_distrib_right, mono hA, mono hB, Subgroup.eq_bot_iff_forall]
  simp

theorem card_fixer_le {C : Set P} {Q : Finset P} (x : ∀ p, V p) (h : fixer G x (C ∪ Q) = ⊥)
    [∀ p, Finite (V p)] :
    Nat.card (fixer G x C) ≤ ∏ q ∈ Q, Nat.card (MulAction.orbit (fixer G x C) (x q)) := by
  rw [← Finset.prod_coe_sort, ← Nat.card_pi]
  refine Nat.card_le_card_of_injective (fun g q => ⟨g • x q, g, rfl⟩) fun g g' hg => ?_
  have : (g' : G)⁻¹ * g ∈ fixer G x (C ∪ Q) := by
    rw [mem_fixer]
    rintro p (hp | hp)
    · exact mem_fixer.1 (mul_mem (inv_mem g'.2) g.2) p hp
    · rw [mul_smul, inv_smul_eq_iff]; exact congrArg Subtype.val (congrFun hg ⟨p, hp⟩)
  rw [h, Subgroup.mem_bot, inv_mul_eq_one] at this
  exact Subtype.ext this.symm

namespace Examples.ThreeAround

/-- A reading names one of three coordinates and gives the sign found there; a motion may flip each coordinate. -/
abbrev signs : MulAction (Fin 3 → ℤˣ) (Fin 3 × ℤˣ) where
  smul g v := (v.1, g v.1 * v.2)
  one_smul _ := Prod.ext rfl (one_mul _)
  mul_smul _ _ _ := Prod.ext rfl (mul_assoc _ _ _)

attribute [local instance] signs

/-- The point `(k, c)`, with `c ≠ k`, reads coordinate `c`. -/
abbrev x (p : {p : Fin 3 × Fin 3 // p.2 ≠ p.1}) : Fin 3 × ℤˣ := (p.1.2, 1)

/-- Observer `i` sees every point but the two `(i, c)`. -/
abbrev U (i : Fin 3) : Set {p : Fin 3 × Fin 3 // p.2 ≠ p.1} := {p | p.1.1 ≠ i}

theorem mem_iff {g : Fin 3 → ℤˣ} {A : Set {p : Fin 3 × Fin 3 // p.2 ≠ p.1}} :
    g ∈ fixer (Fin 3 → ℤˣ) x A ↔ ∀ p ∈ A, g p.1.2 = 1 := by
  rw [mem_fixer]
  refine forall₂_congr fun p _ => ?_
  change ((p.1.2, g p.1.2 * 1) : Fin 3 × ℤˣ) = (p.1.2, 1) ↔ _
  simp

theorem oneWhole_without_adequate_pair :
    (∀ i, fixer (Fin 3 → ℤˣ) x (U i) = ⊥) ∧
      (∀ i j, i ≠ j → fixer (Fin 3 → ℤˣ) x (U i ∩ U j) ≠ ⊥) ∧ OneWhole (Fin 3 → ℤˣ) U x := by
  refine ⟨fun i => ?_, fun i j hij h => ?_, ?_⟩
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [mem_iff] at hg
    funext c
    obtain ⟨k, hk, hc⟩ : ∃ k, k ≠ i ∧ c ≠ k := by clear hg; revert i c; decide
    exact hg ⟨(k, c), hc⟩ hk
  · obtain ⟨k, hk⟩ : ∃ k, ∀ l, l ≠ i → l ≠ j → l = k := by clear h; revert i j; decide
    have : (Pi.mulSingle k (-1) : Fin 3 → ℤˣ) ∈ fixer (Fin 3 → ℤˣ) x (U i ∩ U j) := by
      rw [mem_iff]
      rintro ⟨⟨l, c⟩, hc⟩ ⟨h₁, h₂⟩
      obtain rfl := hk l h₁ h₂
      exact Pi.mulSingle_eq_of_ne hc _
    rw [h, Subgroup.mem_bot] at this
    simpa using congrFun this k
  · rw [oneWhole_iff (by decide)]
    intro g hg
    have h : ∀ k c i j, c ≠ k → k ≠ i → k ≠ j → g i c = g j c := fun k c i j hc hi hj =>
      inv_mul_eq_one.1 (mem_iff.1 (hg i j) ⟨(k, c), hc⟩ ⟨hi, hj⟩)
    refine ⟨g 0, fun i => mem_iff.2 fun p _ => inv_mul_eq_one.2 ?_⟩
    generalize p.1.2 = c
    fin_cases i
    · rfl
    · by_cases hc : c = 2
      · subst hc
        exact (h 0 2 1 2 (by decide) (by decide) (by decide)).trans
          (h 1 2 2 0 (by decide) (by decide) (by decide))
      · exact h 2 c 1 0 hc (by decide) (by decide)
    · by_cases hc : c = 1
      · subst hc
        exact (h 0 1 2 1 (by decide) (by decide) (by decide)).trans
          (h 2 1 1 0 (by decide) (by decide) (by decide))
      · exact h 1 c 2 0 hc (by decide) (by decide)

end Examples.ThreeAround
end Cascade.JointIdentification.OwnFrames
