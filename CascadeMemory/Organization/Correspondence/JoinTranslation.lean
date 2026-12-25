import Mathlib

/-!
# Translations that coarsen a shared variable: when the read relation commutes, where laws break

Two relations are *joined* on a shared variable: `R x w ∧ S y w`. Translating by a map `f` on the sort of the shared
variable, the relation computed from the translated data always contains the translated relation (`push2_join_le`);
they agree exactly when `f` has the *exchange property* (`push_join_eq_iff`): two partial witnesses lying in one
kernel class are completed by a single witness in that class. A universal law whose antecedent is the join can fail
after translation only at a *spurious* join, one that does not lift (`violation_spurious`).

Instances:
* Pair relation of an incidence (`PairRel`): merging wholes. The merge `{a}`,`{b}` ↦ one whole, with
  `T = {a,b}` retained, keeps the pushed-forward pair relation functional but the recomputed one not
  (`Merge.*`).  Under the pair law two distinct wholes share at most one member (`shared_subsingleton`).
* Adjoining a union whole admits a retraction fixing old objects (here `T` contains the union) yet
  breaks pair uniqueness (`Adjoin.*`): the law is not preserved by homomorphic equivalence.
* Edge functionality (`edge_functional_image_iff`): the image of a relation along `f` and `g` is functional
  iff targets of sources that `f` identifies have the same image under `g`.
-/

namespace Cascade.Organization.Correspondence.JoinTranslation

universe u v w z

variable {X : Type u} {Y : Type v} {W : Type w} {W' : Type z}

/-- Join of two relations on their shared last variable. -/
def join (R : X → W → Prop) (S : Y → W → Prop) (x : X) (y : Y) (t : W) : Prop := R x t ∧ S y t

/-- Translate the shared variable of a binary relation.  For an incidence and a map `f` that merges wholes this is the
merged incidence: a member belongs to a merged whole iff it belongs to one of its parts. -/
def push (f : W → W') (R : X → W → Prop) (x : X) (t' : W') : Prop := ∃ t, f t = t' ∧ R x t

/-- Translate the shared variable of a ternary relation. -/
def push3 (f : W → W') (J : X → Y → W → Prop) (x : X) (y : Y) (t' : W') : Prop :=
  ∃ t, f t = t' ∧ J x y t

/-- Exchange: partial witnesses in one kernel class are completed in that class. -/
def Exchange (f : W → W') (R : X → W → Prop) (S : Y → W → Prop) : Prop :=
  ∀ x y t₁ t₂, R x t₁ → S y t₂ → f t₁ = f t₂ → ∃ t, f t = f t₁ ∧ R x t ∧ S y t

theorem push2_join_le (f : W → W') (R : X → W → Prop) (S : Y → W → Prop) {x y t'} :
    push3 f (join R S) x y t' → join (push f R) (push f S) x y t' := by
  rintro ⟨t, rfl, hR, hS⟩
  exact ⟨⟨t, rfl, hR⟩, ⟨t, rfl, hS⟩⟩

theorem push_join_eq_iff (f : W → W') (R : X → W → Prop) (S : Y → W → Prop) :
    (∀ x y t', join (push f R) (push f S) x y t' → push3 f (join R S) x y t') ↔ Exchange f R S := by
  constructor
  · intro h x y t₁ t₂ hR hS hf
    obtain ⟨t, ht, hR', hS'⟩ := h x y (f t₁) ⟨⟨t₁, rfl, hR⟩, ⟨t₂, hf.symm, hS⟩⟩
    exact ⟨t, ht, hR', hS'⟩
  · rintro h x y t' ⟨⟨t₁, rfl, hR⟩, ⟨t₂, h₂, hS⟩⟩
    obtain ⟨t, ht, hR', hS'⟩ := h x y t₁ t₂ hR hS h₂.symm
    exact ⟨t, ht, hR', hS'⟩

/-! ## The pair relation of an incidence and merging wholes -/

variable {M : Type u}

/-- The relation from unordered pairs of distinct members to wholes. -/
def PairRel (I : M → W → Prop) (a b : M) (t : W) : Prop := a ≠ b ∧ I a t ∧ I b t

/-- Pair-identity law: the pair relation is functional. -/
def PairFunctional (I : M → W → Prop) : Prop :=
  ∀ a b t₁ t₂, PairRel I a b t₁ → PairRel I a b t₂ → t₁ = t₂

theorem pushed_pair_functional (f : W → W') (I : M → W → Prop) (h : PairFunctional I) :
    ∀ a b t₁' t₂', push3 f (PairRel I) a b t₁' → push3 f (PairRel I) a b t₂' → t₁' = t₂' := by
  rintro a b _ _ ⟨t₁, rfl, hp₁⟩ ⟨t₂, rfl, hp₂⟩
  rw [h a b t₁ t₂ hp₁ hp₂]

theorem shared_subsingleton (I : M → W → Prop) (h : PairFunctional I) {c t : W} (hne : c ≠ t) :
    {m | I m c ∧ I m t}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  exact hne (h a b c t ⟨hab, ha.1, hb.1⟩ ⟨hab, ha.2, hb.2⟩)

theorem pushed_le_recomputed (f : W → W') (I : M → W → Prop) {a b t'} :
    push3 f (PairRel I) a b t' → PairRel (push f I) a b t' := by
  rintro ⟨t, rfl, hab, ha, hb⟩
  exact ⟨hab, ⟨t, rfl, ha⟩, ⟨t, rfl, hb⟩⟩

theorem violation_spurious (f : W → W') (I : M → W → Prop) (h : PairFunctional I)
    {a b : M} {t₁' t₂' : W'} (h₁ : PairRel (JoinTranslation.push f I) a b t₁')
    (h₂ : PairRel (JoinTranslation.push f I) a b t₂')
    (hne : t₁' ≠ t₂') :
    ¬ push3 f (PairRel I) a b t₁' ∨ ¬ push3 f (PairRel I) a b t₂' := by
  by_contra hc
  push Not at hc
  exact hne (pushed_pair_functional f I h a b t₁' t₂' hc.1 hc.2)

namespace Merge

/-- Members a = 0, b = 1; wholes A = 0, B = 1, T = 2. -/
def I : Fin 2 → Fin 3 → Prop
  | 0, 0 => True
  | 1, 1 => True
  | _, 2 => True
  | _, _ => False

/-- Merge A and B into 0, keep T as 1. -/
def f : Fin 3 → Fin 2
  | 2 => 1
  | _ => 0

instance : DecidableRel I := fun a t => by
  unfold I; split <;> infer_instance

theorem old_functional : PairFunctional I := by
  intro a b t₁ t₂
  unfold PairRel
  revert a b t₁ t₂
  decide

theorem recomputed_not_functional : ¬ PairFunctional (push f I) := by
  intro h
  have h0 : PairRel (push f I) 0 1 0 := ⟨by decide, ⟨0, rfl, trivial⟩, ⟨1, rfl, trivial⟩⟩
  have h1 : PairRel (push f I) 0 1 1 := ⟨by decide, ⟨2, rfl, trivial⟩, ⟨2, rfl, trivial⟩⟩
  exact absurd (h 0 1 0 1 h0 h1) (by decide)

theorem pushed_functional :
    ∀ a b t₁' t₂', push3 f (PairRel I) a b t₁' → push3 f (PairRel I) a b t₂' → t₁' = t₂' :=
  pushed_pair_functional f I old_functional

theorem not_exchange : ¬ Exchange f I I := by
  intro h
  obtain ⟨t, ht, ha, hb⟩ := h 0 1 0 1 trivial trivial rfl
  revert t ht ha hb
  decide

end Merge

namespace Adjoin

/-- Adjoin a whole (`none`) whose fibre is the union of A and B. -/
def J : Fin 2 → Option (Fin 3) → Prop
  | a, some t => Merge.I a t
  | a, none => Merge.I a 0 ∨ Merge.I a 1

/-- The retraction fixing old objects: send the adjoined whole to T. -/
def r : Option (Fin 3) → Fin 3
  | some t => t
  | none => 2

theorem retraction_hom : ∀ a t, J a t → Merge.I a (r t) := by
  intro a t
  cases t with
  | none => intro _; simp only [r]; fin_cases a <;> decide
  | some t => exact id

theorem inclusion_hom : ∀ a t, Merge.I a t → J a (some t) := fun _ _ => id

theorem adjoined_not_functional : ¬ PairFunctional J := by
  intro h
  have h0 : PairRel J 0 1 none := ⟨by decide, Or.inl trivial, Or.inr trivial⟩
  have h1 : PairRel J 0 1 (some 2) := ⟨by decide, trivial, trivial⟩
  exact absurd (h 0 1 none (some 2) h0 h1) (by simp)

end Adjoin

/-! ## Edge functionality under translation of both ends -/

theorem edge_functional_image_iff {X' : Type u} {Y' : Type v} (f : X → X') (g : Y → Y')
    (E : X → Y → Prop) :
    (∀ x' y₁' y₂', Relation.Map E f g x' y₁' → Relation.Map E f g x' y₂' → y₁' = y₂') ↔
      ∀ x₁ x₂ y₁ y₂, E x₁ y₁ → E x₂ y₂ → f x₁ = f x₂ → g y₁ = g y₂ := by
  constructor
  · intro h x₁ x₂ y₁ y₂ h₁ h₂ hf
    exact h (f x₁) (g y₁) (g y₂) ⟨x₁, y₁, h₁, rfl, rfl⟩ ⟨x₂, y₂, h₂, hf.symm, rfl⟩
  · rintro h _ _ _ ⟨x₁, y₁, h₁, rfl, rfl⟩ ⟨x₂, y₂, h₂, hx, rfl⟩
    exact h x₁ x₂ y₁ y₂ h₁ h₂ hx.symm

end Cascade.Organization.Correspondence.JoinTranslation
