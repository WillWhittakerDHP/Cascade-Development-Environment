import Cascade.Observation
import Mathlib.Tactic

/-!
# B003 Target A — the consequences of adding a new distinction

Research Lean (not adopted), commission B003, participant formalizer-1.

Fix an available observation `s : M → B`, a question `q : M → A` and a candidate new observation
`o : M → C`, over a family `Γ : Set M`.  Everything is stated with the adopted
`Cascade.Observation.Resolves`, `Cascade.Answer.Field` and `Cascade.Family.restrict`.

The one new notion is `Confused Γ s q x y` (the residual pair catalogue of `s`).
-/

namespace B003.Refinement

open Cascade.Observation Cascade.Family

section General

variable {M B C A : Type}

/-! ## 1. The residual pair catalogue -/

/-- `x, y` are **confused** by `s` for `q` on `Γ`: both in the family, same `s`-outcome,
different answers. -/
def Confused (Γ : Set M) (s : M → B) (q : M → A) (x y : M) : Prop :=
  x ∈ Γ ∧ y ∈ Γ ∧ s x = s y ∧ q x ≠ q y

/-- `s` resolves `q` iff it leaves no confused pair. -/
theorem resolves_iff_no_confused {Γ : Set M} {s : M → B} {q : M → A} :
    Resolves Γ s q ↔ ∀ x y, ¬ Confused Γ s q x y := by
  constructor
  · rintro h x y ⟨hx, hy, hs, hq⟩
    exact hq (h x hx y hy hs)
  · intro h x hx y hy hs
    by_contra hq
    exact h x y ⟨hx, hy, hs, hq⟩

/-! ## 2. Completion -/

/-- **Completion theorem.** Adding `o` to `s` resolves `q` iff `o` separates every confused pair. -/
theorem resolves_pair_iff {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ x y, Confused Γ s q x y → o x ≠ o y := by
  constructor
  · rintro h x y ⟨hx, hy, hs, hq⟩ ho
    exact hq (h x hx y hy (Prod.ext hs ho))
  · intro h x hx y hy he
    by_contra hq
    exact h x y ⟨hx, hy, congrArg Prod.fst he, hq⟩ (congrArg Prod.snd he)

/-- Completion in the adopted outcome form: every joint outcome `(b, c)` leaves at most one answer. -/
theorem resolves_pair_iff_outcomes {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    (∀ x y, Confused Γ s q x y → o x ≠ o y) ↔
      ∀ bc : B × C,
        (Cascade.Answer.Field (restrict Γ fun m => (s m, o m) = bc) q).Subsingleton :=
  resolves_pair_iff.symm.trans resolves_iff_outcomes

/-! ## 3. The least refinement is canonical -/

/-- Kernel form of completion. -/
theorem resolves_pair_iff_kernel {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, s x = s y → o x = o y → q x = q y := by
  constructor
  · intro h x hx y hy hs ho
    exact h x hx y hy (Prod.ext hs ho)
  · intro h x hx y hy he
    exact h x hx y hy (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- `(s, q)` itself resolves `q`. -/
theorem resolves_self_pair (Γ : Set M) (s : M → B) (q : M → A) :
    Resolves Γ (fun m => (s m, q m)) q :=
  fun _ _ _ _ he => congrArg Prod.snd he

/-- **Canonical refinement.** `(s, o)` resolves `q` on `Γ` iff the kernel of `(s, o)` on `Γ` is
contained in the kernel of `(s, q)` on `Γ`.  With `resolves_self_pair`, `ker (s, q)` restricted to `Γ`
is the coarsest refinement of `ker s` that determines `q`. -/
theorem resolves_pair_iff_kernel_le {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, (s x, o x) = (s y, o y) → (s x, q x) = (s y, q y) := by
  constructor
  · intro h x hx y hy he
    have h1 : s x = s y := congrArg Prod.fst he
    rw [h1, h x hx y hy he]
  · intro h x hx y hy he
    exact congrArg Prod.snd (h x hx y hy he)

/-- Coarsest: any refinement `r` of `ker s` (on `Γ`) that resolves `q` refines `ker (s, q)` on `Γ`;
and `(s, q)` is itself such a refinement. -/
theorem joint_kernel_coarsest {Γ : Set M} {s : M → B} {q : M → A} :
    (∀ x ∈ Γ, ∀ y ∈ Γ, (s x, q x) = (s y, q y) → s x = s y) ∧
    Resolves Γ (fun m => (s m, q m)) q ∧
    ∀ {R : Type} (r : M → R), (∀ x ∈ Γ, ∀ y ∈ Γ, r x = r y → s x = s y) → Resolves Γ r q →
      ∀ x ∈ Γ, ∀ y ∈ Γ, r x = r y → (s x, q x) = (s y, q y) :=
  ⟨fun _ _ _ _ he => congrArg Prod.fst he, resolves_self_pair Γ s q,
   fun _ hr hq x hx y hy he => Prod.ext (hr x hx y hy he) (hq x hx y hy he)⟩

/-! ## 4. Refinement of presentation adds nothing -/

/-- If `o` factors through `s` on `Γ`, it separates no confused pair. -/
theorem presentation_separates_nothing {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (f : B → C) (hf : ∀ m ∈ Γ, o m = f (s m)) :
    ∀ x y, Confused Γ s q x y → o x = o y := by
  rintro x y ⟨hx, hy, hs, -⟩
  rw [hf x hx, hf y hy, hs]

/-- If `o` factors through `s` on `Γ`, adding it changes nothing. -/
theorem presentation_resolves_iff {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (f : B → C) (hf : ∀ m ∈ Γ, o m = f (s m)) :
    Resolves Γ (fun m => (s m, o m)) q ↔ Resolves Γ s q := by
  rw [resolves_pair_iff, resolves_iff_no_confused]
  constructor
  · intro h x y hc
    exact h x y hc (presentation_separates_nothing f hf x y hc)
  · intro h x y hc
    exact absurd hc (h x y)

/-! ## 5. Warrant progress implies pair progress -/

/-- **Warrant progress ⇒ pair progress.** If some sub-outcome `{o = c}` of an `s`-cell `{s = b}` has a
nonempty answer field strictly smaller than the cell's, then `o` separates some confused pair. -/
theorem warrant_progress_separates {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} (b : B) (c : C)
    (hne : (Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q).Nonempty)
    (hlt : Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q ⊂
      Cascade.Answer.Field (restrict Γ fun m => s m = b) q) :
    ∃ x y, Confused Γ s q x y ∧ o x ≠ o y := by
  obtain ⟨_, ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, rfl⟩⟩ := hne
  obtain ⟨a, ⟨y, ⟨hy, hys⟩, rfl⟩, hya⟩ := Set.exists_of_ssubset hlt
  have hyo : o y ≠ c := fun h => hya ⟨y, ⟨⟨hy, hys⟩, h⟩, rfl⟩
  refine ⟨x, y, ⟨hx, hy, hxs.trans hys.symm, fun h => hya ?_⟩, fun h => hyo (h ▸ hxo)⟩
  exact ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, h⟩

/-- A sufficient condition for a sub-outcome not to shrink a cell's field: every answer of the cell
is met inside the sub-outcome. -/
theorem field_sub_eq_of_cover {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} (b : B) (c : C)
    (h : ∀ y ∈ Γ, s y = b → ∃ x ∈ Γ, s x = b ∧ o x = c ∧ q x = q y) :
    Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q =
      Cascade.Answer.Field (restrict Γ fun m => s m = b) q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨⟨hx, hxs⟩, -⟩, rfl⟩
    exact ⟨x, ⟨hx, hxs⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    obtain ⟨x, hx, hxs, hxo, hq⟩ := h y hy hys
    exact ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, hq⟩

end General

/-! ### 5'. The converse fails: one `s`-cell of four points with answers 0,1,0,1;
`o` splits it into points {0,1} (answers 0,1) and {2,3} (answers 0,1). -/

namespace FourPoint

def s : Fin 4 → Unit := fun _ => ()
def q : Fin 4 → Bool := fun m => decide (m.val % 2 = 1)
def o : Fin 4 → Bool := fun m => decide (2 ≤ m.val)

theorem cover : ∀ c : Bool, ∀ y : Fin 4, ∃ x : Fin 4, o x = c ∧ q x = q y := by decide

/-- `o` separates a confused pair of `s`, yet no sub-outcome strictly shrinks any nonempty field. -/
theorem converse_fails :
    (∃ x y, Confused Set.univ s q x y ∧ o x ≠ o y) ∧
    ¬ ∃ (b : Unit) (c : Bool),
      (Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q).Nonempty ∧
      Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q ⊂
        Cascade.Answer.Field (restrict Set.univ fun m => s m = b) q := by
  refine ⟨⟨0, 3, ⟨trivial, trivial, rfl, by decide⟩, by decide⟩, ?_⟩
  rintro ⟨b, c, -, hlt⟩
  rw [field_sub_eq_of_cover b c (fun y _ _ => by
      obtain ⟨x, hxo, hxq⟩ := cover c y
      exact ⟨x, trivial, rfl, hxo, hxq⟩)] at hlt
  exact hlt.ne rfl

end FourPoint

/-! ## 6. The completing new axis is not unique -/

namespace XorAxis

def s : Bool × Bool → Bool := Prod.fst
def q : Bool × Bool → Bool := fun m => xor m.1 m.2
def o₁ : Bool × Bool → Bool := Prod.snd

/-! Two axes complete `s`: the second coordinate `o₁`, and the question `q` itself (the xor of the
two coordinates), which always does (`resolves_self_pair`).  Neither is a function of the other. -/

theorem completes₁ : Resolves Set.univ (fun m => (s m, o₁ m)) q := by
  rintro ⟨a, b⟩ - ⟨c, d⟩ - h
  simp only [s, o₁, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem completes₂ : Resolves Set.univ (fun m => (s m, q m)) q :=
  resolves_self_pair Set.univ s q

/-- `q` does not factor through `o₁`. -/
theorem q_not_through_o₁ : ¬ ∃ f : Bool → Bool, ∀ m, q m = f (o₁ m) := by
  rintro ⟨f, hf⟩
  have h1 := hf (false, false)
  have h2 := hf (true, false)
  simp only [o₁, q] at h1 h2
  rw [← h1] at h2
  exact absurd h2 (by decide)

/-- `o₁` does not factor through `q`. -/
theorem o₁_not_through_q : ¬ ∃ f : Bool → Bool, ∀ m, o₁ m = f (q m) := by
  rintro ⟨f, hf⟩
  have h1 := hf (false, false)
  have h2 := hf (true, true)
  simp only [o₁, q] at h1 h2
  rw [show xor true true = xor false false from rfl, ← h1] at h2
  exact absurd h2 (by decide)

/-- No constant observation (of any type) completes `s`. -/
theorem not_constant {C : Type} (c : C) : ¬ Resolves Set.univ (fun m => (s m, c)) q := by
  intro h
  have := h (false, false) trivial (false, true) trivial rfl
  exact absurd this (by decide)

/-- What is unique is the joint refinement: both completions have exactly the kernel of `(s, q)`
(for the completion by `q` itself this is the identity). -/
theorem joint_kernels_equal (x y : Bool × Bool) :
    ((s x, o₁ x) = (s y, o₁ y) ↔ (s x, q x) = (s y, q y)) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Item 6 assembled. -/
theorem not_unique :
    Resolves Set.univ (fun m => (s m, o₁ m)) q ∧ Resolves Set.univ (fun m => (s m, q m)) q ∧
    (¬ ∃ f : Bool → Bool, ∀ m, q m = f (o₁ m)) ∧ (¬ ∃ f : Bool → Bool, ∀ m, o₁ m = f (q m)) ∧
    (∀ (C : Type) (c : C), ¬ Resolves Set.univ (fun m => (s m, c)) q) :=
  ⟨completes₁, completes₂, q_not_through_o₁, o₁_not_through_q, fun _ c => not_constant c⟩

end XorAxis

/-! ## 7. Family dependence (an illustrative model, not physics)

Situations `(b₁, b₂, m) : ℤ × ℤ × ℤ`; sample reading `s = b₂ + m`; control reading `o = b₁`;
question `q = m`. -/

namespace Differential

abbrev Sit := ℤ × ℤ × ℤ

def s : Sit → ℤ := fun p => p.2.1 + p.2.2
def o : Sit → ℤ := fun p => p.1
def q : Sit → ℤ := fun p => p.2.2

/-- Shared background: `b₁ = b₂`. -/
def Γshared : Set Sit := {p | p.1 = p.2.1}
/-- Independent backgrounds. -/
def Γindep : Set Sit := Set.univ

theorem shared_completes : Resolves Γshared (fun p => (s p, o p)) q := by
  rw [resolves_pair_iff_kernel]
  rintro ⟨a, b, m⟩ hx ⟨a', b', m'⟩ hy hs ho
  simp only [Γshared, Set.mem_ofPred_eq] at hx hy
  simp only [s, o, q] at hs ho ⊢
  omega

theorem shared_s_alone_fails : ¬ Resolves Γshared s q := by
  intro h
  have := h (0, 0, 0) rfl (1, 1, -1) rfl (by decide)
  exact absurd this (by decide)

theorem indep_fails : ¬ Resolves Γindep (fun p => (s p, o p)) q := by
  intro h
  have := h (0, 0, 0) trivial (0, 1, -1) trivial (by decide)
  exact absurd this (by decide)

/-- The control alone says nothing about `m` on the shared family. -/
theorem control_alone_fails : ¬ Resolves Γshared o q := by
  intro h
  have := h (0, 0, 0) rfl (0, 0, 1) rfl rfl
  exact absurd this (by decide)

/-- ... equivalently, `q` does not factor through `o` on `Γshared`. -/
theorem q_not_through_o : ¬ ∃ f : ℤ → ℤ, ∀ p ∈ Γshared, q p = f (o p) := by
  rintro ⟨f, hf⟩
  have h1 := hf (0, 0, 0) rfl
  have h2 := hf (0, 0, 1) rfl
  simp only [q, o] at h1 h2
  omega

end Differential

/-! ## 8. Restriction -/

section Restriction

variable {M B C A : Type}

theorem confused_mono {Γ Γ' : Set M} (h : Γ' ⊆ Γ) {s : M → B} {q : M → A} {x y : M}
    (hc : Confused Γ' s q x y) : Confused Γ s q x y :=
  ⟨h hc.1, h hc.2.1, hc.2.2⟩

/-- Completion is preserved under restriction. -/
theorem completes_restrict {Γ Γ' : Set M} (h : Γ' ⊆ Γ) {s : M → B} {o : M → C} {q : M → A}
    (hc : Resolves Γ (fun m => (s m, o m)) q) : Resolves Γ' (fun m => (s m, o m)) q :=
  resolves_pair_iff.2 fun x y hxy => resolves_pair_iff.1 hc x y (confused_mono h hxy)

end Restriction

namespace Differential

/-- Need is not monotone (1): restriction turns `o` from useless into completing. -/
theorem restriction_makes_needed :
    Γshared ⊆ Γindep ∧ ¬ Resolves Γindep (fun p => (s p, o p)) q ∧
    Resolves Γshared (fun p => (s p, o p)) q ∧ ¬ Resolves Γshared s q :=
  ⟨Set.subset_univ _, indep_fails, shared_completes, shared_s_alone_fails⟩

/-- A further restriction: shared background fixed at `0`. -/
def Γzero : Set Sit := {p | p.1 = p.2.1 ∧ p.2.1 = 0}

/-- Need is not monotone (2): on `Γshared`, `o` is needed (`s` alone fails, `(s, o)` completes); on
the subfamily `Γzero`, `s` alone resolves, so `o` is unnecessary. -/
theorem restriction_makes_unneeded :
    Γzero ⊆ Γshared ∧ ¬ Resolves Γshared s q ∧ Resolves Γshared (fun p => (s p, o p)) q ∧
    Resolves Γzero s q := by
  refine ⟨fun p hp => hp.1, shared_s_alone_fails, shared_completes, ?_⟩
  rintro ⟨a, b, m⟩ ⟨-, hb⟩ ⟨a', b', m'⟩ ⟨-, hb'⟩ hs
  simp only at hb hb'
  simp only [s, q] at hs ⊢
  omega

end Differential

end B003.Refinement
