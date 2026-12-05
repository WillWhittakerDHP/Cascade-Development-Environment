import Cascade.Agreement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! Retrospective comparison for the November 28 Integrated program. These are new
proofs. The profile grammar is ordinary finite Boolean syntax on an arbitrary
index type. The final section reads two classifications at the very same leaf. -/
namespace IntegratedRecovery

variable {I : Type}

inductive Test (I : Type) where
  | truth
  | atom (i : I)
  | neg (f : Test I)
  | conj (f g : Test I)

namespace Test

def eval (p : I → Bool) : Test I → Prop
  | .truth => True
  | .atom i => p i = true
  | .neg f => ¬ eval p f
  | .conj f g => eval p f ∧ eval p g

def indices : Test I → List I
  | .truth => []
  | .atom i => [i]
  | .neg f => indices f
  | .conj f g => indices f ++ indices g

theorem local_eval (p q : I → Bool) (f : Test I)
    (h : ∀ i ∈ f.indices, p i = q i) : f.eval p ↔ f.eval q := by
  induction f with
  | truth => rfl
  | atom i => simp [eval, h i (by simp [indices])]
  | neg f ih => exact not_congr (ih h)
  | conj f g ih jh =>
    exact and_congr (ih fun i hi => h i (List.mem_append_left _ hi))
      (jh fun i hi => h i (List.mem_append_right _ hi))

def describe (p : I → Bool) : List I → Test I
  | [] => .truth
  | i :: is => .conj (if p i then .atom i else .neg (.atom i)) (describe p is)

theorem eval_describe (p q : I → Bool) (is : List I) :
    (describe p is).eval q ↔ ∀ i ∈ is, q i = p i := by
  induction is with
  | nil => simp [describe, eval]
  | cons i is ih =>
    cases h : p i <;> simp [describe, eval, h, ih, Bool.not_eq_true]

end Test

def field (Γ : Set (I → Bool)) (prem question : Test I) : Set Bool :=
  {b | ∃ p ∈ Γ, prem.eval p ∧ (question.eval p ↔ b = true)}

def FiniteMatch (Γ Δ : Set (I → Bool)) : Prop :=
  ∀ p ∈ Γ, ∀ is : List I, ∃ q ∈ Δ, ∀ i ∈ is, q i = p i

/-- A finite list of jointly signed answers is one test. Conversely every premise and
question depend jointly on one finite list. No finite-family hypothesis. -/
theorem field_subset_iff_finiteMatch (Γ Δ : Set (I → Bool)) :
    (∀ f g : Test I, field Γ f g ⊆ field Δ f g) ↔ FiniteMatch Γ Δ := by
  constructor
  · intro h p hp is
    have hd : (Test.describe p is).eval p := (Test.eval_describe ..).2 (by simp)
    have ht : true ∈ field Γ (Test.describe p is) .truth :=
      ⟨p, hp, hd, by simp [Test.eval]⟩
    obtain ⟨q, hq, hdq, _⟩ := h _ _ ht
    exact ⟨q, hq, (Test.eval_describe ..).1 hdq⟩
  · intro h f g b
    rintro ⟨p, hp, hf, hg⟩
    obtain ⟨q, hq, eq⟩ := h p hp (f.indices ++ g.indices)
    have f_eq := Test.local_eval q p f fun i hi => eq i (List.mem_append_left _ hi)
    have g_eq := Test.local_eval q p g fun i hi => eq i (List.mem_append_right _ hi)
    exact ⟨q, hq, f_eq.2 hf, g_eq.trans hg⟩

/-- Exactly the profile families determined by their finite Boolean answer fields
against arbitrary rivals are those containing every finitely matchable profile,
in the one-sided sense that field inclusion into them forces profile inclusion. -/
theorem finite_closure_criterion (Δ : Set (I → Bool)) :
    (∀ Γ, (∀ f g : Test I, field Γ f g ⊆ field Δ f g) → Γ ⊆ Δ) ↔
    ∀ p, (∀ is : List I, ∃ q ∈ Δ, ∀ i ∈ is, q i = p i) → p ∈ Δ := by
  constructor
  · intro h p hp
    apply h {p} _ (Set.mem_singleton p)
    apply (field_subset_iff_finiteMatch _ _).2
    intro q hq
    simpa [Set.mem_singleton_iff.mp hq] using hp
  · intro h Γ hsub p hp
    exact h p ((field_subset_iff_finiteMatch _ _).1 hsub p hp)

section CoLocation

variable {A B L : Type}

/-- Two feature inventories on one carrier. A leaf can have at most one feature
of each inventory. The cross-inventory same-leaf readings must be exactly R.
There is no independent marginal-presence or total-classification requirement. -/
def RealizesPairs (R : A → B → Prop) (L : Type) : Prop :=
  ∃ (left : L → A → Prop) (right : L → B → Prop),
    (∀ l a a', left l a → left l a' → a = a') ∧
    (∀ l b b', right l b → right l b' → b = b') ∧
    ∀ a b, R a b ↔ ∃ l, left l a ∧ right l b

abbrev Pairs (R : A → B → Prop) := { p : A × B // R p.1 p.2 }

/-- A complete cross-feature trace is realizable on the specified leaves exactly
when they have room for a distinct witness for every positive pair. -/
theorem realizesPairs_iff (R : A → B → Prop) :
    RealizesPairs R L ↔ Nonempty (Pairs R ↪ L) := by
  classical
  constructor
  · rintro ⟨left, right, hl, hr, ht⟩
    have pick (p : Pairs R) : ∃ l, left l p.val.1 ∧ right l p.val.2 :=
      (ht _ _).1 p.property
    refine ⟨⟨fun p => (pick p).choose, ?_⟩⟩
    intro p q h
    have eq : (pick p).choose = (pick q).choose := h
    have hp := (pick p).choose_spec
    have hq := (pick q).choose_spec
    rw [eq] at hp
    exact Subtype.ext (Prod.ext (hl _ _ _ hp.1 hq.1) (hr _ _ _ hp.2 hq.2))
  · rintro ⟨e⟩
    let left (l : L) (a : A) := ∃ p : Pairs R, e p = l ∧ p.val.1 = a
    let right (l : L) (b : B) := ∃ p : Pairs R, e p = l ∧ p.val.2 = b
    refine ⟨left, right, ?_, ?_, ?_⟩
    · rintro l a a' ⟨p, ep, rfl⟩ ⟨q, eq, rfl⟩
      rw [e.injective (ep.trans eq.symm)]
    · rintro l b b' ⟨p, ep, rfl⟩ ⟨q, eq, rfl⟩
      rw [e.injective (ep.trans eq.symm)]
    · intro a b
      constructor
      · intro hab
        let p : Pairs R := ⟨(a,b), hab⟩
        exact ⟨e p, ⟨p, rfl, rfl⟩, ⟨p, rfl, rfl⟩⟩
      · rintro ⟨l, ⟨p, ep, ha⟩, ⟨q, eq, hb⟩⟩
        have same := e.injective (ep.trans eq.symm)
        subst q
        rw [← ha, ← hb]
        exact p.property

theorem allPairs_iff (m n k : Nat) :
    RealizesPairs (fun (_ : Fin m) (_ : Fin n) => True) (Fin k) ↔ m * n ≤ k := by
  rw [realizesPairs_iff, Function.Embedding.nonempty_iff_card_le]
  let e : Pairs (fun (_ : Fin m) (_ : Fin n) => True) ≃ Fin m × Fin n :=
    ⟨Subtype.val, fun p => ⟨p, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp

end CoLocation

end IntegratedRecovery
