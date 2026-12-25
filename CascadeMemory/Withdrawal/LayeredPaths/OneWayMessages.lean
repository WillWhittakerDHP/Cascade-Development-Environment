import CascadeMemory.Withdrawal.LayeredPaths.Messages
import CascadeMemory.Withdrawal.Records.SeparatingMessages

/-!
# How many values a one-way message needs

A message that lets its recipient answer `f x y` for every `y` can take `N` values iff `f` has at most `N` distinct rows
(`exists_message_iff`).  For a left side of a layered path, a row is its withdrawal-indexed profile.

At a cut with `k` boundary values, promising that every table entry extends to a whole saves nothing on whether both
valves can be open: the least number of values is still `2 ^ k` (`exists_message_under_promise_iff`), or by
`OneWayCut.card_ge` at least `2 ^ k - 1` if the left valve can also be promised to open.  This holds although under the
promise "no permitted continuation separates them" is not an equivalence (`not_transitive_unseparated`).  A
message that need only serve partners open at a single value also takes `2 ^ k` values (`exists_message_to_single_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths.Messages

theorem exists_message_iff {X Y Z α : Type*} [Fintype α] [Nonempty Z] (f : X → Y → Z) :
    (∃ (msg : X → α) (answer : α → Y → Z), ∀ x y, answer (msg x) y = f x y) ↔
      (Set.range f).encard ≤ Fintype.card α := by
  rw [← exists_separating_iff]
  refine exists_congr fun r => ⟨fun ⟨a, h⟩ s s' e => funext fun y => by rw [← h, ← h, e], fun h => ?_⟩
  obtain ⟨a, ha⟩ := (Function.factorsThrough_iff (f := r) f).1 fun {s s'} => h s s'
  exact ⟨a, fun x y => (congrFun (congrFun ha x) y).symm⟩

namespace OneWayCut

variable {k : ℕ}

/-- Every entry of the three tables lies in a whole `(u, s, s', v)`. -/
def AllExtend {U T V : Type*} (L : U → T → Prop) (C : T → T → Prop) (R : T → V → Prop) : Prop :=
  (∀ u s, L u s → ∃ s' v, C s s' ∧ R s' v) ∧ (∀ s s', C s s' → (∃ u, L u s) ∧ ∃ v, R s' v) ∧
    ∀ s' v, R s' v → ∃ u s, L u s ∧ C s s'

/-- Some whole has both valves open. -/
def BothOpen {T : Type*} (L : Bool → T → Prop) (C : T → T → Prop) (R : T → Bool → Prop) : Prop :=
  ∃ s s', L true s ∧ C s s' ∧ R s' true

theorem allExtend_left_partner (A : Finset (Fin k)) (t : Fin k) : AllExtend (left A) Eq (partner t) :=
  ⟨fun _ s _ => ⟨s, false, rfl, .inl rfl⟩, fun _ _ _ => ⟨⟨false, .inl rfl⟩, false, .inl rfl⟩,
    fun s _ _ => ⟨false, s, .inl rfl, rfl⟩⟩

theorem bothOpen_left_partner (A : Finset (Fin k)) (t : Fin k) : BothOpen (left A) Eq (partner t) ↔ t ∈ A := by
  simp [BothOpen, left, partner]

theorem exists_message_to_single_iff {α : Type*} [Fintype α] :
    (∃ (msg : Finset (Fin k) → α) (answer : α → Fin k → Prop), ∀ A t, answer (msg A) t = opens A t) ↔
      2 ^ k ≤ Fintype.card α := by
  have inj : Function.Injective (opens (k := k)) := fun _ _ e => answers_determine fun t => iff_of_eq (congrFun e t)
  rw [exists_message_iff, inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_finset, Fintype.card_fin,
    Nat.cast_le]

theorem exists_message_under_promise_iff {α : Type*} [Fintype α] :
    (∃ (msg : (Bool → Fin k → Prop) → α) (answer : α → (Fin k → Fin k → Prop) → (Fin k → Bool → Prop) → Prop),
      ∀ L C R, AllExtend L C R → (answer (msg L) C R ↔ BothOpen L C R)) ↔ 2 ^ k ≤ Fintype.card α := by
  classical
  constructor
  · rintro ⟨msg, answer, h⟩
    have inj : Function.Injective fun A : Finset (Fin k) => msg (left A) := fun A A' e => by
      ext t
      rw [← bothOpen_left_partner, ← bothOpen_left_partner A', ← h _ _ _ (allExtend_left_partner A t),
        ← h _ _ _ (allExtend_left_partner A' t)]
      exact iff_of_eq (congrArg (fun a => answer a Eq (partner t)) e)
    simpa using Fintype.card_le_of_injective _ inj
  · intro h
    obtain ⟨g⟩ : Nonempty (Finset (Fin k) ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using h)
    refine ⟨fun L => g {t | L true t}, fun a C R => ∃ A, g A = a ∧ ∃ s s', s ∈ A ∧ C s s' ∧ R s' true,
      fun L C R _ => ?_⟩
    simp [BothOpen, g.injective.eq_iff]

theorem not_transitive_unseparated : ¬ ∀ L₁ L₂ L₃ : Bool → Fin 2 → Prop,
    (∀ C R, AllExtend L₁ C R → AllExtend L₂ C R → (BothOpen L₁ C R ↔ BothOpen L₂ C R)) →
    (∀ C R, AllExtend L₂ C R → AllExtend L₃ C R → (BothOpen L₂ C R ↔ BothOpen L₃ C R)) →
      ∀ C R, AllExtend L₁ C R → AllExtend L₃ C R → (BothOpen L₁ C R ↔ BothOpen L₃ C R) := by
  intro h
  have no (A : Finset (Fin 2)) (C) (R : Fin 2 → Bool → Prop) (h₁ : AllExtend (left A) C R)
      (h₂ : AllExtend (fun u s => u = false ∧ s = 0) C R) : False := by
    obtain ⟨s', _, hC, _⟩ := h₁.1 false 1 (.inl rfl)
    obtain ⟨⟨_, _, h⟩, _⟩ := h₂.2.1 1 s' hC
    exact absurd h (by decide)
  have := h (left ∅) (fun u s => u = false ∧ s = 0) (left {0}) (fun C R h₁ h₂ => (no _ C R h₁ h₂).elim)
    (fun C R h₂ h₃ => (no _ C R h₃ h₂).elim) Eq (partner 0) (allExtend_left_partner _ _) (allExtend_left_partner _ _)
  rw [bothOpen_left_partner, bothOpen_left_partner] at this
  simp at this

end OneWayCut

end Cascade.Withdrawal.LayeredPaths.Messages
