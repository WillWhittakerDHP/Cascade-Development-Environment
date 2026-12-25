import CascadeMemory.Reference.Designation.AttributionPreservation
import Mathlib

/-!
# The designations behind one world

Which cases present a given world `W` in which whatever is referred to exists: existence and attributes are those of
`W`, specification is free, a slot that refers designates its referent, and any other slot designates nothing or an
absent candidate (`toWorld_eq_iff`).  The choices at different slots are independent, so with finitely many slots and
candidates they can be counted, which gives the size of an auxiliary code that recovers them (`card_designations`,
`exists_code_iff`).  This is the whole fibre; a restricted family of cases can have fewer.
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation

open Cascade.Reference

theorem filter_eq_iff {K : Type} {ex : K → Bool} {r : Option K} (h : ∀ k, r = some k → ex k = true) (o : Option K) :
    o.filter ex = r ↔ (∀ k, r = some k → o = some k) ∧ (r = none → ∀ k, o = some k → ex k = false) := by
  cases o <;> cases r <;> simp_all [Option.filter]

theorem toWorld_eq_iff {W : World} (hW : ∀ d k, W.ref d = some k → W.ex k = true) (c : Case) :
    toWorld c = W ↔ c.ex = W.ex ∧ c.val = W.val ∧ ∀ d, (∀ k, W.ref d = some k → c.desig d = some k) ∧
      (W.ref d = none → ∀ k, c.desig d = some k → W.ex k = false) := by
  obtain ⟨r, e, v⟩ := W
  simp only [toWorld, World.mk.injEq, funext_iff (f := nativeRef c), nativeRef]
  constructor
  · rintro ⟨hr, rfl, rfl⟩
    exact ⟨rfl, rfl, fun d => (filter_eq_iff (hW d) _).1 (hr d)⟩
  · rintro ⟨rfl, rfl, hr⟩
    exact ⟨fun d => (filter_eq_iff (hW d) _).2 (hr d), rfl, rfl⟩

section Finite
variable {D K : Type} [Fintype D] [Fintype K] {ref : D → Option K} {ex : K → Bool}

theorem card_designations (h : ∀ d k, ref d = some k → ex k = true) :
    Nat.card {g : D → Option K // ∀ d, (g d).filter ex = ref d} =
      (Nat.card {k // ex k = false} + 1) ^ Nat.card {d // ref d = none} := by
  classical
  have hs : ∀ d, Nat.card {o : Option K // o.filter ex = ref d} =
      if ref d = none then Nat.card {k // ex k = false} + 1 else 1 := fun d => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_option]
    cases hd : ref d with
    | none => simp [Option.filter, Fintype.card_subtype, add_comm]
    | some k =>
      have hk (o : Option K) : o.filter ex = some k ↔ o = some k := by
        simp [filter_eq_iff (r := some k) (fun _ e => h d _ (hd.trans e)) o]
      simp [hk]
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun d (o : Option K) => o.filter ex = ref d)), Nat.card_pi]
  simp only [hs, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  rw [Nat.card_eq_fintype_card (α := {d // ref d = none}), Fintype.card_subtype]

theorem exists_code_iff (h : ∀ d k, ref d = some k → ex k = true) (b : ℕ) :
    (∃ f : {g : D → Option K // ∀ d, (g d).filter ex = ref d} → Fin b → Bool, Function.Injective f) ↔
      (Nat.card {k // ex k = false} + 1) ^ Nat.card {d // ref d = none} ≤ 2 ^ b := by
  classical
  rw [← card_designations h, Nat.card_eq_fintype_card, show 2 ^ b = Fintype.card (Fin b → Bool) by simp,
    ← Function.Embedding.nonempty_iff_card_le]
  exact ⟨fun ⟨f, hf⟩ => ⟨⟨f, hf⟩⟩, fun ⟨f⟩ => ⟨f, f.2⟩⟩

end Finite

end Cascade.Reference.Designation
