import BookIII.History.Keyed

/-!
# BookIII.History.KeyedCase — middles 1, 2, 3 with keys A, A, B (crosswalk row C07)

The first draft's smallest separation of the unkeyed joining criterion from the keyed one (§15.2, finite check
J), transcribed and run against the current theorems.  Middles `0, 1, 2` (the draft's 1, 2, 3) carry keys
`A, A, B`.  Left occurrences sit at middles `0` and `2`, both with outer reading `p`; right occurrences at
middles `1` and `2`, both with reading `q`.

* `unkeyed_holds` — `MixClosed`: whenever a left and a right occurrence have middles with one key, the pair of
  readings is realized through one middle (the middle `2`).
* `keyed_fails` — `KMixClosed` fails: the left occurrence at `0` and the right occurrence at `1` share key `A`,
  and no single middle with key `A` carries both.
* `exchange_unkeyed_not_keyed` — through `mixClosed_iff_middleExchange` and `kMixClosed_iff_middleExchange`:
  Book I's middle exchange holds for the right relation that forgets the key and fails for the one that
  reports it.  "`p` and `q` go together" is right; "`p` and `q` go together at a junction with key `A`" is wrong.
* `witnesses` — the concrete witnesses: the realized pair uses middle `2`, whose key is `B`.
-/

set_option autoImplicit false

namespace Cascade.History.KeyedCase

open BookIII.Span Cascade.Relational

/-- The key of a middle: `A` (false) for middles `0, 1`; `B` (true) for middle `2`. -/
def key : Fin 3 → Bool := fun m => decide (m = 2)

/-- Left occurrences: at middles `0` and `2`. -/
def left : Bool → Fin 3 := fun o => if o then 2 else 0

/-- Right occurrences: at middles `1` and `2`. -/
def right : Bool → Fin 3 := fun o => if o then 2 else 1

/-- The one outer reading on each side (`p`, respectively `q`). -/
def reading : Bool → Unit := fun _ => ()

/-- **The unkeyed criterion holds.** -/
theorem unkeyed_holds : MixClosed key left right reading reading := by
  intro o₁ o₂ _
  exact ⟨true, true, rfl, rfl, rfl⟩

/-- **The keyed criterion fails.** -/
theorem keyed_fails : ¬ KMixClosed key left right reading reading := by
  intro h
  obtain ⟨o₁', o₂', hx, hk, -, -⟩ := h false false rfl
  cases o₁' <;> cases o₂' <;> revert hx hk <;> decide

/-- **Middle exchange holds without the key in the right relation and fails with it.** -/
theorem exchange_unkeyed_not_keyed :
    MiddleExchange (leftRel left reading) key (rightRel right reading) ∧
      ¬ MiddleExchange (leftRel left reading) key (rightRelK key right reading) :=
  ⟨(mixClosed_iff_middleExchange key left right reading reading).1 unkeyed_holds,
    fun h => keyed_fails ((kMixClosed_iff_middleExchange key left right reading reading).2 h)⟩

/-- The witnesses: the pair is realized through middle `2` alone, and its key is `B`, not `A`. -/
theorem witnesses :
    left true = right true ∧ key (left true) = true ∧ key (left false) = false ∧ key (right false) = false ∧
      left false ≠ right false := by decide

end Cascade.History.KeyedCase
