import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Which relations are future equivalences, and when short words decide them

Let the operations in `Ω` act on the states.

* An equivalence relation is the future equivalence of some report exactly when every operation in `Ω` preserves it
  (`exists_fut_iff`).  The report that sends a state to its class will do.
* If the words over `Ω` act exactly as the members of a family of maps, two states have the same future iff the report
  agrees after each map of the family (`fut_iff_normal`).
* So if `Ω` contains an operation that changes nothing and any two operations of `Ω` in succession act as one, words of
  length one decide (`fut_iff_single`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence

open Withdrawal.Ledgers.EntryLedger (Fut runOps le_fut fut_act)

universe u in
theorem exists_fut_iff {S : Type u} {Op : Type*} (act : S → Op → S) (Ω : Set Op) (R : Setoid S) :
    (∃ (O : Type u) (obs : S → O), ∀ s s', R s s' ↔ Fut act obs Ω s s') ↔
      ∀ o ∈ Ω, ∀ s s', R s s' → R (act s o) (act s' o) := by
  constructor
  · rintro ⟨O, obs, h⟩ o ho s s' r
    exact (h _ _).2 (fut_act ((h _ _).1 r) ho)
  · intro h
    exact ⟨Quotient R, Quotient.mk R, fun s s' =>
      ⟨le_fut (fun s s' => R s s') (fun _ _ => Quotient.sound) fun s s' o ho => h o ho s s',
        fun k => Quotient.exact (show Quotient.mk R s = Quotient.mk R s' from k [] (by simp))⟩⟩

variable {S Op O T : Type*} {act : S → Op → S} {obs : S → O} {Ω : Set Op} {s s' : S}

theorem fut_iff_normal (n : T → S → S)
    (h1 : ∀ w : List Op, (∀ o ∈ w, o ∈ Ω) → ∃ t, ∀ s, runOps act s w = n t s)
    (h2 : ∀ t, ∃ w : List Op, (∀ o ∈ w, o ∈ Ω) ∧ ∀ s, runOps act s w = n t s) :
    Fut act obs Ω s s' ↔ ∀ t, obs (n t s) = obs (n t s') := by
  constructor
  · intro h t
    obtain ⟨w, hw, e⟩ := h2 t
    rw [← e, ← e]
    exact h w hw
  · intro h w hw
    obtain ⟨t, e⟩ := h1 w hw
    rw [e, e]
    exact h t

theorem fut_iff_single (h0 : ∃ o ∈ Ω, ∀ s, act s o = s)
    (hc : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ c ∈ Ω, ∀ s, act (act s a) b = act s c) :
    Fut act obs Ω s s' ↔ ∀ o ∈ Ω, obs (act s o) = obs (act s' o) := by
  refine (fut_iff_normal (act := act) (obs := obs) (Ω := Ω) (fun (o : Ω) s => act s o) (fun w hw => ?_)
    fun o => ⟨[o.1], by simp, fun _ => rfl⟩).trans Subtype.forall
  induction w with
  | nil =>
    obtain ⟨o, ho, e⟩ := h0
    exact ⟨⟨o, ho⟩, fun s => (e s).symm⟩
  | cons a w ih =>
    obtain ⟨⟨b, hb⟩, e⟩ := ih fun o ho => hw o (.tail _ ho)
    obtain ⟨c, hc, e'⟩ := hc a (hw a (.head _)) b hb
    exact ⟨⟨c, hc⟩, fun s => (e _).trans (e' s)⟩

end Cascade.Dynamics.FutureEquivalence
