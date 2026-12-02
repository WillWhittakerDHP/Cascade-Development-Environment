import Prep.Prepare
import Mathlib.Data.List.Find

/-!
# Prep.CatalogueRevision — introducing, withdrawing, replacing and restoring supplied meanings

The operations of a catalogue of supplied meanings, each with its counterpart.  The prepared
question depends on a catalogue only through `lookup` (`prepare_congr_lookup`).  Withdrawal is the
greatest `n`-free catalogue below the original (`keeps_withdraw_iff`), so it preserves every request
prepared without `n` (`prepare_survives_withdraw`) and undoes a fresh introduction
(`withdraw_introduce_fresh`); re-introduction is a no-op (`introduce_supplied_noop`).  Replacement
keeps the replaced catalogue as the tail of its result (`replace_tail`) and is restored exactly from
the recorded replaced entry (`restore_replace`, `prepare_restore_replace`); after the `lookup`
projection the recorded entry is necessary (`replace_forgets`, `withdraw_replace_loses`).
-/

namespace Prep.Catalogue
open Cascade

section Supplies

/-- Introduce a supply (appended; the first match wins). -/
def introduce (S : Catalogue) (n : Nat) (s : Supply) : Catalogue := S ++ [(n, s)]
/-- Withdraw every supply of name `n`. -/
def withdraw (S : Catalogue) (n : Nat) : Catalogue := S.filter (fun p => p.1 != n)
/-- Replace the meaning of `n` (shadowing). -/
def replace (S : Catalogue) (n : Nat) (s : Supply) : Catalogue := (n, s) :: S
/-- Restore name `n` to a recorded entry (`none`: unsupplied; `some s`: the supply `s`). -/
def restore (S : Catalogue) (n : Nat) : Option Supply → Catalogue
  | none => withdraw S n
  | some s => (n, s) :: withdraw S n

theorem lookup_withdraw (S : Catalogue) (n m : Nat) :
    lookup (withdraw S n) m = if m = n then none else lookup S m := by
  unfold lookup withdraw
  rw [List.find?_filter]
  split
  · subst_vars
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro a _; simp
  · rename_i hm
    congr 1
    apply List.find?_congr
    intro a _
    by_cases h : a.1 = m
    · simp [h, hm]
    · simp [h]

theorem lookup_replace (S : Catalogue) (n : Nat) (s : Supply) (m : Nat) :
    lookup (replace S n s) m = if m = n then some s else lookup S m := by
  unfold lookup replace
  by_cases hm : m = n
  · subst hm; simp
  · simp [Ne.symm hm, hm]

/-- Withdrawal keeps every other supply: the withdrawn catalogue is below the original. -/
theorem keeps_withdraw (S : Catalogue) (n : Nat) : Keeps (withdraw S n) S := by
  intro m s h
  rw [lookup_withdraw] at h
  split at h
  · cases h
  · exact h

/-- **Order characterisation of withdrawal**: `withdraw S n` is the greatest catalogue (in the
`Keeps` order) below `S` that leaves `n` unsupplied — the right adjoint of the inclusion of
`n`-free catalogues. -/
theorem keeps_withdraw_iff (g S : Catalogue) (n : Nat) :
    Keeps g (withdraw S n) ↔ Keeps g S ∧ lookup g n = none := by
  constructor
  · intro h
    refine ⟨fun m s hm => keeps_withdraw S n m s (h m s hm), ?_⟩
    cases hg : lookup g n with
    | none => rfl
    | some s =>
      have := h n s hg
      rw [lookup_withdraw] at this
      simp at this
  · rintro ⟨hk, hn⟩ m s hm
    rw [lookup_withdraw]
    split
    · subst_vars; rw [hn] at hm; cases hm
    · exact hk m s hm

/-- **Survival after withdrawal**: a request prepared by some `n`-free sub-catalogue of `S` is
prepared to the same question after withdrawing `n` from `S`. -/
theorem prepare_survives_withdraw {g S : Catalogue} {n : Nat} (hk : Keeps g S) (hn : lookup g n = none)
    {I : Input} {r : Request} {q : Question} (h : prepare g I r = .ready q) :
    prepare (withdraw S n) I r = .ready q :=
  prepare_mono ((keeps_withdraw_iff g S n).mpr ⟨hk, hn⟩) h

/-- The prepared question depends on a catalogue only through its lookup function. -/
theorem prepare_congr_lookup {S S' : Catalogue} (h : lookup S = lookup S') (I : Input) (r : Request) :
    prepare S I r = prepare S' I r := by
  have hs : slotNeed S I = slotNeed S' I := by
    funext n args; simp only [slotNeed, h]
  have hr : ∀ φ, rNeeds S I φ = rNeeds S' I φ := by
    intro φ; induction φ <;> simp [rNeeds, *]
  have hc : cOf S I = cOf S' I := by
    funext n args; simp only [cOf, h]
  unfold prepare allNeeds elabQ
  rw [hr, hr, hc]

/-- **Withdrawal is anti-monotone**: whatever the withdrawn catalogue prepares, the original
prepares to the same question (it may prepare more). -/
theorem prepare_withdraw_mono {S : Catalogue} {n : Nat} {I : Input} {r : Request} {q : Question}
    (h : prepare (withdraw S n) I r = .ready q) : prepare S I r = .ready q :=
  prepare_mono (keeps_withdraw S n) h

/-- After withdrawal, a slot occurrence of `n` reports missing meaning. -/
theorem slotNeed_withdraw (S : Catalogue) (I : Input) (n : Nat) (args : List Tm) :
    slotNeed (withdraw S n) I n args = [.meaning n args.length] := by
  simp [slotNeed, lookup_withdraw]

/-- **Withdrawal restores a fresh introduction** (lookup level). -/
theorem withdraw_introduce_fresh (S : Catalogue) (n : Nat) (s : Supply) (hf : lookup S n = none) :
    lookup (withdraw (introduce S n s) n) = lookup S := by
  funext m
  rw [lookup_withdraw]
  split
  · subst_vars; exact hf.symm
  · rename_i hm
    unfold lookup introduce
    rw [List.find?_append]
    cases hS : S.find? (fun p => p.1 == m) with
    | some p => simp
    | none => simp [Ne.symm hm]

/-- Re-introducing an already supplied name is a no-op (first match wins; `Prep.lookup_resupply`),
so introduction is **not** a replacement mechanism. -/
theorem introduce_supplied_noop (S : Catalogue) (n : Nat) (s s' : Supply) (h : lookup S n = some s') :
    lookup (introduce S n s) = lookup S := funext (lookup_resupply S n s s' h)

/-- **Exact restoration of a replacement from the recorded replaced entry.** -/
theorem restore_replace (S : Catalogue) (n : Nat) (s : Supply) :
    lookup (restore (replace S n s) n (lookup S n)) = lookup S := by
  funext m
  cases ho : lookup S n with
  | none =>
    simp only [restore, lookup_withdraw, lookup_replace]
    split
    · subst_vars; exact ho.symm
    · rfl
  | some s0 =>
    simp only [restore]
    rw [show lookup ((n, s0) :: withdraw (replace S n s) n) m =
        lookup (replace (withdraw (replace S n s) n) n s0) m from rfl, lookup_replace,
      lookup_withdraw, lookup_replace]
    split
    · subst_vars; exact ho.symm
    · rfl

theorem prepare_restore_replace (S : Catalogue) (n : Nat) (s : Supply) (I : Input) (r : Request) :
    prepare (restore (replace S n s) n (lookup S n)) I r = prepare S I r :=
  prepare_congr_lookup (restore_replace S n s) I r

/-- **The recorded entry is necessary.**  Two catalogues that differ at `n` have identical lookup
functions after replacing `n`; no function of the replaced catalogue's meaning restores both. -/
theorem replace_forgets (n : Nat) (s s0 : Supply) :
    lookup (replace [] n s) = lookup (replace [(n, s0)] n s) ∧
      lookup ([] : Catalogue) n ≠ lookup [(n, s0)] n := by
  refine ⟨funext fun m => ?_, by simp [lookup]⟩
  rw [lookup_replace, lookup_replace]
  split
  · rfl
  · rename_i hm; simp [lookup, Ne.symm hm]

/-- Name-keyed withdrawal after a replacement does not restore the replaced supply either. -/
theorem withdraw_replace_loses (n : Nat) (s s0 : Supply) :
    lookup (withdraw (replace [(n, s0)] n s) n) n = none ∧ lookup [(n, s0)] n = some s0 := by
  refine ⟨by rw [lookup_withdraw]; simp, by simp [lookup]⟩

end Supplies


theorem replace_tail (S : Prep.Catalogue) (n : Nat) (s : Prep.Supply) :
    (replace S n s).tail = S := rfl

end Prep.Catalogue
