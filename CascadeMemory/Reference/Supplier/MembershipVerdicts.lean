import Cascade.Examples.Supplied
import CascadeMemory.Reference.Supplier.DecidingMember

/-!
# Questions of membership over a family of suppliers

Each of `n` descriptions denotes its own bearer (`named n`), so only the suppliers vary.

* Read a partial record as an interval in which no known entry is excluded: yes entries are known, open ones only
  possible.  A membership known to hold is determined yes, one that is not possible is determined no, and an open one is
  underdetermined, not answered no (`semanticAnswerOver_entry`).
* What holds in every member of a family is determined, but a witness in each member is not one witness for all.  Two
  members that put different bearers in whole `3` determine that some bearer is in it, and leave open for each of the
  two whether it is (`some_not_particular`).
* When the second member calls its whole by another number, that some bearer is in whole `3` is not determined
  (`shared_number_needed`).
-/

set_option autoImplicit false

namespace Cascade.Reference.MembershipVerdicts
open Cascade.Examples.Supplied (verdictOver_of answer_tt)

/-- Description `d < n` denotes bearer `d`; nothing else is said. -/
def named (n : ℕ) : InputA := ⟨n, (List.range n).map fun d => [some d], [], [], [], []⟩

theorem possibleAnsA_named {A : Atoms} {n : ℕ} {φ : Fml} {p : Prop} [Decidable p]
    (h : ∀ W, (∀ d < n, W.ref d = some d) → (fsemA A n W [] [] φ ↔ p)) (a : Ans) :
    PossibleAnsA A (named n) ⟨.tt, φ⟩ a ↔ a = if p then .yes else .no := by
  classical
  have ans {W} (hW : ∀ d < n, W.ref d = some d) : answerOfA A (named n) ⟨.tt, φ⟩ W = if p then .yes else .no := by
    rw [answer_tt rfl]
    exact if_congr (h W hW) rfl rfl
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ans fun d hd => by simpa [named, InputA.candOf, hd] using hW.dom d
  · rintro rfl
    refine ⟨⟨fun d => if d < n then some d else none, fun _ => true, fun _ _ => true⟩, ⟨fun d => ?_, fun _ _ _ _ => rfl,
      by simp [named], by simp [named]⟩, ans fun d hd => by simp [hd]⟩
    by_cases hd : d < n <;> simp [named, InputA.candOf, hd]

open Classical in
theorem semanticAnswerOver_named {𝒜 : Set Atoms} {n : ℕ} {φ : Fml} {p : Atoms → Prop}
    (h : ∀ A W, (∀ d < n, W.ref d = some d) → (fsemA A n W [] [] φ ↔ p A)) :
    semanticAnswerOver 𝒜 (named n) ⟨.tt, φ⟩ =
      .ofPoss ⟨decide (∃ A ∈ 𝒜, p A), decide (∃ A ∈ 𝒜, ¬ p A), false⟩ := by
  refine verdictOver_of _ fun a => ?_
  rw [possibleAnsOver_iff]
  simp only [possibleAnsA_named (h _)]
  cases a <;> simp [Poss.has, eq_comm (b := ite _ _ _), ite_eq_iff]

theorem fsemA_named {A : Atoms} {n d : ℕ} (hd : d < n) (k : Key) (W : World) (hW : ∀ d < n, W.ref d = some d) :
    fsemA A n W [] [] (k.fml (.d d)) ↔ A.holds k d := by
  simp [fsemA_key, Tm.eval, hW d hd]

theorem semanticAnswerOver_entry {V : AtomInterval} (hV : V.Consistent) {n d : ℕ} (hd : d < n) (k : Key) :
    semanticAnswerOver V.family (named n) ⟨.tt, k.fml (.d d)⟩ =
      if (k, d) ∈ V.known then .determined .yes
      else if (k, d) ∈ V.possible then .underdetermined ⟨true, true, false⟩ else .determined .no := by
  classical
  rw [semanticAnswerOver_named fun A => fsemA_named hd k]
  have lo : (⟨V.wholes, V.known⟩ : AtomTable).toAtoms ∈ V.family :=
    ⟨fun e he => by simpa [AtomTable.toAtoms] using he, fun k b h => hV _ (by simpa [AtomTable.toAtoms] using h)⟩
  have up : (⟨V.wholes, V.possible⟩ : AtomTable).toAtoms ∈ V.family :=
    ⟨fun e he => by simpa [AtomTable.toAtoms] using hV e he, fun k b h => by simpa [AtomTable.toAtoms] using h⟩
  have yes : (∃ A ∈ V.family, A.holds k d) ↔ (k, d) ∈ V.possible :=
    ⟨fun ⟨A, hA, h⟩ => hA.2 k d h, fun h => ⟨_, up, by simpa [AtomTable.toAtoms] using h⟩⟩
  have no : (∃ A ∈ V.family, ¬ A.holds k d) ↔ (k, d) ∉ V.known :=
    ⟨fun ⟨A, hA, h⟩ hk => h (hA.1 _ hk), fun h => ⟨_, lo, by simpa [AtomTable.toAtoms] using h⟩⟩
  simp only [yes, no]
  have := hV (k, d)
  by_cases h1 : (k, d) ∈ V.known <;> by_cases h2 : (k, d) ∈ V.possible <;> simp_all [Verdict.ofPoss]

/-- One member puts bearer `0` in whole `3`, the other puts bearer `1` in whole `X`. -/
def pair (X : ℕ) : SupplierFamily := .listed 5 [⟨5, [(.constituent 3, 0)]⟩, ⟨5, [(.constituent X, 1)]⟩]

/-- Some described bearer is in whole `3`. -/
def someIn : Fml := .someQ .tt (.constituent 3 (.v 0))

theorem fsemA_someIn (A : Atoms) (W : World) (hW : ∀ d < 2, W.ref d = some d) :
    fsemA A 2 W [] [] someIn ↔ A.constituent 3 0 ∨ A.constituent 3 1 := by
  simp [someIn, fsemA, Tm.eval, Nat.exists_lt_succ_left, hW]

theorem some_not_particular : semanticAnswerOver (pair 3).denote (named 2) ⟨.tt, someIn⟩ = .determined .yes ∧
    ∀ d < 2, semanticAnswerOver (pair 3).denote (named 2) ⟨.tt, (Key.constituent 3).fml (.d d)⟩ =
      .underdetermined ⟨true, true, false⟩ := by
  refine ⟨?_, fun d hd => ?_⟩
  · rw [semanticAnswerOver_named fsemA_someIn]
    simp [pair, SupplierFamily.denote, AtomTable.toAtoms, Atoms.ofHolds, Verdict.ofPoss]
  · rw [semanticAnswerOver_named fun A => fsemA_named hd (.constituent 3)]
    interval_cases d <;>
      simp [pair, SupplierFamily.denote, AtomTable.toAtoms, Atoms.ofHolds, Atoms.holds, Verdict.ofPoss]

theorem shared_number_needed :
    semanticAnswerOver (pair 4).denote (named 2) ⟨.tt, someIn⟩ = .underdetermined ⟨true, true, false⟩ := by
  rw [semanticAnswerOver_named fsemA_someIn]
  simp [pair, SupplierFamily.denote, AtomTable.toAtoms, Atoms.ofHolds, Verdict.ofPoss]

end Cascade.Reference.MembershipVerdicts
