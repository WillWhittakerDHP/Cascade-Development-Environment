import Mathlib.Order.SetNotation
import Cascade.Support
import Research.Memory.Corpus.Withdrawal.Exclusion
import Research.Memory.Corpus.Withdrawal.Infinite

/-!
# Withdrawal · keeping the ability to answer

A demand is given by a relation `R m a`: in situation `m` the response `a` is acceptable.  More than one
response may be acceptable (a mention-some demand).  A premise set **warrants** `a` when every situation it
admits accepts `a`, and **resolves** the demand when it warrants some response.

Warranting a fixed response is an exclusion, so `Exclusion` applies to it.  The resolving sets are the
union of the warranting families: upward closed, so `Core` applies to them too.  What differs is the
ground: a minimal resolving set does not say which response it warrants.
-/

namespace Corpus.Withdrawal
open Cascade.Support Cascade.Answer

section General
variable {M A P : Type} (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)

/-- `S` **warrants** the response `a`: every situation `S` admits accepts `a`. -/
def Warrants (a : A) (S : Set P) : Prop := ∀ m ∈ fam base prem S, R m a

/-- The premise sets that warrant `a`. -/
def Warranting (a : A) : Set (Set P) := {S | Warrants R base prem a S}

/-- The premise sets that **resolve** the demand: they warrant some response. -/
def Resolving : Set (Set P) := {S | ∃ a, Warrants R base prem a S}

variable {R base prem}

/-- **Warranting a response is an exclusion**: of the answer *no* to "is `a` acceptable here?". -/
theorem warrants_iff_excludes (a : A) (S : Set P) :
    Warrants R base prem a S ↔ Excludes base prem (fun m => R m a) {False} S := by
  constructor
  · intro h m hm hX; exact (Set.mem_singleton_iff.1 hX).mp (h m hm)
  · intro h m hm; by_contra hn; exact h m hm (Set.mem_singleton_iff.2 (eq_false hn))

theorem warranting_eq_excluding (a : A) :
    Warranting R base prem a = Excluding base prem (fun m => R m a) {False} :=
  Set.ext fun S => warrants_iff_excludes a S

theorem resolving_eq_iUnion : Resolving R base prem = ⋃ a, Warranting R base prem a := by
  ext S; simp [Resolving, Warranting]

theorem isUpperSet_warranting (a : A) : IsUpperSet (Warranting R base prem a) :=
  fun _ _ h hS m hm => hS m (fam_anti h hm)

theorem isUpperSet_resolving : IsUpperSet (Resolving R base prem) :=
  fun _ _ h ⟨a, ha⟩ => ⟨a, isUpperSet_warranting a h ha⟩

/-! ## The two criteria -/

/-- **Survival of a particular response.** -/
theorem response_survives_iff {C : Set P} (a : A) (hc : MinComplete (Warranting R base prem a) C)
    (Y : Set P) :
    Warrants R base prem a (C \ Y) ↔ ∃ S ∈ Grounds (Warranting R base prem a) C, Disjoint S Y :=
  survives_iff (isUpperSet_warranting a) hc Y

/-- **Survival of resolution.**  On a catalogue complete for the resolving sets, the demand stays resolved
after withdrawing `Y` exactly when some minimal resolving set avoids `Y`. -/
theorem resolution_survives_iff {C : Set P} (hc : MinComplete (Resolving R base prem) C) (Y : Set P) :
    C \ Y ∈ Resolving R base prem ↔ ∃ S ∈ Grounds (Resolving R base prem) C, Disjoint S Y :=
  survives_iff isUpperSet_resolving hc Y

theorem resolution_survives_iff_finite {C : Set P} (hC : C.Finite) (Y : Set P) :
    C \ Y ∈ Resolving R base prem ↔ ∃ S ∈ Grounds (Resolving R base prem) C, Disjoint S Y :=
  resolution_survives_iff (minComplete_of_finite _ hC) Y

/-! ## How the two levels are related -/

/-- A response that survives keeps the demand resolved. -/
theorem resolving_of_warrants {a : A} {S : Set P} (h : Warrants R base prem a S) :
    S ∈ Resolving R base prem := ⟨a, h⟩

/-- **Resolution survives exactly when some response does.** -/
theorem resolution_survives_iff_exists_response (C Y : Set P) :
    C \ Y ∈ Resolving R base prem ↔ ∃ a, Warrants R base prem a (C \ Y) := Iff.rfl

/-- **A minimal resolving set is a ground of some response.**  The converse fails (`LabelLoss.ground_b`). -/
theorem ground_resolving_ground_response {C S : Set P} (hS : S ∈ Grounds (Resolving R base prem) C) :
    ∃ a, S ∈ Grounds (Warranting R base prem a) C := by
  obtain ⟨hSC, ⟨a, ha⟩, hmin⟩ := hS
  exact ⟨a, hSC, ha, fun T hT hTa => hmin T hT ⟨a, hTa⟩⟩

/-- **For an exact question over a consistent catalogue the two levels agree.**  If `C` admits a
situation and determines `a`, then what is left resolves "what is `q`?" exactly when it still
determines `a`. -/
theorem exact_resolution_iff {q : M → A} {C : Set P} {a : A}
    (hd : Field.Determined (fam base prem C) q a) (Y : Set P) :
    C \ Y ∈ Resolving (fun m b => q m = b) base prem ↔ Field.Determined (fam base prem (C \ Y)) q a := by
  have hne : (fam base prem (C \ Y)).Nonempty := hd.1.mono (fam_anti Set.sdiff_subset)
  constructor
  · rintro ⟨b, hb⟩
    have hb' : Field.Determined (fam base prem (C \ Y)) q b := ⟨hne, hb⟩
    rw [← determined_sub_eq Set.sdiff_subset hd hb']; exact hb'
  · intro h; exact ⟨a, h.2⟩

/-! ## Every indexed family of upward-closed families is a demand -/

section Realize
variable (U : A → Set (Set P))

/-- Situations: a response together with a premise set outside that response's family. -/
def rBase : Set (A × Set P) := {x | x.2 ∉ U x.1}
/-- Premise `p` holds in a situation when it belongs to the situation's premise set. -/
def rPrem : P → A × Set P → Prop := fun p x => p ∈ x.2
/-- Response `a` is acceptable in every situation not tagged `a`. -/
def rR : A × Set P → A → Prop := fun x a => x.1 ≠ a

/-- **Realization.**  For upward-closed `U a`, the sets warranting `a` in the realized demand are `U a`.
So `Core` is exactly as general as the theory of exclusions and of demands. -/
theorem realize_warranting (hU : ∀ a, IsUpperSet (U a)) (a : A) :
    Warranting (rR (A := A) (P := P)) (rBase U) rPrem a = U a := by
  ext S
  constructor
  · intro h
    by_contra hS
    exact h (a, S) ⟨hS, fun p hp => hp⟩ rfl
  · intro hS x hx hxa
    exact hx.1 (hxa ▸ hU a (fun p hp => hx.2 p hp) hS)

theorem realize_resolving (hU : ∀ a, IsUpperSet (U a)) :
    Resolving (rR (A := A) (P := P)) (rBase U) rPrem = ⋃ a, U a := by
  rw [resolving_eq_iUnion]; exact Set.iUnion_congr (realize_warranting U hU)

end Realize

end General

/-- **Infinite catalogues: every response complete, resolution not.**  A demand over the catalogue `ℕ`
in which each response has a ground below every warranting set, while the resolving sets have no
minimal member. -/
theorem responses_complete_resolution_not :
    (∀ n, MinComplete (Warranting (rR (A := ℕ) (P := ℕ)) (rBase tails) rPrem n) Set.univ) ∧
      ¬ MinComplete (Resolving (rR (A := ℕ) (P := ℕ)) (rBase tails) rPrem) Set.univ := by
  rw [realize_resolving tails isUpperSet_tails]
  refine ⟨fun n => ?_, parts_complete_union_not.2⟩
  rw [realize_warranting tails isUpperSet_tails]; exact parts_complete_union_not.1 n

/-- **Infinite catalogues: resolution complete, a response not.** -/
theorem resolution_complete_response_not :
    MinComplete (Resolving (rR (A := Bool) (P := ℕ)) (rBase nonemptyOrInf) rPrem) Set.univ ∧
      ¬ MinComplete (Warranting (rR (A := Bool) (P := ℕ)) (rBase nonemptyOrInf) rPrem false) Set.univ := by
  have hU : ∀ b, IsUpperSet (nonemptyOrInf b) := by
    intro b; cases b
    · exact isUpperSet_infSets
    · exact fun _ _ h hS => Set.Nonempty.mono h hS
  rw [realize_resolving nonemptyOrInf hU, realize_warranting nonemptyOrInf hU]
  exact union_complete_part_not

/-! ## Label loss: resolution survives, the response given does not -/

namespace LabelLoss

inductive Prem | p | q
  deriving DecidableEq
inductive Resp | a | b
  deriving DecidableEq

/-- A situation records whether `p` holds and whether `q` holds. -/
def prem : Prem → Bool × Bool → Prop
  | .p, m => m.1 = true
  | .q, m => m.2 = true

/-- `a` is acceptable where `p` holds; `b` where both hold. -/
def R : Bool × Bool → Resp → Prop
  | m, .a => m.1 = true
  | m, .b => m.1 = true ∧ m.2 = true

/-- The same demand with the two labels exchanged. -/
def R' : Bool × Bool → Resp → Prop
  | m, .a => m.1 = true ∧ m.2 = true
  | m, .b => m.1 = true

theorem warrants_a (S : Set Prem) : Warrants R Set.univ prem .a S ↔ Prem.p ∈ S := by
  constructor
  · intro h
    by_contra hp
    have := h (false, true) ⟨trivial, fun r hr => by cases r <;> first | exact absurd hr hp | rfl⟩
    exact Bool.false_ne_true this
  · intro hp m hm; exact hm.2 .p hp

theorem warrants_b (S : Set Prem) : Warrants R Set.univ prem .b S ↔ Prem.p ∈ S ∧ Prem.q ∈ S := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hp
      have := h (false, true) ⟨trivial, fun r hr => by cases r <;> first | exact absurd hr hp | rfl⟩
      exact Bool.false_ne_true this.1
    · by_contra hq
      have := h (true, false) ⟨trivial, fun r hr => by cases r <;> first | exact absurd hr hq | rfl⟩
      exact Bool.false_ne_true this.2
  · intro hpq m hm; exact ⟨hm.2 .p hpq.1, hm.2 .q hpq.2⟩

theorem warrants'_a (S : Set Prem) : Warrants R' Set.univ prem .a S ↔ Warrants R Set.univ prem .b S := Iff.rfl
theorem warrants'_b (S : Set Prem) : Warrants R' Set.univ prem .b S ↔ Warrants R Set.univ prem .a S := Iff.rfl

theorem resolving_iff (S : Set Prem) : S ∈ Resolving R Set.univ prem ↔ Prem.p ∈ S := by
  constructor
  · rintro ⟨x, hx⟩
    cases x
    · exact (warrants_a S).1 hx
    · exact ((warrants_b S).1 hx).1
  · intro hp; exact ⟨.a, (warrants_a S).2 hp⟩

/-- The two labellings have the same resolving sets. -/
theorem resolving_eq : Resolving R' Set.univ prem = Resolving R Set.univ prem := by
  ext S
  constructor
  · rintro ⟨x, hx⟩; cases x
    · exact ⟨.b, hx⟩
    · exact ⟨.a, hx⟩
  · rintro ⟨x, hx⟩; cases x
    · exact ⟨.b, hx⟩
    · exact ⟨.a, hx⟩

/-- `{p, q}` is a ground of the response `b` and is not a minimal resolving set. -/
theorem ground_b :
    (Set.univ : Set Prem) ∈ Grounds (Warranting R Set.univ prem .b) Set.univ ∧
      (Set.univ : Set Prem) ∉ Grounds (Resolving R Set.univ prem) Set.univ := by
  refine ⟨⟨subset_rfl, (warrants_b _).2 ⟨trivial, trivial⟩, fun T hT hTb => ?_⟩, fun h => ?_⟩
  · obtain ⟨hp, hq⟩ := (warrants_b T).1 hTb
    exact hT.2 fun r _ => by cases r <;> assumption
  · refine h.2.2 {Prem.p} ⟨Set.subset_univ _, fun hsub => ?_⟩ ((resolving_iff _).2 rfl)
    have : Prem.q ∈ ({Prem.p} : Set Prem) := hsub trivial
    exact absurd (Set.mem_singleton_iff.1 this) (by decide)

/-- Withdrawing `q` from `{p, q}` leaves the minimal resolving sets of `R` unchanged. -/
theorem grounds_resolving_withdraw_q :
    Grounds (Resolving R Set.univ prem) (Set.univ \ {Prem.q}) =
      Grounds (Resolving R Set.univ prem) Set.univ := by
  rw [grounds_sdiff]
  ext S
  refine ⟨fun h => h.1, fun h => ⟨h, Set.disjoint_singleton_right.2 fun hq => ?_⟩⟩
  exact h.2.2 (S \ {Prem.q}) (Set.sdiff_singleton_ssubset.2 hq)
    ((resolving_iff _).2 ⟨(resolving_iff S).1 h.2.1, by decide⟩)

/-- **Label loss.**  Withdraw `q` from `{p, q}`.  Before the withdrawal `b` is warranted; after it the
demand is still resolved, `b` is no longer warranted and `a` is.  Under the exchanged labelling the
resolving sets are the same sets, and after the withdrawal it is `a` that is not warranted.  (That the
minimal resolving sets are unchanged is `grounds_resolving_withdraw_q`.) -/
theorem label_loss :
    Warrants R Set.univ prem .b Set.univ ∧
      (Set.univ \ {Prem.q} : Set Prem) ∈ Resolving R Set.univ prem ∧
      ¬ Warrants R Set.univ prem .b (Set.univ \ {Prem.q}) ∧
      Warrants R Set.univ prem .a (Set.univ \ {Prem.q}) ∧
      Resolving R' Set.univ prem = Resolving R Set.univ prem ∧
      ¬ Warrants R' Set.univ prem .a (Set.univ \ {Prem.q}) := by
  have hq : Prem.q ∉ (Set.univ \ {Prem.q} : Set Prem) := fun h => h.2 rfl
  have hp : Prem.p ∈ (Set.univ \ {Prem.q} : Set Prem) := ⟨trivial, by decide⟩
  exact ⟨(warrants_b _).2 ⟨trivial, trivial⟩, (resolving_iff _).2 hp,
    fun h => hq ((warrants_b _).1 h).2, (warrants_a _).2 hp, resolving_eq,
    fun h => hq ((warrants_b _).1 h).2⟩

end LabelLoss

end Corpus.Withdrawal
