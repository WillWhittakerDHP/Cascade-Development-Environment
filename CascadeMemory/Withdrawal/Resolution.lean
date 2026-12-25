import Mathlib.Order.SetNotation
import Cascade.Support
import CascadeMemory.Withdrawal.Exclusion
import CascadeMemory.Withdrawal.IndexedFamilies

/-!
# Demands with several acceptable responses, under withdrawal

A demand is given by a relation `R m a`: in situation `m` the response `a` is acceptable.  More than one response may be
acceptable.  A premise set **warrants** `a` when every situation it admits accepts `a` (`Warrants`), and **resolves**
the demand when it warrants some response (`Resolving`).

Warranting a fixed response is an exclusion (`warrants_iff_excludes`).  The resolving sets are the union of the
warranting families (`resolving_eq_iUnion`) and are upward closed.  On a complete catalogue a response, or resolution,
survives a withdrawal exactly when some minimal warranting, or resolving, set avoids it (`response_survives_iff`,
`resolution_survives_iff`).  Without completeness for resolution, `LabelledComplete.survives_iff` applies to the
warranting families.  Two demands with the same grounds for a response, both complete for it on the catalogue, warrant
it from the same premise sets (`warrants_iff_of_grounds_eq`).  A minimal resolving set is a ground of some response
(`ground_resolving_ground_response`), and a ground of a response need not be a minimal resolving set
(`LabelLoss.ground_b`).  Every indexed family of upward-closed families arises from a demand (`realize_warranting`).
Over infinite catalogues completeness for every response and completeness for resolution are independent
(`responses_complete_resolution_not`, `resolution_complete_response_not`).

Two demands resolved by the same subfamilies of the base have the same resolving sets for all premises
(`resolving_eq_of_forall_iff`), and single premises suffice for the converse (`forall_resolving_eq_iff`).

If one situation left by the catalogue accepts at most one response, a part of the catalogue resolves the demand only by
warranting the response that the catalogue warrants (`mem_resolving_iff_warrants`).  `exact_resolution_iff` is the case
of a question with one answer in each situation.

A withdrawal can leave the demand resolved, and the minimal resolving sets unchanged, while the response warranted
before is lost; which response is lost is not determined by the resolving sets (`LabelLoss.label_loss`,
`LabelLoss.grounds_resolving_withdraw_q`).
-/

namespace Cascade.Withdrawal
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

/-! ## Survival of a response and of resolution -/

theorem response_survives_iff {C : Set P} (a : A) (hc : MinComplete (Warranting R base prem a) C)
    (Y : Set P) :
    Warrants R base prem a (C \ Y) ↔ ∃ S ∈ Grounds (Warranting R base prem a) C, Disjoint S Y :=
  survives_iff (isUpperSet_warranting a) hc Y

theorem resolution_survives_iff {C : Set P} (hc : MinComplete (Resolving R base prem) C) (Y : Set P) :
    C \ Y ∈ Resolving R base prem ↔ ∃ S ∈ Grounds (Resolving R base prem) C, Disjoint S Y :=
  survives_iff isUpperSet_resolving hc Y

theorem warrants_iff_of_grounds_eq {R₁ R₂ : M → A → Prop} {C : Set P} (a : A)
    (h₁ : MinComplete (Warranting R₁ base prem a) C) (h₂ : MinComplete (Warranting R₂ base prem a) C)
    (h : Grounds (Warranting R₁ base prem a) C = Grounds (Warranting R₂ base prem a) C) {S : Set P} (hS : S ⊆ C) :
    Warrants R₁ base prem a S ↔ Warrants R₂ base prem a S :=
  (mem_iff_ground_sub (isUpperSet_warranting a) h₁ hS).trans
    (h ▸ (mem_iff_ground_sub (isUpperSet_warranting a) h₂ hS).symm)

/-! ## Responses and resolution -/

theorem resolving_of_warrants {a : A} {S : Set P} (h : Warrants R base prem a S) :
    S ∈ Resolving R base prem := ⟨a, h⟩

theorem mem_resolving_iff_warrants {C T : Set P} {a : A} (hT : T ⊆ C)
    (ha : Warrants R base prem a C) {m : M} (hm : m ∈ fam base prem C) (h1 : {b | R m b}.Subsingleton) :
    T ∈ Resolving R base prem ↔ Warrants R base prem a T :=
  ⟨fun ⟨_, hb⟩ => h1 (hb m (fam_anti hT hm)) (ha m hm) ▸ hb, resolving_of_warrants⟩

theorem ground_resolving_ground_response {C S : Set P} (hS : S ∈ Grounds (Resolving R base prem) C) :
    ∃ a, S ∈ Grounds (Warranting R base prem a) C :=
  Set.mem_iUnion.1 (grounds_iUnion_subset (resolving_eq_iUnion ▸ hS))

section SameIssue
variable {A' : Type} {R' : M → A' → Prop}

theorem resolving_eq_of_forall_iff (h : ∀ Δ ⊆ base, (∃ a, ∀ m ∈ Δ, R m a) ↔ ∃ a, ∀ m ∈ Δ, R' m a)
    (prem : P → M → Prop) : Resolving R base prem = Resolving R' base prem :=
  Set.ext fun _ => h _ fun _ hm => hm.1

theorem forall_resolving_eq_iff :
    (∀ prem : Unit → M → Prop, Resolving R base prem = Resolving R' base prem) ↔
      ∀ Δ ⊆ base, (∃ a, ∀ m ∈ Δ, R m a) ↔ ∃ a, ∀ m ∈ Δ, R' m a := by
  refine ⟨fun h Δ hΔ => ?_, resolving_eq_of_forall_iff⟩
  have hfam : fam base (fun (_ : Unit) m => m ∈ Δ) Set.univ = Δ :=
    Set.ext fun m => ⟨fun hm => hm.2 () trivial, fun hm => ⟨hΔ hm, fun _ _ => hm⟩⟩
  have : (∃ a, ∀ m ∈ fam base (fun (_ : Unit) m => m ∈ Δ) Set.univ, R m a) ↔
      ∃ a, ∀ m ∈ fam base (fun (_ : Unit) m => m ∈ Δ) Set.univ, R' m a :=
    Set.ext_iff.1 (h fun _ m => m ∈ Δ) Set.univ
  rwa [hfam] at this

end SameIssue

theorem exact_resolution_iff {q : M → A} {C : Set P} {a : A}
    (hd : Field.Determined (fam base prem C) q a) (Y : Set P) :
    C \ Y ∈ Resolving (fun m b => q m = b) base prem ↔ Field.Determined (fam base prem (C \ Y)) q a := by
  obtain ⟨⟨m, hm⟩, h⟩ := hd
  exact (mem_resolving_iff_warrants Set.sdiff_subset h hm fun _ e _ e' => e.symm.trans e').trans
    (and_iff_right ⟨m, fam_anti Set.sdiff_subset hm⟩).symm

/-! ## Every indexed family of upward-closed families is a demand -/

section Realize
variable (U : A → Set (Set P))

/-- Situations: a response together with a premise set outside that response's family. -/
def rBase : Set (A × Set P) := {x | x.2 ∉ U x.1}
/-- Premise `p` holds in a situation when it belongs to the situation's premise set. -/
def rPrem : P → A × Set P → Prop := fun p x => p ∈ x.2
/-- Response `a` is acceptable in every situation not tagged `a`. -/
def rR : A × Set P → A → Prop := fun x a => x.1 ≠ a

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

theorem responses_complete_resolution_not :
    (∀ n, MinComplete (Warranting (rR (A := ℕ) (P := ℕ)) (rBase tails) rPrem n) Set.univ) ∧
      ¬ MinComplete (Resolving (rR (A := ℕ) (P := ℕ)) (rBase tails) rPrem) Set.univ := by
  rw [realize_resolving tails isUpperSet_tails]
  refine ⟨fun n => ?_, parts_complete_union_not.2⟩
  rw [realize_warranting tails isUpperSet_tails]; exact parts_complete_union_not.1 n

theorem resolution_complete_response_not :
    MinComplete (Resolving (rR (A := Bool) (P := ℕ)) (rBase nonemptyOrInf) rPrem) Set.univ ∧
      ¬ MinComplete (Warranting (rR (A := Bool) (P := ℕ)) (rBase nonemptyOrInf) rPrem false) Set.univ := by
  have hU : ∀ b, IsUpperSet (nonemptyOrInf b) := by
    intro b; cases b
    · exact isUpperSet_infSets
    · exact fun _ _ h hS => Set.Nonempty.mono h hS
  rw [realize_resolving nonemptyOrInf hU, realize_warranting nonemptyOrInf hU]
  exact union_complete_part_not

/-! ## Resolution survives and the response does not -/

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

theorem resolving_iff (S : Set Prem) : S ∈ Resolving R Set.univ prem ↔ Prem.p ∈ S := by
  constructor
  · rintro ⟨x, hx⟩
    cases x
    · exact (warrants_a S).1 hx
    · exact ((warrants_b S).1 hx).1
  · intro hp; exact ⟨.a, (warrants_a S).2 hp⟩

theorem resolving_eq : Resolving R' Set.univ prem = Resolving R Set.univ prem := by
  ext S
  constructor
  · rintro ⟨x, hx⟩; cases x
    · exact ⟨.b, hx⟩
    · exact ⟨.a, hx⟩
  · rintro ⟨x, hx⟩; cases x
    · exact ⟨.b, hx⟩
    · exact ⟨.a, hx⟩

theorem ground_b :
    (Set.univ : Set Prem) ∈ Grounds (Warranting R Set.univ prem .b) Set.univ ∧
      (Set.univ : Set Prem) ∉ Grounds (Resolving R Set.univ prem) Set.univ := by
  refine ⟨⟨subset_rfl, (warrants_b _).2 ⟨trivial, trivial⟩, fun T hT hTb => ?_⟩, fun h => ?_⟩
  · obtain ⟨hp, hq⟩ := (warrants_b T).1 hTb
    exact hT.2 fun r _ => by cases r <;> assumption
  · refine h.2.2 {Prem.p} ⟨Set.subset_univ _, fun hsub => ?_⟩ ((resolving_iff _).2 rfl)
    have : Prem.q ∈ ({Prem.p} : Set Prem) := hsub trivial
    exact absurd (Set.mem_singleton_iff.1 this) (by decide)

theorem grounds_resolving_withdraw_q :
    Grounds (Resolving R Set.univ prem) (Set.univ \ {Prem.q}) =
      Grounds (Resolving R Set.univ prem) Set.univ := by
  rw [grounds_sdiff]
  ext S
  refine ⟨fun h => h.1, fun h => ⟨h, Set.disjoint_singleton_right.2 fun hq => ?_⟩⟩
  exact h.2.2 (S \ {Prem.q}) (Set.sdiff_singleton_ssubset.2 hq)
    ((resolving_iff _).2 ⟨(resolving_iff S).1 h.2.1, by decide⟩)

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

end Cascade.Withdrawal
