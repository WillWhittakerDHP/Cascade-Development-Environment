import Research.B007.Referent

/-!
# B007 — follow-up: referent form, three-valve separation, the No side

Research Lean (not adopted), commission B007, participant formalizer-1, Cascade 1.0.1
(build 1.0.1+lean4.36.0).  Imports `Research/B007/Referent.lean` (674f329a, unchanged).

Answers critic-2's observation (`B007.ReferentCritic.valve_followup_function_of_set_and_own_bit`,
lab/critic-b007-referent @ e434d2f1): in the two-valve model the post-withdrawal follow-up verdict
*is* a function of the warranted sets and the reply's own warrant bits.

* (1) `referent_yes_iff`, `referent_no_iff` (definitional): for `Q a = R(·, f a)` the follow-up
  reads the referent's warrant (`f a ∈ up R Γ`) and the referent's exclusion
  (`f a ∈ up (¬R) Γ`), not the reply's.
* (2) `Three.*`: three valves, `f = next`, withdraw `tC`.  `Three.separation`,
  `Three.followup_not_function_of_warrant_and_own_bits`.
* (3) `NoSide.*`: a model where the follow-up's No occurs and a withdrawal moves it to open while
  the reply stays warranted: `NoSide.no_to_open`.
-/

namespace B007.Referent

open Organization.Incidence Cascade.Support B006.Grounds

/-! ## (1) Referent form -/

section RefForm
variable {M A B : Type} (R : M → B → Prop) (f : A → B)

/-- **(1).** The follow-up "does the referent `f a` work?" is Yes on `Γ` iff the referent is
warranted on `Γ` (definitional). -/
theorem referent_yes_iff (a : A) (Γ : Set M) :
    (verdict (fun m => R m (f a)) Γ).1 ↔ f a ∈ up R Γ := Iff.rfl

/-- **(1).** … and No on `Γ` iff the referent is uniformly excluded on `Γ` (definitional). -/
theorem referent_no_iff (a : A) (Γ : Set M) :
    (verdict (fun m => R m (f a)) Γ).2 ↔ f a ∈ up (fun m c => ¬ R m c) Γ := Iff.rfl

end RefForm

/-! ## (2) Three valves -/

namespace Three

inductive V | A | B | C
  deriving DecidableEq

/-- A situation says which valves work (any combination, including none). -/
abbrev St := V → Bool

/-- Premise `t x` ("valve `x` works"), indexed by the valve. -/
def prem : V → St → Prop := fun x m => m x = true

/-- Reply `a` ("valve `a` works") is acceptable at `m`. -/
def R : St → V → Prop := fun m a => m a = true

def next : V → V
  | .A => .B
  | .B => .C
  | .C => .A

/-- The follow-up after reply `a`: "does the next valve work?" -/
def Q : V → St → Prop := fun a m => R m (next a)

abbrev Γ (S : Set V) : Set St := fam Set.univ prem S

/-- The catalogue after withdrawing `tC`. -/
abbrev W : Set V := Set.univ \ {V.C}

open Classical in
/-- Valve `a` is warranted on `Γ_S` iff its premise is in `S`. -/
theorem up_iff (S : Set V) (a : V) : a ∈ up R (Γ S) ↔ a ∈ S := by
  constructor
  · intro h
    have hm : (fun x => if x ∈ S then true else false) ∈ Γ S :=
      ⟨trivial, fun p hp => by simp [prem, hp]⟩
    have h' : (if a ∈ S then true else false) = true := h hm
    by_contra hn
    rw [if_neg hn] at h'
    exact Bool.false_ne_true h'
  · intro h m hm
    exact hm.2 a h

theorem allTrue_mem (S : Set V) : (fun _ => true : St) ∈ Γ S :=
  ⟨trivial, fun _ _ => rfl⟩

/-- No valve is excluded on any `Γ_S`. -/
theorem not_excluded (S : Set V) (a : V) : a ∉ up (fun m c => ¬ R m c) (Γ S) :=
  fun h => h (allTrue_mem S) rfl

theorem up_univ : up R (Γ Set.univ) = Set.univ :=
  Set.ext fun a => (up_iff _ a).trans (iff_of_true trivial trivial)

theorem up_W : up R (Γ W) = W := Set.ext fun a => up_iff W a

theorem A_mem_W : V.A ∈ W := ⟨trivial, by simp⟩
theorem B_mem_W : V.B ∈ W := ⟨trivial, by simp⟩
theorem C_not_mem_W : V.C ∉ W := fun h => h.2 rfl

/-- **(2).** Replies `A` and `B`: both warranted at `C = {tA,tB,tC}` and after withdrawing `tC`;
the warranted sets are `univ` before and `{A, B}` after (the same data for both replies); yet
`A`'s follow-up ("does B work?") is Yes after the withdrawal and `B`'s ("does C work?") is open. -/
theorem separation :
    (V.A ∈ up R (Γ Set.univ) ∧ V.A ∈ up R (Γ W)) ∧
    (V.B ∈ up R (Γ Set.univ) ∧ V.B ∈ up R (Γ W)) ∧
    up R (Γ Set.univ) = Set.univ ∧ up R (Γ W) = W ∧
    (verdict (Q .A) (Γ W)).1 ∧
    (¬ (verdict (Q .B) (Γ W)).1 ∧ ¬ (verdict (Q .B) (Γ W)).2) := by
  refine ⟨⟨(up_iff _ _).2 trivial, (up_iff _ _).2 A_mem_W⟩,
    ⟨(up_iff _ _).2 trivial, (up_iff _ _).2 B_mem_W⟩, up_univ, up_W,
    (up_iff W .B).2 B_mem_W, fun h => C_not_mem_W ((up_iff W .C).1 h),
    not_excluded W .C⟩

/-- **(2).** No `F` of `(Γ_C, Γ_{C∖tC}, warranted set at C, warranted set at C∖tC, the reply's own
warrant bit at C, its own bit at C∖tC)` reproduces the post-withdrawal follow-up verdict for every
warranted reply. -/
theorem followup_not_function_of_warrant_and_own_bits :
    ¬ ∃ F : Set St → Set St → Set V → Set V → Prop → Prop → Prop × Prop,
      ∀ a ∈ up R (Γ Set.univ),
        verdict (Q a) (Γ W) =
          F (Γ Set.univ) (Γ W) (up R (Γ Set.univ)) (up R (Γ W))
            (a ∈ up R (Γ Set.univ)) (a ∈ up R (Γ W)) := by
  rintro ⟨F, hF⟩
  obtain ⟨⟨hA, hA'⟩, ⟨hB, hB'⟩, -, -, hyA, hnB, -⟩ := separation
  have h1 := hF _ hA
  have h2 := hF _ hB
  rw [eq_true hA, eq_true hA'] at h1
  rw [eq_true hB, eq_true hB'] at h2
  exact hnB (cast (congrArg Prod.fst (h1.trans h2.symm)) hyA)

end Three

/-! ## (3) The No side -/

namespace NoSide

open Valve (Side other)

/-- A situation says which of the two valves work (any combination). -/
abbrev St := Side → Bool

/-- `tL`: "Left works"; `nR`: "Right does not work". -/
inductive Prem | tL | nR
  deriving DecidableEq

def prem : Prem → St → Prop
  | .tL, m => m .left = true
  | .nR, m => m .right = false

def R : St → Side → Prop := fun m a => m a = true

/-- The follow-up after reply `a`: "does the other one work?" -/
def Q : Side → St → Prop := fun a m => R m (other a)

abbrev Γ (S : Set Prem) : Set St := fam Set.univ prem S

abbrev W : Set Prem := Set.univ \ {Prem.nR}

/-- Left works, Right fails. -/
def mLR : St | .left => true | .right => false
/-- Both work. -/
def mBoth : St := fun _ => true

theorem mLR_mem_W : mLR ∈ Γ W :=
  ⟨trivial, fun p _ => by cases p <;> rfl⟩

theorem mBoth_mem_W : mBoth ∈ Γ W :=
  ⟨trivial, fun p hp => by
    cases p with
    | tL => rfl
    | nR => exact absurd rfl hp.2⟩

/-- **(3).** On `C = {tL, nR}` reply Left is warranted and its follow-up ("does Right work?") is
No (and not Yes: `Γ_C` is nonempty).  Withdrawing `nR`: Left stays warranted, the follow-up becomes
open (neither Yes nor No). -/
theorem no_to_open :
    (Side.left ∈ up R (Γ Set.univ) ∧ (verdict (Q .left) (Γ Set.univ)).2 ∧
      ¬ (verdict (Q .left) (Γ Set.univ)).1) ∧
    (Side.left ∈ up R (Γ W) ∧ ¬ (verdict (Q .left) (Γ W)).1 ∧
      ¬ (verdict (Q .left) (Γ W)).2) := by
  have hl : ∀ S : Set Prem, Prem.tL ∈ S → Side.left ∈ up R (Γ S) :=
    fun S h m hm => hm.2 .tL h
  have hno : (verdict (Q .left) (Γ Set.univ)).2 := fun m hm h => by
    have h' : m .right = false := hm.2 .nR trivial
    simp only [Q, R, other] at h
    rw [h'] at h
    exact Bool.false_ne_true h
  refine ⟨⟨hl _ trivial, hno, fun h => hno mLR ⟨trivial, fun p _ => by cases p <;> rfl⟩
      (h mLR ⟨trivial, fun p _ => by cases p <;> rfl⟩)⟩,
    ⟨hl _ ⟨trivial, by simp⟩, fun h => Bool.false_ne_true (h mLR mLR_mem_W),
      fun h => h mBoth mBoth_mem_W rfl⟩⟩

/-- The same, in referent form: the follow-up's No at `C` is the referent Right's exclusion. -/
theorem no_is_referent_excluded :
    other .left ∈ up (fun m c => ¬ R m c) (Γ Set.univ) ∧
      other .left ∉ up (fun m c => ¬ R m c) (Γ W) :=
  ⟨(referent_no_iff R other .left _).1 no_to_open.1.2.1,
    fun h => no_to_open.2.2.2 ((referent_no_iff R other .left _).2 h)⟩

end NoSide

end B007.Referent
