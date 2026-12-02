import ASIMath.Organized

/-!
# ASIMath.Optional — an organization with one optional member: admission as a membership event

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Core Lean only.  Generic over the member datum, exogenous reference, shared assignment and response
types: this file contains no physics.

## What it is

The smallest organized whole whose membership genuinely changes: members `0, 1` always belong; member
`2` belongs exactly in organization `true`.  An `Opt3Spec` supplies a member law (which may differ
per member), and a balance for each organization (`bal2`: two members; `bal3`: three members).
`Opt3Spec.whole` is the corresponding `OWhole` (`ASIMath.Organized`).

* `Opt3Spec.valid_false_iff` / `valid_true_iff` spell out formation for each organization: the laws
  of exactly the *members* at the shared assignment, and that organization's balance.  A non-member
  contributes no law and no response.
* `Opt3Spec.attach_event_iff`: an **admission event** (an `OEvent` along the allowed transport that
  keeps members `0, 1` and installs member `2` subject to a supplied admission premise `ini`) is
  *exactly*: both presents formed, exogenous reference kept, members `0, 1` unchanged, member `2`'s
  installed datum satisfying `ini`.  Neither the shared assignment nor the responses are required to
  persist.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

/-- Specification of a whole with one optional member (member `2`). -/
structure Opt3Spec where
  D : Type
  X : Type
  S : Type
  V : Type
  law : Fin 3 → D → X → S → V → Prop
  bal2 : X → V → V → Prop
  bal3 : X → V → V → V → Prop

namespace Opt3Spec

variable (P : Opt3Spec)

/-- Case analysis on `Fin 3`. -/
theorem fin3_cases (Q : Fin 3 → Prop) (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) : ∀ b, Q b
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨n + 3, h⟩ => absurd h (by omega)

theorem fin3_ne_02 : (0 : Fin 3) ≠ 2 := by decide
theorem fin3_ne_12 : (1 : Fin 3) ≠ 2 := by decide

/-- Membership: member `2` belongs only in organization `true`. -/
def memb (o : Bool) (b : Fin 3) : Prop := b ≠ 2 ∨ o = true

theorem memb_true (b : Fin 3) : memb true b := Or.inr rfl

theorem memb_false_iff (b : Fin 3) : memb false b ↔ b ≠ 2 := by
  unfold memb; simp

/-- The organized whole of the specification. -/
abbrev whole : OWhole where
  B := Fin 3
  O := Bool
  mem := memb
  X := P.X
  St := fun _ => P.D
  S := P.S
  V := fun _ => P.V
  law := fun b d x σ v => P.law b d x σ v
  bal := fun G x _ r =>
    match G, r with
    | false, r => P.bal2 x (r 0 (Or.inl fin3_ne_02)) (r 1 (Or.inl fin3_ne_12))
    | true, r => P.bal3 x (r 0 (memb_true 0)) (r 1 (memb_true 1)) (r 2 (memb_true 2))

/-- A present from plain data: organization, installed data of all three members (only the members'
are read), exogenous reference, shared assignment, responses. -/
def pres (o : Bool) (dat : Fin 3 → P.D) (x : P.X) (σ : P.S) (f : Fin 3 → P.V) : OPres P.whole :=
  ⟨o, x, fun b _ => dat b, σ, fun b _ => f b⟩

/-- **Formation with member 2 absent.** -/
theorem valid_false_iff (dat : Fin 3 → P.D) (x : P.X) (σ : P.S) (f : Fin 3 → P.V) :
    (P.pres false dat x σ f).Valid ↔
      P.law 0 (dat 0) x σ (f 0) ∧ P.law 1 (dat 1) x σ (f 1) ∧ P.bal2 x (f 0) (f 1) := by
  constructor
  · rintro ⟨hl, hb⟩
    exact ⟨hl 0 (Or.inl fin3_ne_02), hl 1 (Or.inl fin3_ne_12), hb⟩
  · rintro ⟨h0, h1, hb⟩
    refine ⟨?_, hb⟩
    intro b hb'
    exact fin3_cases (fun b => memb false b → P.law b (dat b) x σ (f b)) (fun _ => h0)
      (fun _ => h1) (fun h => (((memb_false_iff 2).1 h) rfl).elim) b hb'

/-- **Formation with member 2 present.** -/
theorem valid_true_iff (dat : Fin 3 → P.D) (x : P.X) (σ : P.S) (f : Fin 3 → P.V) :
    (P.pres true dat x σ f).Valid ↔
      P.law 0 (dat 0) x σ (f 0) ∧ P.law 1 (dat 1) x σ (f 1) ∧ P.law 2 (dat 2) x σ (f 2) ∧
        P.bal3 x (f 0) (f 1) (f 2) := by
  constructor
  · rintro ⟨hl, hb⟩
    exact ⟨hl 0 (memb_true 0), hl 1 (memb_true 1), hl 2 (memb_true 2), hb⟩
  · rintro ⟨h0, h1, h2, hb⟩
    refine ⟨?_, hb⟩
    intro b _
    exact fin3_cases (fun b => P.law b (dat b) x σ (f b)) h0 h1 h2 b

/-- **Formation with member 2 absent, for an arbitrary borne condition and responses.** -/
theorem valid_false_iff' (x : P.X) (σ : P.S) (a : Asg P.whole.St (P.whole.mem false))
    (r : ∀ b, P.whole.mem false b → P.whole.V b) :
    OPres.Valid (W := P.whole) ⟨false, x, a, σ, r⟩ ↔
      P.law 0 (a 0 (Or.inl fin3_ne_02)) x σ (r 0 (Or.inl fin3_ne_02)) ∧
      P.law 1 (a 1 (Or.inl fin3_ne_12)) x σ (r 1 (Or.inl fin3_ne_12)) ∧
      P.bal2 x (r 0 (Or.inl fin3_ne_02)) (r 1 (Or.inl fin3_ne_12)) := by
  constructor
  · rintro ⟨hl, hb⟩
    exact ⟨hl 0 (Or.inl fin3_ne_02), hl 1 (Or.inl fin3_ne_12), hb⟩
  · rintro ⟨h0, h1, hb⟩
    refine ⟨?_, hb⟩
    intro b hb'
    exact fin3_cases (fun b => ∀ h : memb false b, P.law b (a b h) x σ (r b h))
      (fun _ => h0) (fun _ => h1) (fun h => (((memb_false_iff 2).1 h) rfl).elim) b hb'

/-- **Formation with member 2 present, for an arbitrary borne condition and responses.** -/
theorem valid_true_iff' (x : P.X) (σ : P.S) (a : Asg P.whole.St (P.whole.mem true))
    (r : ∀ b, P.whole.mem true b → P.whole.V b) :
    OPres.Valid (W := P.whole) ⟨true, x, a, σ, r⟩ ↔
      P.law 0 (a 0 (memb_true 0)) x σ (r 0 (memb_true 0)) ∧
      P.law 1 (a 1 (memb_true 1)) x σ (r 1 (memb_true 1)) ∧
      P.law 2 (a 2 (memb_true 2)) x σ (r 2 (memb_true 2)) ∧
      P.bal3 x (r 0 (memb_true 0)) (r 1 (memb_true 1)) (r 2 (memb_true 2)) := by
  constructor
  · rintro ⟨hl, hb⟩
    exact ⟨hl 0 (memb_true 0), hl 1 (memb_true 1), hl 2 (memb_true 2), hb⟩
  · rintro ⟨h0, h1, h2, hb⟩
    refine ⟨?_, hb⟩
    intro b hb'
    exact fin3_cases (fun b => ∀ h : memb true b, P.law b (a b h) x σ (r b h))
      (fun _ => h0) (fun _ => h1) (fun _ => h2) b hb'

/-- The move that attaches member `2`: members `0, 1` keep their datum, member `2` enters subject to
the supplied admission premise `ini`. -/
def attachMv (ini : P.D → Prop) : Mv P.whole.os P.whole.St false true :=
  ⟨fun _ x y => x = y, fun _ y => ini y⟩

/-- The family of allowed moves: only the attachment (organization `false` to `true`) of member `2`
with the admission premise `ini`. -/
def attachAllowed (ini : P.D → Prop) : Allowed P.whole :=
  fun G H m => G = false ∧ H = true ∧ (∀ b x y, m.chg b x y ↔ x = y) ∧ ∀ b y, m.ini b y ↔ ini y

/-- **Admission event, exactly.**  An attachment event between a present without and a present with
member 2 exists exactly when both are formed, the exogenous reference is kept, members `0, 1` keep
their installed data, and member 2's installed datum meets the admission premise.  The shared
assignment and responses are re-established by formation, not carried. -/
theorem attach_event_iff (ini : P.D → Prop) (dat dat' : Fin 3 → P.D) (x x' : P.X) (σ σ' : P.S)
    (f f' : Fin 3 → P.V) :
    OEvent (P.attachAllowed ini) (P.pres false dat x σ f) (P.pres true dat' x' σ' f') ↔
      (P.pres false dat x σ f).Valid ∧ (P.pres true dat' x' σ' f').Valid ∧ x' = x ∧
        dat' 0 = dat 0 ∧ dat' 1 = dat 1 ∧ ini (dat' 2) := by
  constructor
  · rintro ⟨hp, hq, hx, m, ⟨_, _, hchg, hini⟩, t⟩
    refine ⟨hp, hq, hx, ?_, ?_, ?_⟩
    · exact ((hchg 0 _ _).1 (t.1 0 (Or.inl fin3_ne_02) (memb_true 0))).symm
    · exact ((hchg 1 _ _).1 (t.1 1 (Or.inl fin3_ne_12) (memb_true 1))).symm
    · have h2 : ¬ (P.pres false dat x σ f).G = false ∨ True := Or.inr trivial
      have hn : ¬ P.whole.mem false 2 := by
        show ¬ memb false 2
        intro h
        rcases h with h | h
        · exact h rfl
        · exact absurd h (by decide)
      exact (hini 2 _).1 (t.2 2 (memb_true 2) hn)
  · rintro ⟨hp, hq, hx, h0, h1, hi⟩
    refine ⟨hp, hq, hx, P.attachMv ini, ⟨rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, ?_, ?_⟩
    · intro b hG hH
      exact fin3_cases (fun b => memb false b → dat b = dat' b) (fun _ => h0.symm)
        (fun _ => h1.symm) (fun h => (((memb_false_iff 2).1 h) rfl).elim) b hG
    · intro b hH hn
      have hb2 : b = 2 := by
        by_cases h : b = 2
        · exact h
        · exact absurd ((memb_false_iff b).2 h) hn
      subst hb2
      exact hi

end Opt3Spec

end ASIMath
