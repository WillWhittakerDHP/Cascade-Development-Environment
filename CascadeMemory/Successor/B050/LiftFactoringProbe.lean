import B050.LeastReport
import B050.Disturb

/-!
# Critic probes for a87ep3xe (B050 remedies)

1. A new case dimension that arrives with a *factoring* new test can help relative to the original
   problem's test set: the help is the test's, not the dimension's (§5 wording).
2. In `maxSettleableDisjoint_of_coarsest` the singleton hypothesis is implied by sufficiency of `L`.
3. In the destruction model, one-way destruction makes order matter inside a strategy.
-/

namespace B050.Remedy.CriticProbe

open B050.Remedy
open A009.Settle

/-! ## 1. A factoring new test that comes with a lift -/

/-- Original problem: cases `Bool`, question "which bit?", no tests at all (`ι = Empty`). -/
def R0 (x : Bool) (y : Bool) : Prop := y = x
def t0 : Empty → Bool → Bool := fun e _ => e.elim

theorem original_never (A : Set Empty) (n : ℕ) : ¬ Settleable R0 t0 A n (Set.univ : Set Bool) := by
  rintro ⟨σ, -, hs⟩
  cases σ with
  | stop y =>
      have h1 := hs false trivial; have h2 := hs true trivial
      simp [R0] at h1 h2; simp_all
  | ask i _ => exact i.elim

/-- Lift `Bool × Bool → Bool` (first coordinate) with one new test reading the first coordinate:
it factors through `π = Prod.fst`, yet the lifted problem is settled in one reading. -/
def π : Bool × Bool → Bool := Prod.fst
def tL (_ : Unit) (c : Bool × Bool) : Bool := c.1

theorem tL_factors : ∀ c, tL () c = (fun x : Bool => x) (π c) := fun _ => rfl

theorem lifted_with_factoring_test_settles :
    Settleable (fun c y => R0 (π c) y) tL Set.univ 1 (Set.univ : Set (Bool × Bool)) := by
  refine ⟨.ask () (fun o => .stop o), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro o ⟨x, h⟩ ⟨-, ho⟩
  simp [tL] at ho; simp [R0, π, ho]

/-- ...and the same test, put on the original cases, does the same without any lift
(an instance of `settleable_lift_iff`). -/
theorem unlifted_test_settles :
    Settleable R0 (fun (_ : Unit) (x : Bool) => x) Set.univ 1 (Set.univ : Set Bool) :=
  (settleable_lift_iff π (fun x => ⟨(x, false), rfl⟩) R0 (fun _ x => x) Set.univ 1 Set.univ).mp
    lifted_with_factoring_test_settles

/-! ## 2. Singletons are settleable whenever any report suffices -/

theorem singleton_of_reportSuffices {X Y ι O β : Type} {R : X → Y → Prop} {t : ι → X → O}
    {A : Set ι} {n : ℕ} {Γ : Set X} {L : X → β} (h : ReportSuffices R t A n Γ L) :
    ∀ x ∈ Γ, Settleable R t A n {x} := by
  intro x hx
  refine settleable_mono _ _ subset_rfl le_rfl ?_ (h (L x))
  intro z hz; rw [hz]; exact ⟨hx, rfl⟩

theorem maxSettleableDisjoint_of_coarsest' {X Y ι O β : Type} {R : X → Y → Prop}
    {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} {L : X → β}
    (hL : CoarsestSufficient R t A n Γ L) : MaxSettleableDisjoint R t A n Γ :=
  maxSettleableDisjoint_of_coarsest (singleton_of_reportSuffices hL.1) hL

/-! ## 3. One-way destruction: order matters inside a strategy -/

/-- Reading `x` destroys `y`; reading `y` destroys nothing. -/
def D1 (i : Bool) : Set Bool := if i then ∅ else {true}

theorem oneWay_settles_two :
    SettleableD Parity.R Parity.t D1 Set.univ 2 (Set.univ : Set Parity.Case) := by
  refine ⟨.ask true (fun b => .ask false (fun a => .stop (xor a b))), ?_, ?_⟩
  · refine ⟨trivial, fun _ => ⟨by simp [D1], fun _ => trivial⟩⟩
  · rintro b a ⟨x, y⟩ ⟨⟨-, hb⟩, ha⟩
    simp [Parity.t] at ha hb
    simp [Parity.R, ha, hb]

end B050.Remedy.CriticProbe
